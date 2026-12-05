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
# Maximal Vertex Splitting for Symmetric-Routing Network Graphs

This module formalizes Step 2 of symmetric graph cleaning (`symmSplitNetwork`): given a network
graph `N` satisfying `hsym : N.HasSymmetricRouting`, each internal vertex `x` of `N` is split into
one copy per equivalence class of `symmEndpointSetoid N hsym x` (`SymmSplitVertex N hsym`),
duplicating edges only along active routes while preserving `HasSymmetricRouting`,
`NoUnusedEdges`, `HasNoIsolatedInternal`, and Path Correlation Data, and eliminating all
symmetric-separable internal vertices (`symmSplitNetwork_not_isSymmSeparable`).

## Main declarations

- **Symmetric split vertex type and projection**: `SymmSplitVertex`, `symmSplitBoundary`,
  `symmSplitInternal`, `symmSplitProj`, `symmSplitLiftVertex`, `symmSplitLiftVertex_mem_boundary`,
  `symmSplitLiftVertex_of_mem_route`, `symmSplitProj_symmSplitLiftVertex_of_mem`,
  `symmSplitRouteList`, `symmSplitRouteList_map_proj`.
- **Symmetric split network and properties**: `symmSplitAdj`, `symmSplitNetwork`,
  `symmSplitBoundaryEquiv`, `symmSplitNetwork_route_vertices`,
  `symmSplitNetwork_route_map_proj`, `symmSplitNetwork_hasSymmetricRouting`,
  `symmSplitNetwork_noUnusedEdges`, `symmSplitNetwork_hasNoIsolatedInternal`,
  `symmSplitNetwork_not_isSymmSeparable`, `symmSplitNetwork_samePCD`.

## Source correspondence

- `section4.tex` (`arXiv:1804.04574v2`, Section 4):
  - Symmetric-routing cleaning of non-compliant graphs preserving `HasSymmetricRouting`:
    `SymmSplitVertex`, `symmSplitNetwork`, `symmSplitNetwork_hasSymmetricRouting`,
    `symmSplitNetwork_not_isSymmSeparable`, `symmSplitNetwork_samePCD`.

## Formalization notes

None (symmetric splitting preserves symmetric routing and shared-endpoint tree consistency).
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section SymmetricVertexSplitting

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Vertex set obtained by maximally splitting every internal vertex `x` of a symmetric-routing
network graph `N` along the equivalence classes of `symmEndpointSetoid N hsym x`. -/
def SymmSplitVertex (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) : Type u :=
  {b : V // b ∈ N.boundary} ⊕
    Σ x : {x : V // x ∈ N.internalVertices}, Quotient (symmEndpointSetoid N hsym x.1)

noncomputable instance instDecidableEqSymmSplitVertex (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) : DecidableEq (SymmSplitVertex N hsym) := by
  classical
  exact inferInstanceAs (DecidableEq ({b : V // b ∈ N.boundary} ⊕
    Σ x : {x : V // x ∈ N.internalVertices}, Quotient (symmEndpointSetoid N hsym x.1)))

noncomputable instance instFintypeSymmSplitVertex (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) : Fintype (SymmSplitVertex N hsym) := by
  classical
  exact inferInstanceAs (Fintype ({b : V // b ∈ N.boundary} ⊕
    Σ x : {x : V // x ∈ N.internalVertices}, Quotient (symmEndpointSetoid N hsym x.1)))

/-- Construct a boundary vertex of `SymmSplitVertex N hsym`. -/
def symmSplitBoundary {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    (b : {b : V // b ∈ N.boundary}) : SymmSplitVertex N hsym := Sum.inl b

/-- Construct a symmetric-split internal vertex of `SymmSplitVertex N hsym`. -/
def symmSplitInternal {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    (x : {x : V // x ∈ N.internalVertices}) (q : Quotient (symmEndpointSetoid N hsym x.1)) :
    SymmSplitVertex N hsym := Sum.inr ⟨x, q⟩

/-- Projection forgetting the splitting copy on `SymmSplitVertex N hsym` back to `V`. -/
def symmSplitProj (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    SymmSplitVertex N hsym → V
  | Sum.inl b => b.1 | Sum.inr ⟨x, _⟩ => x.1

@[simp] theorem symmSplitProj_symmSplitBoundary {N : NetworkGraph V}
    {hsym : N.HasSymmetricRouting} (b : {b : V // b ∈ N.boundary}) :
    symmSplitProj N hsym (symmSplitBoundary b) = b.1 := rfl
@[simp] theorem symmSplitProj_symmSplitInternal {N : NetworkGraph V}
    {hsym : N.HasSymmetricRouting} (x : {x : V // x ∈ N.internalVertices})
    (q : Quotient (symmEndpointSetoid N hsym x.1)) :
    symmSplitProj N hsym (symmSplitInternal x q) = x.1 := rfl
@[simp] theorem symmSplitBoundary_inj {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {b₁ b₂ : {b : V // b ∈ N.boundary}} :
    symmSplitBoundary (N := N) (hsym := hsym) b₁ = symmSplitBoundary b₂ ↔ b₁ = b₂ :=
  ⟨fun h ↦ Sum.inl.inj h, congrArg _⟩
@[simp] theorem symmSplitBoundary_ne_symmSplitInternal {N : NetworkGraph V}
    {hsym : N.HasSymmetricRouting} (b : {b : V // b ∈ N.boundary})
    (x : {x : V // x ∈ N.internalVertices}) (q : Quotient (symmEndpointSetoid N hsym x.1)) :
    symmSplitBoundary (N := N) (hsym := hsym) b ≠ symmSplitInternal x q := Sum.inl_ne_inr

/-- Lift a vertex `v : V` along a route originating at `b₀ ∈ N.boundary` to
`SymmSplitVertex N hsym`. -/
noncomputable def symmSplitLiftVertex (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (b₀ : V) (hb₀ : b₀ ∈ N.boundary) (v : V) : SymmSplitVertex N hsym := by
  classical
  exact if hv : v ∈ N.boundary then symmSplitBoundary ⟨v, hv⟩
  else if hs : b₀ ∈ N.sourcesOf v then
    symmSplitInternal ⟨v, N.mem_internalVertices_iff.2 hv⟩
      (Quotient.mk (symmEndpointSetoid N hsym v) ⟨b₀, hs⟩)
  else symmSplitBoundary ⟨b₀, hb₀⟩

/-- Lifting a boundary vertex produces `symmSplitBoundary`. -/
theorem symmSplitLiftVertex_mem_boundary {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {b₀ : V} (hb₀ : b₀ ∈ N.boundary) {v : V} (hv : v ∈ N.boundary) :
    symmSplitLiftVertex N hsym b₀ hb₀ v = symmSplitBoundary ⟨v, hv⟩ := by
  classical rw [symmSplitLiftVertex, dite_eq_left hv]

/-- Lifting an internal vertex along a route starting at `b₀` produces `symmSplitInternal` indexed
by the `symmEndpointSetoid` class of `b₀`. -/
theorem symmSplitLiftVertex_of_mem_route {N : NetworkGraph V} {hsym : N.HasSymmetricRouting}
    {b₀ b' : V} (hb₀ : b₀ ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b₀ ≠ b')
    {v : V} (hv_mem : v ∈ (N.route hb₀ hb' hne).vertices) (hv_nb : v ∉ N.boundary) :
    symmSplitLiftVertex N hsym b₀ hb₀ v =
      symmSplitInternal ⟨v, N.mem_internalVertices_iff.2 hv_nb⟩
        (Quotient.mk (symmEndpointSetoid N hsym v)
          ⟨b₀, N.mem_sourcesOf_iff.2 ⟨hb₀, b', hb', hne, hv_mem⟩⟩) := by
  classical
  have hs : b₀ ∈ N.sourcesOf v := N.mem_sourcesOf_iff.2 ⟨hb₀, b', hb', hne, hv_mem⟩
  rw [symmSplitLiftVertex, dite_eq_right hv_nb, dite_eq_left hs]

/-- Projecting a lifted route vertex back to `V` recovers the original vertex. -/
theorem symmSplitProj_symmSplitLiftVertex_of_mem {N : NetworkGraph V}
    {hsym : N.HasSymmetricRouting} {b₀ b' : V} (hb₀ : b₀ ∈ N.boundary) (hb' : b' ∈ N.boundary)
    (hne : b₀ ≠ b') {v : V} (hv : v ∈ (N.route hb₀ hb' hne).vertices) :
    symmSplitProj N hsym (symmSplitLiftVertex N hsym b₀ hb₀ v) = v := by
  by_cases hvB : v ∈ N.boundary
  · rw [symmSplitLiftVertex_mem_boundary hb₀ hvB, symmSplitProj_symmSplitBoundary]
  · rw [symmSplitLiftVertex_of_mem_route hb₀ hb' hne hv hvB, symmSplitProj_symmSplitInternal]

/-- Under symmetric routing, lifting a vertex along `P(b₁, b₂)` or along `P(b₂, b₁)` yields the
exact same `SymmSplitVertex`. -/
theorem symmSplitLiftVertex_eq_of_mem_symm {N : NetworkGraph V}
    {hsym : N.HasSymmetricRouting} {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) {v : V} (hv : v ∈ (N.route hb₁ hb₂ hne).vertices) :
    symmSplitLiftVertex N hsym b₂ hb₂ v = symmSplitLiftVertex N hsym b₁ hb₁ v := by
  by_cases hvB : v ∈ N.boundary
  · rw [symmSplitLiftVertex_mem_boundary hb₂ hvB, symmSplitLiftVertex_mem_boundary hb₁ hvB]
  · have hv_rev : v ∈ (N.route hb₂ hb₁ hne.symm).vertices := by
      rw [hsym.2 hb₁ hb₂ hne, List.mem_reverse]; exact hv
    rw [symmSplitLiftVertex_of_mem_route hb₂ hb₁ hne.symm hv_rev hvB,
      symmSplitLiftVertex_of_mem_route hb₁ hb₂ hne hv hvB]
    exact congrArg (symmSplitInternal _) (Quotient.sound ((symmEndpointSetoid_r hsym).2
      (Relation.ReflTransGen.single (symmEndpointStep_iff.2
        (mem_routeVertices_iff.2 ⟨hb₂, hb₁, hne.symm, hv_rev⟩)))))

private lemma symmSplitLiftVertex_eq_of_shared_receiver {N : NetworkGraph V}
    {hsym : N.HasSymmetricRouting} {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) {v : V}
    (hv₁ : v ∈ (N.route hb₁ hb h₁).vertices) (hv₂ : v ∈ (N.route hb₂ hb h₂).vertices) :
    symmSplitLiftVertex N hsym b₁ hb₁ v = symmSplitLiftVertex N hsym b₂ hb₂ v := by
  by_cases hvB : v ∈ N.boundary
  · rw [symmSplitLiftVertex_mem_boundary hb₁ hvB, symmSplitLiftVertex_mem_boundary hb₂ hvB]
  · rw [symmSplitLiftVertex_of_mem_route hb₁ hb h₁ hv₁ hvB,
      symmSplitLiftVertex_of_mem_route hb₂ hb h₂ hv₂ hvB]
    have h₁b : symmEndpointRel N v b₁ b := Relation.ReflTransGen.single
      (symmEndpointStep_iff.2 (mem_routeVertices_iff.2 ⟨hb₁, hb, h₁, hv₁⟩))
    have h₂b : symmEndpointRel N v b₂ b := Relation.ReflTransGen.single
      (symmEndpointStep_iff.2 (mem_routeVertices_iff.2 ⟨hb₂, hb, h₂, hv₂⟩))
    exact congrArg (symmSplitInternal _) (Quotient.sound ((symmEndpointSetoid_r hsym).2
      (symmEndpointRel_trans h₁b (symmEndpointRel_symm hsym h₂b))))

/-- Lifted route vertex list in `SymmSplitVertex N hsym` from `b₁` to `b₂`. -/
noncomputable def symmSplitRouteList (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List (SymmSplitVertex N hsym) :=
  (N.route hb₁ hb₂ hne).vertices.map (symmSplitLiftVertex N hsym b₁ hb₁)

lemma symmSplitRouteList_def (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    symmSplitRouteList N hsym hb₁ hb₂ hne =
      (N.route hb₁ hb₂ hne).vertices.map (symmSplitLiftVertex N hsym b₁ hb₁) := rfl

theorem symmSplitRouteList_map_proj (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmSplitRouteList N hsym hb₁ hb₂ hne).map (symmSplitProj N hsym) =
      (N.route hb₁ hb₂ hne).vertices := by
  rw [symmSplitRouteList_def, List.map_map]
  exact (List.map_congr_left fun _ hv ↦
    symmSplitProj_symmSplitLiftVertex_of_mem hb₁ hb₂ hne hv).trans (List.map_id _)

theorem symmSplitRouteList_reverse (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    symmSplitRouteList N hsym hb₂ hb₁ hne.symm =
      (symmSplitRouteList N hsym hb₁ hb₂ hne).reverse := by
  rw [symmSplitRouteList_def, symmSplitRouteList_def, hsym.2 hb₁ hb₂ hne, ← List.map_reverse]
  exact List.map_congr_left fun v hv ↦
    symmSplitLiftVertex_eq_of_mem_symm hb₁ hb₂ hne (List.mem_reverse.1 hv)

/-- Directed adjacency of `symmSplitNetwork N hsym`: arcs traversed by at least one lifted route. -/
noncomputable def symmSplitAdj (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (u v : SymmSplitVertex N hsym) : Prop :=
  ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
    (u, v) ∈ pathArcs (symmSplitRouteList N hsym hb₁ hb₂ hne)

lemma symmSplitAdj_def (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    (u v : SymmSplitVertex N hsym) :
    symmSplitAdj N hsym u v = ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
      (hne : b₁ ≠ b₂), (u, v) ∈ pathArcs (symmSplitRouteList N hsym hb₁ hb₂ hne) := rfl

theorem symmSplitRouteList_isChain (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List.IsChain (symmSplitAdj N hsym) (symmSplitRouteList N hsym hb₁ hb₂ hne) :=
  isChain_iff_forall_mem_pathArcs.2 fun _ he ↦ ⟨b₁, b₂, hb₁, hb₂, hne, he⟩

theorem symmSplitRouteList_head? (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmSplitRouteList N hsym hb₁ hb₂ hne).head? = some (symmSplitBoundary ⟨b₁, hb₁⟩) := by
  rw [symmSplitRouteList_def, List.head?_map, N.route_vertices_head? hb₁ hb₂ hne]
  simp [symmSplitLiftVertex_mem_boundary hb₁ hb₁]

theorem symmSplitRouteList_getLast? (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmSplitRouteList N hsym hb₁ hb₂ hne).getLast? = some (symmSplitBoundary ⟨b₂, hb₂⟩) := by
  rw [symmSplitRouteList_def, List.getLast?_map, N.route_vertices_getLast? hb₁ hb₂ hne]
  simp [symmSplitLiftVertex_mem_boundary hb₁ hb₂]

/-- Finset of boundary vertices of `symmSplitNetwork N hsym`. -/
noncomputable def symmSplitBoundaryFinset (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    Finset (SymmSplitVertex N hsym) :=
  Finset.univ.image symmSplitBoundary

@[simp] lemma mem_symmSplitBoundaryFinset_iff (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (u : SymmSplitVertex N hsym) :
    u ∈ symmSplitBoundaryFinset N hsym ↔
      ∃ b : {b : V // b ∈ N.boundary}, u = symmSplitBoundary b := by
  simp [symmSplitBoundaryFinset, eq_comm]

theorem symmSplitRouteList_nodup (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (symmSplitRouteList N hsym hb₁ hb₂ hne).Nodup :=
  (symmSplitRouteList_map_proj N hsym hb₁ hb₂ hne ▸
    N.route_vertices_nodup hb₁ hb₂ hne).of_map (symmSplitProj N hsym)

/-- Extract the underlying boundary subtype from a member of `symmSplitBoundaryFinset N hsym`. -/
noncomputable def extractSymmSplitBoundary (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {u : SymmSplitVertex N hsym} (hu : u ∈ symmSplitBoundaryFinset N hsym) :
    {b : {b : V // b ∈ N.boundary} // u = symmSplitBoundary b} :=
  ⟨⟨symmSplitProj N hsym u, by
      obtain ⟨_, rfl⟩ := (mem_symmSplitBoundaryFinset_iff N hsym u).1 hu; simp⟩,
    by obtain ⟨_, rfl⟩ := (mem_symmSplitBoundaryFinset_iff N hsym u).1 hu; rfl⟩

/-- Step 2 of symmetric cleaning: split every internal vertex `x` of a symmetric-routing network
graph `N` into one copy per `symmEndpointSetoid N hsym x`-equivalence class, duplicating incident
edges only along active routes. -/
noncomputable def symmSplitNetwork (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    NetworkGraph (SymmSplitVertex N hsym) where
  graph := ⟨symmSplitAdj N hsym⟩
  loopless := fun u ⟨_, _, hb₁, hb₂, hne, he⟩ ↦ N.loopless (symmSplitProj N hsym u)
    (N.route_arcs_adj hb₁ hb₂ hne
      (e := (symmSplitProj N hsym u, symmSplitProj N hsym u)) (by
        rw [← symmSplitRouteList_map_proj N hsym hb₁ hb₂ hne, pathArcs_map]
        exact List.mem_map.2 ⟨(u, u), he, rfl⟩))
  weight u v := N.weight (symmSplitProj N hsym u) (symmSplitProj N hsym v)
  weight_pos := fun {u v} ⟨_, _, hb₁, hb₂, hne, he⟩ ↦
    N.route_arcs_weight_pos hb₁ hb₂ hne
      (e := (symmSplitProj N hsym u, symmSplitProj N hsym v)) (by
        rw [← symmSplitRouteList_map_proj N hsym hb₁ hb₂ hne, pathArcs_map]
        exact List.mem_map.2 ⟨(u, v), he, rfl⟩)
  boundary := symmSplitBoundaryFinset N hsym
  route := fun {u₁ u₂} hu₁ hu₂ hne ↦ by
    let b₁ := (extractSymmSplitBoundary N hsym hu₁).1
    let b₂ := (extractSymmSplitBoundary N hsym hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ hne (by
      rw [(extractSymmSplitBoundary N hsym hu₁).2, (extractSymmSplitBoundary N hsym hu₂).2]
      exact congrArg symmSplitBoundary (Subtype.ext h))
    exact (mkWalkOfList ⟨symmSplitAdj N hsym⟩ (symmSplitRouteList N hsym b₁.2 b₂.2 hb₁₂)
      (symmSplitRouteList_isChain N hsym b₁.2 b₂.2 hb₁₂)
      (by rw [symmSplitRouteList_head?]
          exact congrArg some (extractSymmSplitBoundary N hsym hu₁).2.symm)
      (by rw [symmSplitRouteList_getLast?]
          exact congrArg some (extractSymmSplitBoundary N hsym hu₂).2.symm)).1
  route_isPath := fun {_ _} _ _ _ ↦ by
    rw [TauCeti.ArrowWalk.isPath_def, (mkWalkOfList _ _ _ _ _).2]
    exact symmSplitRouteList_nodup N hsym _ _ _
  route_no_internal_boundary := fun {_ _} hu₁ hu₂ hne x hx hxB ↦ by
    let b₁ := (extractSymmSplitBoundary N hsym hu₁).1
    let b₂ := (extractSymmSplitBoundary N hsym hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ hne (by
      rw [(extractSymmSplitBoundary N hsym hu₁).2, (extractSymmSplitBoundary N hsym hu₂).2]
      exact congrArg symmSplitBoundary (Subtype.ext h))
    rw [(mkWalkOfList _ _ _ _ _).2] at hx
    obtain ⟨b, rfl⟩ := (mem_symmSplitBoundaryFinset_iff N hsym x).1 hxB
    have hx' : b.1 ∈ (N.route b₁.2 b₂.2 hb₁₂).vertices := by
      rw [← symmSplitRouteList_map_proj N hsym b₁.2 b₂.2 hb₁₂]
      exact List.mem_map.2 ⟨symmSplitBoundary b, hx, rfl⟩
    rcases N.route_no_internal_boundary b₁.2 b₂.2 hb₁₂ hx' b.2 with h | h
    · exact Or.inl (((extractSymmSplitBoundary N hsym hu₁).2.trans
        (congrArg symmSplitBoundary (Subtype.ext h.symm))).symm)
    · exact Or.inr (((extractSymmSplitBoundary N hsym hu₂).2.trans
        (congrArg symmSplitBoundary (Subtype.ext h.symm))).symm)
  source_tree_consistent := fun {_ _ _} _ _ _ _ _ ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2,
      symmSplitRouteList_def, symmSplitRouteList_def]
    exact pathsIntersectConnected_map_pair
      (fun _ ha ↦ symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ ha)
      (fun _ ha ↦ symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ ha) (fun _ _ _ ↦ rfl)
      (N.source_tree_consistent _ _ _ _ _)
  receiver_tree_consistent := fun {_ _ _} _ _ _ _ _ ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2,
      symmSplitRouteList_def, symmSplitRouteList_def]
    exact pathsIntersectConnected_map_pair
      (fun _ ha ↦ symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ ha)
      (fun _ ha ↦ symmSplitProj_symmSplitLiftVertex_of_mem _ _ _ ha)
      (fun _ ha₁ ha₂ ↦ symmSplitLiftVertex_eq_of_shared_receiver _ _ _ _ _ ha₁ ha₂)
      (N.receiver_tree_consistent _ _ _ _ _)

@[simp, grind =] theorem mem_symmSplitNetwork_boundary_iff (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (u : SymmSplitVertex N hsym) :
    u ∈ (symmSplitNetwork N hsym).boundary ↔
      ∃ b : {b : V // b ∈ N.boundary}, u = symmSplitBoundary b :=
  mem_symmSplitBoundaryFinset_iff N hsym u

/-- Canonical boundary bijection between `N` and `symmSplitNetwork N hsym`. -/
noncomputable def symmSplitBoundaryEquiv (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    {b // b ∈ N.boundary} ≃ {b // b ∈ (symmSplitNetwork N hsym).boundary} where
  toFun b := ⟨symmSplitBoundary b, (mem_symmSplitNetwork_boundary_iff N hsym _).2 ⟨b, rfl⟩⟩
  invFun u := ⟨symmSplitProj N hsym u.1, by
    obtain ⟨b, hb⟩ := (mem_symmSplitNetwork_boundary_iff N hsym u.1).1 u.2
    rw [hb, symmSplitProj_symmSplitBoundary]; exact b.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv u := by
    apply Subtype.ext
    obtain ⟨b, hb⟩ := (mem_symmSplitNetwork_boundary_iff N hsym u.1).1 u.2
    exact hb.symm ▸ by simp [hb]

@[simp] theorem symmSplitBoundaryEquiv_apply_coe (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) (b : {b // b ∈ N.boundary}) :
    (symmSplitBoundaryEquiv N hsym b).1 = symmSplitBoundary b := rfl

theorem symmSplitNetwork_route_vertices (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {b₁ b₂ : {b // b ∈ N.boundary}} (hne : b₁ ≠ b₂) :
    ((symmSplitNetwork N hsym).route (symmSplitBoundaryEquiv N hsym b₁).2
      (symmSplitBoundaryEquiv N hsym b₂).2
      (fun h ↦ hne ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext h)))).vertices =
      symmSplitRouteList N hsym b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) := by
  change (mkWalkOfList _ _ _ _ _).1.vertices = _; rw [(mkWalkOfList _ _ _ _ _).2]
  exact congrArg (List.map _) (N.route_vertices_congr rfl rfl _ _ _ _ _ _)

theorem symmSplitNetwork_route_map_proj (N : NetworkGraph V) (hsym : N.HasSymmetricRouting)
    {u₁ u₂ : SymmSplitVertex N hsym} (hu₁ : u₁ ∈ (symmSplitNetwork N hsym).boundary)
    (hu₂ : u₂ ∈ (symmSplitNetwork N hsym).boundary) (hne : u₁ ≠ u₂) :
    ((symmSplitNetwork N hsym).route hu₁ hu₂ hne).vertices.map (symmSplitProj N hsym) =
      (N.route ((symmSplitBoundaryEquiv N hsym).symm ⟨u₁, hu₁⟩).2
        ((symmSplitBoundaryEquiv N hsym).symm ⟨u₂, hu₂⟩).2
        (fun h ↦ hne (congrArg Subtype.val ((symmSplitBoundaryEquiv N hsym).symm.injective
          (Subtype.ext h))))).vertices := by
  change ((mkWalkOfList _ _ _ _ _).1).vertices.map (symmSplitProj N hsym) = _
  rw [(mkWalkOfList _ _ _ _ _).2, symmSplitRouteList_map_proj]
  exact N.route_vertices_congr rfl rfl _ _ _ _ _ _

/-- `symmSplitNetwork N hsym` preserves symmetric routing. -/
theorem symmSplitNetwork_hasSymmetricRouting (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) : (symmSplitNetwork N hsym).HasSymmetricRouting := by
  rw [NetworkGraph.hasSymmetricRouting_def]; refine ⟨?_, ?_⟩
  · rw [Digraph.isSymmetric_iff]; rintro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
    refine ⟨b₂, b₁, hb₂, hb₁, hne.symm, ?_⟩
    rw [symmSplitRouteList_reverse N hsym hb₁ hb₂ hne, pathArcs_reverse, List.mem_map]
    exact ⟨(u, v), List.mem_reverse.2 he, rfl⟩
  · intro u₁ u₂ hu₁ hu₂ hne
    obtain ⟨b₁, hb₁⟩ := (mem_symmSplitNetwork_boundary_iff N hsym u₁).1 hu₁
    obtain ⟨b₂, hb₂⟩ := (mem_symmSplitNetwork_boundary_iff N hsym u₂).1 hu₂
    have hne' : b₁ ≠ b₂ := fun h ↦ hne (hb₁.trans (congrArg symmSplitBoundary h |>.trans hb₂.symm))
    have h1 := (symmSplitNetwork N hsym).route_vertices_congr hb₂ hb₁ hu₂ hu₁ hne.symm
      (symmSplitBoundaryEquiv N hsym b₂).2 (symmSplitBoundaryEquiv N hsym b₁).2
      (fun h ↦ hne'.symm ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext h)))
    have h2 := (symmSplitNetwork N hsym).route_vertices_congr hb₁ hb₂ hu₁ hu₂ hne
      (symmSplitBoundaryEquiv N hsym b₁).2 (symmSplitBoundaryEquiv N hsym b₂).2
      (fun h ↦ hne' ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext h)))
    rw [h1, h2]
    change ((symmSplitNetwork N hsym).route (symmSplitBoundaryEquiv N hsym b₂).2
        (symmSplitBoundaryEquiv N hsym b₁).2 _).vertices =
      ((symmSplitNetwork N hsym).route (symmSplitBoundaryEquiv N hsym b₁).2
        (symmSplitBoundaryEquiv N hsym b₂).2 _).vertices.reverse
    rw [symmSplitNetwork_route_vertices N hsym hne'.symm,
      symmSplitNetwork_route_vertices N hsym hne']
    exact symmSplitRouteList_reverse N hsym b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne')

/-- `symmSplitNetwork N hsym` has no unused edges. -/
theorem symmSplitNetwork_noUnusedEdges (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    (symmSplitNetwork N hsym).NoUnusedEdges := by
  rw [NetworkGraph.noUnusedEdges_def]; rintro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
  have hne' : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  refine ⟨(symmSplitBoundaryEquiv N hsym ⟨b₁, hb₁⟩).1,
    (symmSplitBoundaryEquiv N hsym ⟨b₂, hb₂⟩).1,
    (symmSplitBoundaryEquiv N hsym ⟨b₁, hb₁⟩).2,
    (symmSplitBoundaryEquiv N hsym ⟨b₂, hb₂⟩).2,
    fun h ↦ hne' (symmSplitBoundary_inj.1 h), ?_⟩
  rwa [symmSplitNetwork_route_vertices N hsym hne']

/-- `symmSplitNetwork N hsym` has no isolated internal vertices. -/
theorem symmSplitNetwork_hasNoIsolatedInternal (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) : (symmSplitNetwork N hsym).HasNoIsolatedInternal := by
  rw [NetworkGraph.hasNoIsolatedInternal_def]; intro z hz
  rw [NetworkGraph.mem_internalVertices_iff, mem_symmSplitNetwork_boundary_iff] at hz
  rcases z with b | ⟨x, q⟩
  · exact (hz ⟨b, rfl⟩).elim
  · refine Quotient.inductionOn q fun b₁ ↦ ?_
    obtain ⟨hb₁, b₂, hb₂, hne, hxmem⟩ := N.mem_sourcesOf_iff.1 b₁.2
    have hzmem : symmSplitInternal x (Quotient.mk (symmEndpointSetoid N hsym x.1) b₁) ∈
        symmSplitRouteList N hsym hb₁ hb₂ hne := by
      rw [symmSplitRouteList_def, List.mem_map]
      exact ⟨x.1, hxmem, symmSplitLiftVertex_of_mem_route hb₁ hb₂ hne hxmem
        (N.mem_internalVertices_iff.1 x.2)⟩
    obtain ⟨p, s, hl⟩ := List.append_of_mem hzmem
    have hp_ne : p ≠ [] := by
      rintro rfl; have hh := symmSplitRouteList_head? N hsym hb₁ hb₂ hne
      rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh; cases hh
    have harc : (p.getLast hp_ne,
          symmSplitInternal x (Quotient.mk (symmEndpointSetoid N hsym x.1) b₁)) ∈
        pathArcs (symmSplitRouteList N hsym hb₁ hb₂ hne) :=
      mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s, by
        rw [hl]; conv_lhs =>
          rw [(List.dropLast_append_getLast hp_ne).symm, List.append_assoc, List.singleton_append]⟩
    exact Or.inl ⟨p.getLast hp_ne, ⟨b₁.1, b₂, hb₁, hb₂, hne, harc⟩⟩

/-- Every internal vertex of `symmSplitNetwork N hsym` is symmetric-non-separable. -/
theorem symmSplitNetwork_not_isSymmSeparable (N : NetworkGraph V)
    (hsym : N.HasSymmetricRouting) :
    ∀ z ∈ (symmSplitNetwork N hsym).internalVertices,
      ¬ (symmSplitNetwork N hsym).IsSymmSeparable z := by
  intro z hz
  rw [not_isSymmSeparable_iff_symmEndpointRel_all (symmSplitNetwork_hasSymmetricRouting N hsym) hz]
  rw [NetworkGraph.mem_internalVertices_iff, mem_symmSplitNetwork_boundary_iff] at hz
  rcases z with b | ⟨x, q⟩
  · exact (hz ⟨b, rfl⟩).elim
  · intro u₁ hu₁ u₂ hu₂
    have extract_src : ∀ u ∈ (symmSplitNetwork N hsym).sourcesOf (symmSplitInternal x q),
        ∃ b : {b // b ∈ N.sourcesOf x.1},
          u = symmSplitBoundary ⟨b.1, (N.mem_sourcesOf_iff.1 b.2).1⟩ ∧
          Quotient.mk (symmEndpointSetoid N hsym x.1) b = q := by
      intro u hu
      obtain ⟨huB, v, hvB, huv, hzmem⟩ := (symmSplitNetwork N hsym).mem_sourcesOf_iff.1 hu
      obtain ⟨b₁, rfl⟩ := (mem_symmSplitNetwork_boundary_iff N hsym u).1 huB
      obtain ⟨b₂, rfl⟩ := (mem_symmSplitNetwork_boundary_iff N hsym v).1 hvB
      have hne : b₁ ≠ b₂ := fun h ↦ huv (congrArg symmSplitBoundary h)
      have hzmem' : symmSplitInternal x q ∈ ((symmSplitNetwork N hsym).route
          (symmSplitBoundaryEquiv N hsym b₁).2 (symmSplitBoundaryEquiv N hsym b₂).2
          (fun h ↦ hne ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext h)))).vertices :=
        hzmem
      rw [symmSplitNetwork_route_vertices N hsym hne, symmSplitRouteList_def,
        List.mem_map] at hzmem'
      obtain ⟨y, hy, hy_eq⟩ := hzmem'
      have hyx : y = x.1 :=
        (symmSplitProj_symmSplitLiftVertex_of_mem b₁.2 b₂.2
          (Subtype.coe_ne_coe.2 hne) hy).symm.trans (congrArg (symmSplitProj N hsym) hy_eq)
      subst hyx
      rw [symmSplitLiftVertex_of_mem_route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) hy
        (N.mem_internalVertices_iff.1 x.2)] at hy_eq
      exact ⟨⟨b₁.1, N.mem_sourcesOf_iff.2 ⟨b₁.2, b₂.1, b₂.2, Subtype.coe_ne_coe.2 hne, hy⟩⟩,
        rfl, eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj hy_eq)).2⟩
    obtain ⟨b₁, rfl, hq₁⟩ := extract_src u₁ hu₁
    obtain ⟨b₂, rfl, hq₂⟩ := extract_src u₂ hu₂
    have hrel : symmEndpointRel N x.1 b₁.1 b₂.1 :=
      (symmEndpointSetoid_r hsym).1 (Quotient.exact (hq₁.trans hq₂.symm))
    have hz_mem : ∀ {a b' : V} (haB : a ∈ N.boundary) (hb'B : b' ∈ N.boundary) (hne : a ≠ b')
        (haS : a ∈ N.sourcesOf x.1),
        Quotient.mk (symmEndpointSetoid N hsym x.1) ⟨a, haS⟩ = q →
        x.1 ∈ (N.route haB hb'B hne).vertices →
        symmSplitInternal x q ∈ (symmSplitNetwork N hsym).routeVertices
          (symmSplitBoundary ⟨a, haB⟩) (symmSplitBoundary ⟨b', hb'B⟩) := by
      intro a b' haB hb'B hne haS hqa hxm
      have hne' : (⟨a, haB⟩ : {v // v ∈ N.boundary}) ≠ ⟨b', hb'B⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      refine mem_routeVertices_iff.2 ⟨(symmSplitBoundaryEquiv N hsym ⟨a, haB⟩).2,
        (symmSplitBoundaryEquiv N hsym ⟨b', hb'B⟩).2, fun h ↦ hne' (symmSplitBoundary_inj.1 h), ?_⟩
      change symmSplitInternal x q ∈ ((symmSplitNetwork N hsym).route
        (symmSplitBoundaryEquiv N hsym ⟨a, haB⟩).2
        (symmSplitBoundaryEquiv N hsym ⟨b', hb'B⟩).2
        (fun h ↦ hne' ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext h)))).vertices
      rw [symmSplitNetwork_route_vertices N hsym hne', symmSplitRouteList_def, List.mem_map]
      exact ⟨x.1, hxm, (symmSplitLiftVertex_of_mem_route haB hb'B hne hxm
        (N.mem_internalVertices_iff.1 x.2)).trans (congrArg (symmSplitInternal x) hqa)⟩
    have hlift : ∀ {c : V}, symmEndpointRel N x.1 b₁.1 c →
        ∀ hcS : c ∈ N.sourcesOf x.1,
          Quotient.mk (symmEndpointSetoid N hsym x.1) ⟨c, hcS⟩ = q →
          symmEndpointRel (symmSplitNetwork N hsym) (symmSplitInternal x q)
            (symmSplitBoundary ⟨b₁.1, (N.mem_sourcesOf_iff.1 b₁.2).1⟩)
            (symmSplitBoundary ⟨c, (N.mem_sourcesOf_iff.1 hcS).1⟩) := by
      intro c hc; induction hc with
      | refl => intro _ _; exact symmEndpointRel_refl _ _ _
      | @tail d e hbd hde ih =>
        intro heS hqe
        have hde' : x.1 ∈ N.routeVertices d e := symmEndpointStep_iff.1 hde
        obtain ⟨hdB, heB, hne, hxd⟩ := mem_routeVertices_iff.1 hde'
        have hdS : d ∈ N.sourcesOf x.1 := N.mem_sourcesOf_iff.2 ⟨hdB, e, heB, hne, hxd⟩
        have hqd : Quotient.mk (symmEndpointSetoid N hsym x.1) ⟨d, hdS⟩ = q :=
          (Quotient.sound ((symmEndpointSetoid_r hsym).2 (Relation.ReflTransGen.single hde))).trans
            hqe
        exact Relation.ReflTransGen.tail (ih hdS hqd)
          (symmEndpointStep_iff.2 (hz_mem hdB heB hne hdS hqd hxd))
    exact hlift hrel b₂.2 hq₂

/-- `symmSplitNetwork N hsym` has the same Path Correlation Data as `N`. -/
theorem symmSplitNetwork_samePCD (N : NetworkGraph V) (hsym : N.HasSymmetricRouting) :
    N.SamePCD (symmSplitNetwork N hsym) (symmSplitBoundaryEquiv N hsym) := by
  have hwl : ∀ l : List (SymmSplitVertex N hsym),
      pathLength (symmSplitNetwork N hsym).weight l =
        pathLength N.weight (l.map (symmSplitProj N hsym)) :=
    fun l ↦ (pathLength_map N.weight (symmSplitProj N hsym) l).symm
  rw [NetworkGraph.samePCD_def]; refine ⟨fun b₁ b₂ ↦ ?_, fun b b₁ b₂ ↦ ?_, fun b₁ b₂ b ↦ ?_⟩
  · by_cases h : b₁ = b₂
    · subst h; simp
    · rw [N.routeLength_eq b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h),
        (symmSplitNetwork N hsym).routeLength_eq (symmSplitBoundaryEquiv N hsym b₁).2
          (symmSplitBoundaryEquiv N hsym b₂).2
          (fun heq ↦ h ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext heq))),
        hwl, symmSplitNetwork_route_vertices N hsym h, symmSplitRouteList_map_proj]
  · by_cases h₁ : b = b₁
    · subst h₁; simp [NetworkGraph.pcdSource_def]
    · by_cases h₂ : b = b₂
      · subst h₂; simp [NetworkGraph.pcdSource_def]
      · rw [N.pcdSource_eq b.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂),
          (symmSplitNetwork N hsym).pcdSource_eq (symmSplitBoundaryEquiv N hsym b).2
            (symmSplitBoundaryEquiv N hsym b₁).2 (symmSplitBoundaryEquiv N hsym b₂).2
            (fun heq ↦ h₁ ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext heq)))
            (fun heq ↦ h₂ ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext heq))),
          hwl, symmSplitNetwork_route_vertices N hsym h₁, symmSplitNetwork_route_vertices N hsym h₂,
          symmSplitRouteList_def, symmSplitRouteList_def,
          commonPrefix_map_of_left_inv
            (fun _ ha ↦ symmSplitProj_symmSplitLiftVertex_of_mem b.2 b₁.2
              (Subtype.coe_ne_coe.2 h₁) ha)
            (fun _ ha ↦ symmSplitProj_symmSplitLiftVertex_of_mem b.2 b₂.2
              (Subtype.coe_ne_coe.2 h₂) ha),
          List.map_map]
        rw [(List.map_congr_left fun x hv ↦ symmSplitProj_symmSplitLiftVertex_of_mem b.2 b₁.2
          (Subtype.coe_ne_coe.2 h₁) ((commonPrefix_isPrefix_left _ _).subset hv) :
          (commonPrefix (N.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices
              (N.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices).map
            (symmSplitProj N hsym ∘ symmSplitLiftVertex N hsym b.1 b.2) =
          (commonPrefix (N.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices
              (N.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices).map id),
          List.map_id]
  · by_cases h₁ : b₁ = b
    · subst h₁; simp [NetworkGraph.pcdReceiver_def]
    · by_cases h₂ : b₂ = b
      · subst h₂; simp [NetworkGraph.pcdReceiver_def]
      · have hb₁ := Subtype.coe_ne_coe.2 h₁; have hb₂ := Subtype.coe_ne_coe.2 h₂
        rw [N.pcdReceiver_eq b₁.2 b₂.2 b.2 hb₁ hb₂,
          (symmSplitNetwork N hsym).pcdReceiver_eq
            (symmSplitBoundaryEquiv N hsym b₁).2 (symmSplitBoundaryEquiv N hsym b₂).2
            (symmSplitBoundaryEquiv N hsym b).2
            (fun heq ↦ h₁ ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext heq)))
            (fun heq ↦ h₂ ((symmSplitBoundaryEquiv N hsym).injective (Subtype.ext heq))),
          hwl, symmSplitNetwork_route_vertices N hsym h₁,
          symmSplitNetwork_route_vertices N hsym h₂]
        obtain ⟨i₁, i₂, s, hr₁, hr₂, hcs, hdisj⟩ :=
          N.eq_path_receiverJunction b₁.2 b₂.2 b.2 hb₁ hb₂
        let j := N.receiverJunction b₁.2 b₂.2 b.2 hb₁ hb₂
        have hsuf_eq : (j :: s).map (symmSplitLiftVertex N hsym b₁.1 b₁.2) =
            (j :: s).map (symmSplitLiftVertex N hsym b₂.1 b₂.2) :=
          List.map_congr_left fun _ hv ↦ symmSplitLiftVertex_eq_of_shared_receiver b₁.2 b₂.2 b.2
            hb₁ hb₂ (hr₁ ▸ List.mem_append_right i₁ hv) (hr₂ ▸ List.mem_append_right i₂ hv)
        have hdisj' : List.Disjoint (i₁.map (symmSplitLiftVertex N hsym b₁.1 b₁.2))
            (i₂.map (symmSplitLiftVertex N hsym b₂.1 b₂.2)) := by
          intro _ hz₁ hz₂
          obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.1 hz₁
          obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.1 hz₂
          have hx_eq : x₁ = x₂ :=
            (symmSplitProj_symmSplitLiftVertex_of_mem b₁.2 b.2 hb₁
              (hr₁ ▸ List.mem_append_left _ hx₁)).symm.trans
                ((congrArg (symmSplitProj N hsym) heq.symm).trans
                  (symmSplitProj_symmSplitLiftVertex_of_mem b₂.2 b.2 hb₂
                    (hr₂ ▸ List.mem_append_left _ hx₂)))
          exact hdisj hx₁ (hx_eq ▸ hx₂)
        rw [show commonSuffix (symmSplitRouteList N hsym b₁.2 b.2 hb₁)
              (symmSplitRouteList N hsym b₂.2 b.2 hb₂) =
            (j :: s).map (symmSplitLiftVertex N hsym b₁.1 b₁.2) by
              rw [symmSplitRouteList_def, symmSplitRouteList_def, hr₁, hr₂, List.map_append,
                List.map_append, hsuf_eq]; exact commonSuffix_append_of_disjoint_inits hdisj',
          ← hcs, List.map_map]
        rw [(List.map_congr_left fun x hv ↦ symmSplitProj_symmSplitLiftVertex_of_mem b₁.2 b.2 hb₁
          (hr₁ ▸ List.mem_append_right i₁ hv) :
          (j :: s).map (symmSplitProj N hsym ∘ symmSplitLiftVertex N hsym b₁.1 b₁.2) =
            (j :: s).map id), List.map_id]

end SymmetricVertexSplitting

end Papers.arxiv_1804_04574
