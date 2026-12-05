module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.Examples
public import Papers.arxiv_1804_04574.Reconstruction
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Counterexamples on Tree Consistency in Network Graph Reconstruction

This module formalizes two complementary finite counterexamples clarifying the exact role of
shared-endpoint versus all-pairs tree consistency in network graph reconstruction from Path
Correlation Data (PCD):

1. **Vertex splitting violates all-pairs tree consistency**
   (`deltaSplitNetwork_not_isAllPairsTreeConsistent`,
   `deltaNetwork_no_allPairs_compliant_samePCD`): the symmetric delta network `deltaNetwork`
   satisfies `IsAllPairsTreeConsistent`, yet its unique compliant general-routing partner
   `deltaSplitNetwork` fails `IsAllPairsTreeConsistent` (routes `P(0, 1) = [0, 3, 7, 1]` and
   `P(1, 0) = [1, 4, 6, 0]` have disconnected intersection `{0, 1}`), so no all-pairs
   tree-consistent network graph can be both compliant and PCD-equivalent to `deltaNetwork`.
2. **Shared-endpoint tree consistency alone does not guarantee existence of a compliant
   representative** (`g5Network`, `g5Network_no_compliant_samePCD`): the `8`-vertex network
   `g5Network` satisfies all `NetworkGraph` axioms (shared-source and shared-receiver tree
   consistency, `NoUnusedEdges`, and `HasNoIsolatedInternal`), yet admits no compliant network
   graph with the same Path Correlation Data in any universe because suppressing its degree-`(1, 1)`
   internal vertex `7` along `P(0, 1) = [0, 5, 7, 6, 1]` conflicts with the direct arc `(5, 6)` of
   unit weight along `P(2, 3) = [2, 5, 6, 3]`.

## Main declarations

- **All-pairs tree consistency and vertex splitting**:
  `NetworkIso.isAllPairsTreeConsistent_iff`, `deltaSplitNetwork_not_isAllPairsTreeConsistent`,
  `deltaNetwork_no_allPairs_compliant_samePCD`.
- **Shared-endpoint counterexample to compliant existence**:
  `g5Boundary`, `g5Adj`, `g5Route`, `g5Network`, `g5Network_not_isAllPairsTreeConsistent`,
  `g5Network_noUnusedEdges`, `g5Network_hasNoIsolatedInternal`, `g5Network_no_compliant_samePCD`.

## Source correspondence

- `section2.tex` (`arXiv:1804.04574v2`):
  - Section 2.1, Definition 1 (all-pairs vs. shared-endpoint tree consistency):
    `deltaSplitNetwork_not_isAllPairsTreeConsistent`, `g5Network_not_isAllPairsTreeConsistent`.
  - Theorem 2.1 (existence of a compliant representative in each PCD class):
    `deltaNetwork_no_allPairs_compliant_samePCD`, `g5Network_no_compliant_samePCD`.
- `section4.tex`:
  - Section 4.2, Figure 17 (compliant split of the symmetric delta network):
    `deltaSplitNetwork_not_isAllPairsTreeConsistent`, `deltaNetwork_no_allPairs_compliant_samePCD`.

## Formalization notes

In `section2.tex` (Definition 1 and Theorem 2.1), defining every network graph to satisfy all-pairs
tree consistency excludes the compliant split representatives produced from separable all-pairs
tree-consistent inputs such as `deltaNetwork`, whereas weakening the definition of network graph to
shared-source and shared-receiver tree consistency without retaining `IsAllPairsTreeConsistent` on
the input allows `g5Network`, whose PCD class contains no compliant representative. Thus
`NetworkGraph` carries shared-endpoint tree consistency while the cleaning existence theorem assumes
`IsAllPairsTreeConsistent` on the input. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

/-! ### Counterexample 1: Vertex Splitting Violates All-Pairs Tree Consistency -/

section DeltaAllPairsCounterexample

private lemma isAllPairsTreeConsistent_of_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) (h₁ : N₁.IsAllPairsTreeConsistent) :
    N₂.IsAllPairsTreeConsistent := by
  rw [NetworkGraph.isAllPairsTreeConsistent_def] at h₁ ⊢
  intro b₁ b₁' b₂ b₂' h1 h1' hne₁ h2 h2' hne₂
  have hu1 : φ.toEquiv.symm b₁ ∈ N₁.boundary := (φ.mem_boundary_iff _).1 (by simpa using h1)
  have hu1' : φ.toEquiv.symm b₁' ∈ N₁.boundary := (φ.mem_boundary_iff _).1 (by simpa using h1')
  have hu2 : φ.toEquiv.symm b₂ ∈ N₁.boundary := (φ.mem_boundary_iff _).1 (by simpa using h2)
  have hu2' : φ.toEquiv.symm b₂' ∈ N₁.boundary := (φ.mem_boundary_iff _).1 (by simpa using h2')
  have hne1' : φ.toEquiv.symm b₁ ≠ φ.toEquiv.symm b₁' := φ.toEquiv.symm.injective.ne hne₁
  have hne2' : φ.toEquiv.symm b₂ ≠ φ.toEquiv.symm b₂' := φ.toEquiv.symm.injective.ne hne₂
  have hr1 : (N₂.route h1 h1' hne₁).vertices =
      (N₁.route hu1 hu1' hne1').vertices.map φ.toEquiv :=
    (N₂.route_vertices_congr (φ.toEquiv.apply_symm_apply b₁).symm
      (φ.toEquiv.apply_symm_apply b₁').symm h1 h1' hne₁ _ _ _).trans
      (φ.map_route_vertices hu1 hu1' hne1')
  have hr2 : (N₂.route h2 h2' hne₂).vertices =
      (N₁.route hu2 hu2' hne2').vertices.map φ.toEquiv :=
    (N₂.route_vertices_congr (φ.toEquiv.apply_symm_apply b₂).symm
      (φ.toEquiv.apply_symm_apply b₂').symm h2 h2' hne₂ _ _ _).trans
      (φ.map_route_vertices hu2 hu2' hne2')
  rw [hr1, hr2]
  exact (h₁ hu1 hu1' hne1' hu2 hu2' hne2').map φ.toEquiv.injective

/-- Network graph isomorphisms preserve and reflect all-pairs tree consistency. -/
theorem NetworkIso.isAllPairsTreeConsistent_iff {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) :
    N₁.IsAllPairsTreeConsistent ↔ N₂.IsAllPairsTreeConsistent :=
  ⟨isAllPairsTreeConsistent_of_iso φ, isAllPairsTreeConsistent_of_iso φ.symm⟩

/-- The compliant split delta network `deltaSplitNetwork` violates `IsAllPairsTreeConsistent`:
routes `P(0, 1) = [0, 3, 7, 1]` and `P(1, 0) = [1, 4, 6, 0]` share both endpoints `0` and `1`
with disjoint non-empty internal subpaths `[3, 7]` and `[4, 6]`. -/
theorem deltaSplitNetwork_not_isAllPairsTreeConsistent :
    ¬ deltaSplitNetwork.IsAllPairsTreeConsistent := by
  have hb0 : (0 : Fin 9) ∈ deltaSplitNetwork.boundary := by decide
  have hb1 : (1 : Fin 9) ∈ deltaSplitNetwork.boundary := by decide
  have h01 : (0 : Fin 9) ≠ 1 := by decide
  have h10 : (1 : Fin 9) ≠ 0 := by decide
  have hr01 : (deltaSplitNetwork.route hb0 hb1 h01).vertices = [0, 3, 7, 1] :=
    (mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 h01).trans rfl
  have hr10 : (deltaSplitNetwork.route hb1 hb0 h10).vertices = [1, 4, 6, 0] :=
    (mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 hb0 h10).trans rfl
  have hn3 : (3 : Fin 9) ∉ ([1, 4, 6, 0] : List (Fin 9)) := by decide
  refine not_allPairs_of_pair hb0 hb1 h01 hb1 hb0 h10
    (p₁ := []) (x := 0) (m₁ := [3, 7]) (y := 1) (s₁ := []) hr01
    (by rw [hr10]; decide) (by rw [hr10]; decide) (fun p₂ s₂ h ↦ ?_) (fun p₂ s₂ h ↦ ?_)
  · exact hn3 (by rw [hr10] at h; rw [h]; simp)
  · exact hn3 (by rw [hr10] at h; rw [h]; simp)

/-- Although `deltaNetwork` satisfies `IsAllPairsTreeConsistent`, no compliant network graph
sharing the same Path Correlation Data as `deltaNetwork` can satisfy `IsAllPairsTreeConsistent`. -/
theorem deltaNetwork_no_allPairs_compliant_samePCD {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (hc : N.IsCompliant)
    (eB : {b // b ∈ deltaNetwork.boundary} ≃ {b // b ∈ N.boundary})
    (hsame : deltaNetwork.SamePCD N eB) :
    ¬ N.IsAllPairsTreeConsistent := by
  intro hall
  obtain ⟨φ, _⟩ := networkIso_of_samePCD_isCompliant deltaSplitNetwork N
    deltaSplitNetwork_isCompliant hc (delta_samePCD.symm.trans hsame)
  exact deltaSplitNetwork_not_isAllPairsTreeConsistent (φ.isAllPairsTreeConsistent_iff.2 hall)

end DeltaAllPairsCounterexample

/-! ### Counterexample 2: Shared-Endpoint Tree Consistency Without Compliant Partner -/

section G5SharedEndpointCounterexample

/-- Boundary vertex set `{0, 1, 2, 3, 4}` in `Fin 8` for `g5Network`. -/
def g5Boundary : Finset (Fin 8) := {0, 1, 2, 3, 4}

/-- Directed adjacency relation of `g5Network` on `Fin 8`: direct boundary arcs outside the six
multi-hop pairs `(0, 1), (2, 3), (0, 4), (2, 4), (4, 1), (4, 3)` together with the nine internal
arcs `(0, 5), (2, 5), (4, 6), (5, 4), (5, 6), (5, 7), (7, 6), (6, 1), (6, 3)`. -/
def g5Adj (u v : Fin 8) : Prop :=
  (u.1 < 5 ∧ v.1 < 5 ∧ u ≠ v ∧
    (u, v) ∉ ([(0, 1), (2, 3), (0, 4), (2, 4), (4, 1), (4, 3)] : List (Fin 8 × Fin 8))) ∨
  (u, v) ∈ ([(0, 5), (2, 5), (4, 6), (5, 4), (5, 6), (5, 7), (7, 6), (6, 1), (6, 3)] :
    List (Fin 8 × Fin 8))

/-- Decidability of `g5Adj`. -/
instance instDecidableRelG5Adj : DecidableRel g5Adj := fun u v ↦ by unfold g5Adj; infer_instance

/-- Directed route table on `Fin 8` for `g5Network`, routing `P(0, 1) = [0, 5, 7, 6, 1]`,
`P(2, 3) = [2, 5, 6, 3]`, `P(0, 4) = [0, 5, 4]`, `P(2, 4) = [2, 5, 4]`, `P(4, 1) = [4, 6, 1]`,
`P(4, 3) = [4, 6, 3]`, and all remaining distinct boundary pairs along direct two-vertex paths. -/
def g5Route (b₁ b₂ : Fin 8) : List (Fin 8) :=
  if b₁.1 < 5 ∧ b₂.1 < 5 ∧ b₁ ≠ b₂ then
    match b₁.1, b₂.1 with
    | 0, 1 => [0, 5, 7, 6, 1]
    | 2, 3 => [2, 5, 6, 3]
    | 0, 4 => [0, 5, 4]
    | 2, 4 => [2, 5, 4]
    | 4, 1 => [4, 6, 1]
    | 4, 3 => [4, 6, 3]
    | _, _ => [b₁, b₂]
  else []

private def g5SrcPar (b u : Fin 8) : Option (Fin 8) :=
  match b.1, u.1 with
  | 0, 5 => some 0 | 0, 4 => some 5 | 0, 7 => some 5 | 0, 6 => some 7 | 0, 1 => some 6
  | 2, 5 => some 2 | 2, 4 => some 5 | 2, 6 => some 5 | 2, 3 => some 6
  | 4, 6 => some 4 | 4, 1 => some 6 | 4, 3 => some 6
  | _, _ => none

private def g5SrcRank (b u : Fin 8) : ℕ :=
  match b.1, u.1 with
  | 0, 5 => 1 | 0, 4 => 2 | 0, 7 => 2 | 0, 6 => 3 | 0, 1 => 4
  | 2, 5 => 1 | 2, 4 => 2 | 2, 6 => 2 | 2, 3 => 3
  | 4, 6 => 1 | 4, 1 => 2 | 4, 3 => 2
  | _, _ => 0

private lemma g5_src : ∀ {b b₁ b₂ : Fin 8},
    b ∈ g5Boundary → b₁ ∈ g5Boundary → b₂ ∈ g5Boundary →
    b ≠ b₁ → b ≠ b₂ → PathsIntersectConnected (g5Route b b₁) (g5Route b b₂) :=
  shared_source_of_local_tree g5SrcPar g5SrcRank
    (fun b {u v} huv ↦ by fin_cases b <;> revert u v huv <;> decide)
    (by decide) (by decide) (by decide)

private def g5RcvPar (b u : Fin 8) : Option (Fin 8) :=
  match b.1, u.1 with
  | 1, 6 => some 1 | 1, 4 => some 6 | 1, 7 => some 6 | 1, 5 => some 7 | 1, 0 => some 5
  | 3, 6 => some 3 | 3, 4 => some 6 | 3, 5 => some 6 | 3, 2 => some 5
  | 4, 5 => some 4 | 4, 0 => some 5 | 4, 2 => some 5
  | _, _ => none

private def g5RcvRank (b u : Fin 8) : ℕ :=
  match b.1, u.1 with
  | 1, 6 => 1 | 1, 4 => 2 | 1, 7 => 2 | 1, 5 => 3 | 1, 0 => 4
  | 3, 6 => 1 | 3, 4 => 2 | 3, 5 => 2 | 3, 2 => 3
  | 4, 5 => 1 | 4, 0 => 2 | 4, 2 => 2
  | _, _ => 0

private lemma g5_rcv : ∀ {b b₁ b₂ : Fin 8},
    b ∈ g5Boundary → b₁ ∈ g5Boundary → b₂ ∈ g5Boundary →
    b₁ ≠ b → b₂ ≠ b → PathsIntersectConnected (g5Route b₁ b) (g5Route b₂ b) := by
  intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
  have hpic := shared_source_of_local_tree (boundary := g5Boundary)
    (routeList := fun x y ↦ (g5Route y x).reverse) g5RcvPar g5RcvRank
    (fun c {u v} huv ↦ by fin_cases c <;> revert u v huv <;> decide)
    (by decide) (by decide) (by decide) hb hb₁ hb₂ h₁.symm h₂.symm
  simpa using hpic.reverse_left.reverse_right

/-- Unit-weight `8`-vertex network graph (`V^B = {0, 1, 2, 3, 4}`, `V^I = {5, 6, 7}`) satisfying
shared-source and shared-receiver tree consistency whose PCD class admits no compliant network
graph. -/
def g5Network : NetworkGraph (Fin 8) :=
  mkFiniteNetwork ⟨g5Adj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) g5Boundary g5Route
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact g5_src hb hb₁ hb₂ h₁ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact g5_rcv hb hb₁ hb₂ h₁ h₂)

private lemma g5_route {b₁ b₂ : Fin 8} (hb₁ : b₁ ∈ g5Network.boundary)
    (hb₂ : b₂ ∈ g5Network.boundary) (hne : b₁ ≠ b₂) :
    (g5Network.route hb₁ hb₂ hne).vertices = g5Route b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `g5Network` violates all-pairs tree consistency: `P(0, 1) = [0, 5, 7, 6, 1]` and
`P(2, 3) = [2, 5, 6, 3]` both traverse `5` and `6` with differing intermediate subpaths `[7]` and
`[]`. -/
theorem g5Network_not_isAllPairsTreeConsistent : ¬ g5Network.IsAllPairsTreeConsistent := by
  have hb0 : (0 : Fin 8) ∈ g5Network.boundary := by decide
  have hb1 : (1 : Fin 8) ∈ g5Network.boundary := by decide
  have hb2 : (2 : Fin 8) ∈ g5Network.boundary := by decide
  have hb3 : (3 : Fin 8) ∈ g5Network.boundary := by decide
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have h23 : (2 : Fin 8) ≠ 3 := by decide
  have hr01 : (g5Network.route hb0 hb1 h01).vertices = [0] ++ 5 :: [7] ++ 6 :: [1] :=
    (g5_route hb0 hb1 h01).trans rfl
  have hr23 : (g5Network.route hb2 hb3 h23).vertices = [2, 5, 6, 3] :=
    (g5_route hb2 hb3 h23).trans rfl
  have hn7 : (7 : Fin 8) ∉ ([2, 5, 6, 3] : List (Fin 8)) := by decide
  refine not_allPairs_of_pair hb0 hb1 h01 hb2 hb3 h23 hr01
    (by rw [hr23]; decide) (by rw [hr23]; decide) (fun p₂ s₂ h ↦ ?_) (fun p₂ s₂ h ↦ ?_)
  · exact hn7 (by rw [hr23] at h; rw [h]; simp)
  · exact hn7 (by rw [hr23] at h; rw [h]; simp)

/-- Every directed arc of `g5Network` is traversed by at least one routing path. -/
theorem g5Network_noUnusedEdges : g5Network.NoUnusedEdges :=
  noUnusedEdges_of_routes g5_route (fun u v (huv : g5Adj u v) ↦ by
    fin_cases u <;> revert v huv <;> decide)

/-- Every internal vertex of `g5Network` is incident to an edge of `g5Network.graph`. -/
theorem g5Network_hasNoIsolatedInternal : g5Network.HasNoIsolatedInternal := fun x hx ↦ by
  rw [NetworkGraph.mem_internalVertices_iff] at hx
  exact (by decide : ∀ y : Fin 8, y ∉ g5Boundary →
    (∃ u : Fin 8, g5Adj u y) ∨ (∃ w : Fin 8, g5Adj y w)) x hx

private lemma isolated_internal_false {V : Type*} [Fintype V] [DecidableEq V]
    {N : NetworkGraph V} (hc : N.IsCompliant) {u v z : V}
    (hu : u ∈ N.boundary) (hv : v ∈ N.boundary) (hne : u ≠ v)
    (hzI : z ∈ N.internalVertices) (hz : z ∈ (N.route hu hv hne).vertices)
    (hsrc_only : ∀ w (hw : w ∈ N.boundary) (huw : u ≠ w),
      z ∈ (N.route hu hw huw).vertices → w = v)
    (hrcv_only : ∀ u' (hu' : u' ∈ N.boundary) (hu'v : u' ≠ v),
      z ∈ (N.route hu' hv hu'v).vertices → u' = u) : False := by
  rcases hc with ⟨hno, hiso, hnt, hns⟩
  have huS : u ∈ N.sourcesOf z := N.mem_sourcesOf_iff.2 ⟨hu, v, hv, hne, hz⟩
  have hvR : v ∈ N.receiversOf z := N.mem_receiversOf_iff.2 ⟨u, hu, hv, hne, hz⟩
  by_cases hexS : ∃ u' ∈ N.sourcesOf z, u' ≠ u
  · obtain ⟨u', hu'S, hu'ne⟩ := hexS
    obtain ⟨hu'B, v', hv'B, hne', hz'⟩ := N.mem_sourcesOf_iff.1 hu'S
    have hv'R : v' ∈ N.receiversOf z := N.mem_receiversOf_iff.2 ⟨u', hu'B, hv'B, hne', hz'⟩
    have hv'ne : v' ≠ v := fun heq ↦ by
      subst heq; exact hu'ne (hrcv_only u' hu'B hne' hz')
    refine hns z hzI (by
      rw [N.isSeparable_def]
      refine ⟨hzI, {u}, N.sourcesOf z \ {u}, {v}, N.receiversOf z \ {v},
        ⟨u, Finset.mem_singleton_self u⟩,
        ⟨u', Finset.mem_sdiff.2 ⟨hu'S, Finset.notMem_singleton.2 hu'ne⟩⟩,
        ⟨v, Finset.mem_singleton_self v⟩,
        ⟨v', Finset.mem_sdiff.2 ⟨hv'R, Finset.notMem_singleton.2 hv'ne⟩⟩,
        Finset.disjoint_sdiff, Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 huS),
        Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hvR), ?_, ?_⟩
      · intro b hbS b' hb'R hb hb' hbb' hzm
        have hbu : b = u := Finset.mem_singleton.1 hbS; subst hbu
        exact (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hb'R).2)
          (hsrc_only b' hb' hbb' hzm)
      · intro b hbS b' hb'R hb hb' hbb' hzm
        have hb'v : b' = v := Finset.mem_singleton.1 hb'R; subst hb'v
        exact (Finset.notMem_singleton.1 (Finset.mem_sdiff.1 hbS).2)
          (hrcv_only b hb hbb' hzm))
  · have honly_route : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
        (h₁₂ : b₁ ≠ b₂), z ∈ (N.route hb₁ hb₂ h₁₂).vertices →
        (N.route hb₁ hb₂ h₁₂).vertices = (N.route hu hv hne).vertices := by
      intro b₁ b₂ hb₁ hb₂ h₁₂ hzm
      have hb₁S : b₁ ∈ N.sourcesOf z := N.mem_sourcesOf_iff.2 ⟨hb₁, b₂, hb₂, h₁₂, hzm⟩
      have hb₁u : b₁ = u := by_contra fun hne_u ↦ hexS ⟨b₁, hb₁S, hne_u⟩
      subst hb₁u
      have hb₂v : b₂ = v := hsrc_only b₂ hb₂ h₁₂ hzm
      exact N.route_vertices_congr rfl hb₂v hb₁ hb₂ h₁₂ hu hv hne
    set l := (N.route hu hv hne).vertices
    have hnd : l.Nodup := N.route_vertices_nodup hu hv hne
    have hzB : z ∉ N.boundary := N.mem_internalVertices_iff.1 hzI
    obtain ⟨p', s', hl'⟩ := List.append_of_mem hz
    have hp_ne : p' ≠ [] := by
      rintro rfl; have hh : l.head? = some u := N.route_vertices_head? hu hv hne
      rw [hl'] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
      exact hzB (hh ▸ hu)
    cases hs' : s' with
    | nil =>
      have hgl : l.getLast? = some v := N.route_vertices_getLast? hu hv hne
      rw [hl', hs', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
        List.getLast?_singleton, Option.some.injEq] at hgl
      exact hzB (hgl ▸ hv)
    | cons c s₀ =>
      set a := p'.getLast hp_ne
      set p₀ := p'.dropLast
      have hl : l = p₀ ++ a :: z :: c :: s₀ := by
        rw [hl', hs']
        conv_lhs => rw [(List.dropLast_append_getLast hp_ne).symm, List.append_assoc,
          List.singleton_append]
      have hza : z ∉ p₀ ++ [a] := by
        have hnd' : ((p₀ ++ [a]) ++ z :: c :: s₀).Nodup := by
          simpa [List.append_assoc] using hl ▸ hnd
        exact fun h ↦ (List.nodup_append.1 hnd').2.2 z h z List.mem_cons_self rfl
      have hzp₀ : z ∉ p₀ := fun h ↦ hza (List.mem_append_left _ h)
      have hin_sub : N.graph.inNeighborSet z ⊆ {a} := by
        intro a' ha'
        rw [Digraph.mem_inNeighborSet_iff] at ha'
        obtain ⟨b₁, b₂, hb₁, hb₂, h₁₂, he⟩ := hno a' z ha'
        have he' : (a', z) ∈ pathArcs l :=
          honly_route hb₁ hb₂ h₁₂ (mem_of_mem_pathArcs he).2 ▸ he
        obtain ⟨q, r, hqr⟩ := mem_pathArcs_iff_exists_append.1 he'
        have hzq : z ∉ q ++ [a'] := by
          have hnd' : ((q ++ [a']) ++ z :: r).Nodup := by
            simpa [List.append_assoc] using hqr ▸ hnd
          exact fun h ↦ (List.nodup_append.1 hnd').2.2 z h z List.mem_cons_self rfl
        have hpre1 : prefixTo l z = (p₀ ++ [a]) ++ [z] := by
          rw [hl, show p₀ ++ a :: z :: c :: s₀ = (p₀ ++ [a]) ++ z :: c :: s₀ by
            simp [List.append_assoc]]
          exact prefixTo_append_cons hza
        have hpre2 : prefixTo l z = (q ++ [a']) ++ [z] := by
          rw [hqr, show q ++ a' :: z :: r = (q ++ [a']) ++ z :: r by simp [List.append_assoc]]
          exact prefixTo_append_cons hzq
        have hlast := congrArg (fun t ↦ t.dropLast.getLast?) (hpre2.symm.trans hpre1)
        simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hlast
      have hout_sub : N.graph.outNeighborSet z ⊆ {c} := by
        intro c' hc'
        rw [Digraph.mem_outNeighborSet_iff] at hc'
        obtain ⟨b₁, b₂, hb₁, hb₂, h₁₂, he⟩ := hno z c' hc'
        have he' : (z, c') ∈ pathArcs l :=
          honly_route hb₁ hb₂ h₁₂ (mem_of_mem_pathArcs he).1 ▸ he
        obtain ⟨q, r, hqr⟩ := mem_pathArcs_iff_exists_append.1 he'
        have hzq : z ∉ q := fun h ↦ (List.nodup_append.1 (hqr ▸ hnd)).2.2 z h z
          List.mem_cons_self rfl
        have hsuf1 : suffixFrom l z = z :: c :: s₀ := by
          rw [hl, show p₀ ++ a :: z :: c :: s₀ = (p₀ ++ [a]) ++ z :: c :: s₀ by
            simp [List.append_assoc]]
          exact suffixFrom_append_cons hza
        have hsuf2 : suffixFrom l z = z :: c' :: r := by
          rw [hqr]; exact suffixFrom_append_cons hzq
        exact (List.cons.inj (List.cons.inj (hsuf2.symm.trans hsuf1)).2).1
      have hin1 : N.graph.inDegree z = 1 := by
        have hge := hno.one_le_inDegree_of_internal hiso hzI
        have hle : N.graph.inDegree z ≤ 1 := by
          rw [Digraph.inDegree_def]
          exact (Set.ncard_le_ncard hin_sub (Set.toFinite _)).trans (by simp)
        omega
      have hout1 : N.graph.outDegree z = 1 := by
        have hge := hno.one_le_outDegree_of_internal hiso hzI
        have hle : N.graph.outDegree z ≤ 1 := by
          rw [Digraph.outDegree_def]
          exact (Set.ncard_le_ncard hout_sub (Set.toFinite _)).trans (by simp)
        omega
      exact hnt z hzI ⟨hzI, hin1, hout1⟩

private lemma adj_and_weight_of_isolated_segment {V : Type*} [Fintype V] [DecidableEq V]
    {N : NetworkGraph V} (hc : N.IsCompliant) {u v x y : V}
    (hu : u ∈ N.boundary) (hv : v ∈ N.boundary) (hne : u ≠ v)
    (hx : x ∈ (N.route hu hv hne).vertices) (hy : y ∈ (N.route hu hv hne).vertices)
    (hxy : prefixLen N.weight (N.route hu hv hne).vertices x <
      prefixLen N.weight (N.route hu hv hne).vertices y)
    (hsrc_bound : ∀ w ∈ N.boundary, w ≠ v → u ≠ w →
      N.pcdSource u v w ≤ prefixLen N.weight (N.route hu hv hne).vertices x)
    (hrcv_bound : ∀ u' ∈ N.boundary, u' ≠ u → u' ≠ v →
      N.pcdReceiver u u' v ≤
        N.routeLength u v - prefixLen N.weight (N.route hu hv hne).vertices y) :
    N.graph.Adj x y ∧
      N.weight x y = prefixLen N.weight (N.route hu hv hne).vertices y -
        prefixLen N.weight (N.route hu hv hne).vertices x := by
  set l := (N.route hu hv hne).vertices
  have hnd : l.Nodup := N.route_vertices_nodup hu hv hne
  have hw : ∀ e ∈ pathArcs l, 0 < N.weight e.1 e.2 :=
    fun _ he ↦ N.route_arcs_weight_pos hu hv hne he
  obtain ⟨p, s, hlx⟩ := List.append_of_mem hx
  have hys : y ∈ s := by
    have hy' : y ∈ p ++ x :: s := hlx ▸ hy
    simp only [List.mem_append, List.mem_cons] at hy'
    rcases hy' with hyp | rfl | hys
    · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hyp
      have hlt := prefixLen_lt_of_before hnd hw (p := p₁) (x := y) (m := p₂) (y := x) (s := s)
        (by simpa [List.append_assoc] using hlx)
      linarith
    · exact (lt_irrefl _ hxy).elim
    · exact hys
  obtain ⟨m, s₂, rfl⟩ := List.append_of_mem hys
  cases hm : m with
  | cons z m' =>
    have hl : l = p ++ x :: (z :: m') ++ y :: s₂ := by
      rw [hlx, hm]; simp [List.append_assoc]
    have hz : z ∈ l := by rw [hl]; simp
    have hxz : prefixLen N.weight l x < prefixLen N.weight l z :=
      prefixLen_lt_of_before hnd hw (p := p) (x := x) (m := []) (y := z) (s := m' ++ y :: s₂)
        (by simpa [List.append_assoc] using hl)
    have hzy : prefixLen N.weight l z < prefixLen N.weight l y :=
      prefixLen_lt_of_before hnd hw (p := p ++ [x]) (x := z) (m := m') (y := y) (s := s₂)
        (by simpa [List.append_assoc] using hl)
    have hdx_nn : 0 ≤ prefixLen N.weight l x := prefixLen_nonneg (fun e he ↦ (hw e he).le) x
    have hdy_le : prefixLen N.weight l y ≤ pathLength N.weight l := by
      have hsum := prefixLen_add_suffixLen N.weight hnd hy
      have hsuf := suffixLen_nonneg (fun e he ↦ (hw e he).le) y
      linarith
    have hzB : z ∉ N.boundary := by
      intro hzB
      rcases N.route_no_internal_boundary hu hv hne hz hzB with rfl | rfl
      · have h0 := (prefixLen_eq_zero_iff hnd hw hz).2 (N.route_vertices_head? hu hv hne)
        linarith
      · have hlen := (prefixLen_eq_pathLength_iff hnd hw hz).2
          (N.route_vertices_getLast? hu hv hne)
        linarith
    refine (isolated_internal_false hc hu hv hne (N.mem_internalVertices_iff.2 hzB) hz ?_ ?_).elim
    · intro w hwB huw hzw
      by_contra hwv
      have hle := (N.le_pcdSource_iff_mem_route hu hv hwB hne huw hz).2 hzw
      have hbnd := hsrc_bound w hwB hwv huw
      linarith
    · intro u' hu'B hu'v hzu'
      by_contra hu'u
      have hle := (N.le_pcdReceiver_iff_mem_route hu hu'B hv hne hu'v hz).2 hzu'
      have hsum := prefixLen_add_suffixLen N.weight hnd hz
      rw [← N.routeLength_eq hu hv hne] at hsum
      have hbnd := hrcv_bound u' hu'B hu'u hu'v
      linarith
  | nil =>
    have hl : l = p ++ x :: y :: s₂ := by simpa [hm] using hlx
    have harc : (x, y) ∈ pathArcs l := mem_pathArcs_iff_exists_append.2 ⟨p, s₂, hl⟩
    have hxp : x ∉ p :=
      fun h ↦ (List.nodup_append.1 (hl ▸ hnd)).2.2 x h x List.mem_cons_self rfl
    have hypx : y ∉ p ++ [x] := by
      have hnd' : ((p ++ [x]) ++ y :: s₂).Nodup := by simpa [List.append_assoc] using hl ▸ hnd
      exact fun h ↦ (List.nodup_append.1 hnd').2.2 y h y List.mem_cons_self rfl
    have hpx : prefixTo l x = p ++ [x] := by rw [hl]; exact prefixTo_append_cons hxp
    have hpy : prefixTo l y = (p ++ [x]) ++ [y] := by
      rw [hl, show p ++ x :: y :: s₂ = (p ++ [x]) ++ y :: s₂ by simp [List.append_assoc]]
      exact prefixTo_append_cons hypx
    have hlen : pathLength N.weight ((p ++ [x]) ++ [y]) =
        pathLength N.weight (p ++ [x]) + N.weight x y := by
      simpa [List.append_assoc] using pathLength_append_cons N.weight p x [y]
    refine ⟨N.route_arcs_adj hu hv hne harc, ?_⟩
    simp only [prefixLen_def, hpx, hpy, hlen]
    linarith

private lemma prefixLen_eq_of_same_source {V : Type*} [Fintype V] [DecidableEq V]
    {N : NetworkGraph V} {b c₁ c₂ z : V}
    (hb : b ∈ N.boundary) (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary)
    (h₁ : b ≠ c₁) (h₂ : b ≠ c₂)
    (hz₁ : z ∈ (N.route hb hc₁ h₁).vertices) (hz₂ : z ∈ (N.route hb hc₂ h₂).vertices) :
    prefixLen N.weight (N.route hb hc₁ h₁).vertices z =
      prefixLen N.weight (N.route hb hc₂ h₂).vertices z := by
  have hpre := eq_prefix_of_same_head
    (N.route_vertices_nodup hb hc₁ h₁) (N.route_vertices_nodup hb hc₂ h₂)
    (N.route_vertices_head? hb hc₁ h₁) (N.route_vertices_head? hb hc₂ h₂)
    (N.source_tree_consistent hb hc₁ hc₂ h₁ h₂) hz₁ hz₂
  simp only [prefixLen_def, hpre]

private lemma suffixLen_eq_of_same_receiver {V : Type*} [Fintype V] [DecidableEq V]
    {N : NetworkGraph V} {c₁ c₂ b z : V}
    (hc₁ : c₁ ∈ N.boundary) (hc₂ : c₂ ∈ N.boundary) (hb : b ∈ N.boundary)
    (h₁ : c₁ ≠ b) (h₂ : c₂ ≠ b)
    (hz₁ : z ∈ (N.route hc₁ hb h₁).vertices) (hz₂ : z ∈ (N.route hc₂ hb h₂).vertices) :
    suffixLen N.weight (N.route hc₁ hb h₁).vertices z =
      suffixLen N.weight (N.route hc₂ hb h₂).vertices z := by
  have hsuf := eq_suffix_of_same_getLast
    (N.route_vertices_nodup hc₁ hb h₁) (N.route_vertices_nodup hc₂ hb h₂)
    (N.route_vertices_getLast? hc₁ hb h₁) (N.route_vertices_getLast? hc₂ hb h₂)
    (N.receiver_tree_consistent hb hc₁ hc₂ h₁ h₂) hz₁ hz₂
  simp only [suffixLen_def, hsuf]

private lemma pathLength_ones (l : List (Fin 8)) :
    pathLength (fun _ _ ↦ (1 : ℝ)) l = ((pathArcs l).length : ℝ) := by
  rw [pathLength_def]
  induction pathArcs l with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; simp [add_comm]

private lemma g5_routeLength_eq {p q : {b // b ∈ g5Network.boundary}} (hne : p.1 ≠ q.1) :
    g5Network.routeLength p.1 q.1 = ((pathArcs (g5Route p.1 q.1)).length : ℝ) := by
  rw [g5Network.routeLength_eq p.2 q.2 hne, g5_route]
  exact pathLength_ones _

private lemma g5_pcdSource_eq {p q r : {b // b ∈ g5Network.boundary}}
    (h₁ : p.1 ≠ q.1) (h₂ : p.1 ≠ r.1) :
    g5Network.pcdSource p.1 q.1 r.1 =
      ((pathArcs (commonPrefix (g5Route p.1 q.1) (g5Route p.1 r.1))).length : ℝ) := by
  rw [g5Network.pcdSource_eq p.2 q.2 r.2 h₁ h₂, g5_route, g5_route]
  exact pathLength_ones _

private lemma g5_pcdReceiver_eq {p q r : {b // b ∈ g5Network.boundary}}
    (h₁ : p.1 ≠ r.1) (h₂ : q.1 ≠ r.1) :
    g5Network.pcdReceiver p.1 q.1 r.1 =
      ((pathArcs (commonSuffix (g5Route p.1 r.1) (g5Route q.1 r.1))).length : ℝ) := by
  rw [g5Network.pcdReceiver_eq p.2 q.2 r.2 h₁ h₂, g5_route, g5_route]
  exact pathLength_ones _

/-- No compliant network graph in any universe shares the same Path Correlation Data as
`g5Network`: any compliant `SamePCD` partner `N` would contain internal junction vertices `x` and
`y` joined by a direct arc `(x, y)` of weight `2` along `P(b₀, b₁)` and simultaneously of weight
`1` along `P(b₂, b₃)`. -/
theorem g5Network_no_compliant_samePCD {V : Type*} [Fintype V] [DecidableEq V]
    (N : NetworkGraph V) (hc : N.IsCompliant)
    (eB : {b // b ∈ g5Network.boundary} ≃ {b // b ∈ N.boundary}) :
    ¬ g5Network.SamePCD N eB := by
  intro hsame
  rw [NetworkGraph.samePCD_def] at hsame
  rcases hsame with ⟨hlen, hsrc, hrcv⟩
  let g₀ : {b // b ∈ g5Network.boundary} := ⟨0, by decide⟩
  let g₁ : {b // b ∈ g5Network.boundary} := ⟨1, by decide⟩
  let g₂ : {b // b ∈ g5Network.boundary} := ⟨2, by decide⟩
  let g₃ : {b // b ∈ g5Network.boundary} := ⟨3, by decide⟩
  let g₄ : {b // b ∈ g5Network.boundary} := ⟨4, by decide⟩
  have hne_map : ∀ {p q : {b // b ∈ g5Network.boundary}}, p.1 ≠ q.1 → (eB p).1 ≠ (eB q).1 :=
    fun hpq heq ↦ hpq (congrArg Subtype.val (eB.injective (Subtype.ext heq)))
  have h01 : (eB g₀).1 ≠ (eB g₁).1 := hne_map (by decide)
  have h04 : (eB g₀).1 ≠ (eB g₄).1 := hne_map (by decide)
  have h23 : (eB g₂).1 ≠ (eB g₃).1 := hne_map (by decide)
  have h24 : (eB g₂).1 ≠ (eB g₄).1 := hne_map (by decide)
  have h41 : (eB g₄).1 ≠ (eB g₁).1 := hne_map (by decide)
  have h43 : (eB g₄).1 ≠ (eB g₃).1 := hne_map (by decide)
  have hb₀ : (eB g₀).1 ∈ N.boundary := (eB g₀).2
  have hb₁ : (eB g₁).1 ∈ N.boundary := (eB g₁).2
  have hb₂ : (eB g₂).1 ∈ N.boundary := (eB g₂).2
  have hb₃ : (eB g₃).1 ∈ N.boundary := (eB g₃).2
  have hb₄ : (eB g₄).1 ∈ N.boundary := (eB g₄).2
  have mkLen : ∀ (p q : {b // b ∈ g5Network.boundary}) (k : ℕ), p.1 ≠ q.1 →
      (pathArcs (g5Route p.1 q.1)).length = k → N.routeLength (eB p).1 (eB q).1 = k :=
    fun p q k hpq hk ↦ by rw [← hlen p q, g5_routeLength_eq hpq, hk]
  have hL01 : N.routeLength (eB g₀).1 (eB g₁).1 = (4 : ℕ) := mkLen g₀ g₁ 4 (by decide) (by decide)
  have hL23 : N.routeLength (eB g₂).1 (eB g₃).1 = (3 : ℕ) := mkLen g₂ g₃ 3 (by decide) (by decide)
  have hL04 : N.routeLength (eB g₀).1 (eB g₄).1 = (2 : ℕ) := mkLen g₀ g₄ 2 (by decide) (by decide)
  have hL24 : N.routeLength (eB g₂).1 (eB g₄).1 = (2 : ℕ) := mkLen g₂ g₄ 2 (by decide) (by decide)
  have hL41 : N.routeLength (eB g₄).1 (eB g₁).1 = (2 : ℕ) := mkLen g₄ g₁ 2 (by decide) (by decide)
  have hL43 : N.routeLength (eB g₄).1 (eB g₃).1 = (2 : ℕ) := mkLen g₄ g₃ 2 (by decide) (by decide)
  norm_num at hL01 hL23 hL04 hL24 hL41 hL43
  set x := N.sourceJunction hb₀ hb₁ hb₄ h01 h04
  have hx01 : x ∈ (N.route hb₀ hb₁ h01).vertices := N.sourceJunction_mem_left hb₀ hb₁ hb₄ h01 h04
  have hx04 : x ∈ (N.route hb₀ hb₄ h04).vertices := N.sourceJunction_mem_right hb₀ hb₁ hb₄ h01 h04
  have hpx01 : prefixLen N.weight (N.route hb₀ hb₁ h01).vertices x = 1 := by
    rw [N.prefixLen_sourceJunction_eq_pcdSource hb₀ hb₁ hb₄ h01 h04, ← hsrc g₀ g₁ g₄,
      g5_pcdSource_eq (by decide) (by decide)]
    exact_mod_cast (by decide :
      (pathArcs (commonPrefix (g5Route 0 1) (g5Route 0 4))).length = 1)
  have hpx04 : prefixLen N.weight (N.route hb₀ hb₄ h04).vertices x = 1 :=
    (prefixLen_eq_of_same_source hb₀ hb₄ hb₁ h04 h01 hx04 hx01).trans hpx01
  have hsx04 : suffixLen N.weight (N.route hb₀ hb₄ h04).vertices x = 1 := by
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₀ hb₄ h04) hx04
    rw [← N.routeLength_eq hb₀ hb₄ h04, hL04, hpx04] at hsum; linarith
  have hx24 : x ∈ (N.route hb₂ hb₄ h24).vertices := by
    refine (N.le_pcdReceiver_iff_mem_route hb₀ hb₂ hb₄ h04 h24 hx04).1 ?_
    have hpcd : N.pcdReceiver (eB g₀).1 (eB g₂).1 (eB g₄).1 = 1 := by
      rw [← hrcv g₀ g₂ g₄, g5_pcdReceiver_eq (by decide) (by decide)]
      exact_mod_cast (by decide :
        (pathArcs (commonSuffix (g5Route 0 4) (g5Route 2 4))).length = 1)
    linarith
  have hpx24 : prefixLen N.weight (N.route hb₂ hb₄ h24).vertices x = 1 := by
    have hsx24 := (suffixLen_eq_of_same_receiver hb₂ hb₀ hb₄ h24 h04 hx24 hx04).trans hsx04
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₂ hb₄ h24) hx24
    rw [← N.routeLength_eq hb₂ hb₄ h24, hL24, hsx24] at hsum; linarith
  have hx23 : x ∈ (N.route hb₂ hb₃ h23).vertices := by
    refine (N.le_pcdSource_iff_mem_route hb₂ hb₄ hb₃ h24 h23 hx24).1 ?_
    have hpcd : N.pcdSource (eB g₂).1 (eB g₄).1 (eB g₃).1 = 1 := by
      rw [← hsrc g₂ g₄ g₃, g5_pcdSource_eq (by decide) (by decide)]
      exact_mod_cast (by decide :
        (pathArcs (commonPrefix (g5Route 2 4) (g5Route 2 3))).length = 1)
    linarith
  have hpx23 : prefixLen N.weight (N.route hb₂ hb₃ h23).vertices x = 1 :=
    (prefixLen_eq_of_same_source hb₂ hb₃ hb₄ h23 h24 hx23 hx24).trans hpx24
  set y := N.receiverJunction hb₀ hb₄ hb₁ h01 h41
  have hy01 : y ∈ (N.route hb₀ hb₁ h01).vertices :=
    N.receiverJunction_mem_left hb₀ hb₄ hb₁ h01 h41
  have hy41 : y ∈ (N.route hb₄ hb₁ h41).vertices :=
    N.receiverJunction_mem_right hb₀ hb₄ hb₁ h01 h41
  have hsy01 : suffixLen N.weight (N.route hb₀ hb₁ h01).vertices y = 1 := by
    rw [N.suffixLen_receiverJunction_eq_pcdReceiver hb₀ hb₄ hb₁ h01 h41, ← hrcv g₀ g₄ g₁,
      g5_pcdReceiver_eq (by decide) (by decide)]
    exact_mod_cast (by decide :
      (pathArcs (commonSuffix (g5Route 0 1) (g5Route 4 1))).length = 1)
  have hpy01 : prefixLen N.weight (N.route hb₀ hb₁ h01).vertices y = 3 := by
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₀ hb₁ h01) hy01
    rw [← N.routeLength_eq hb₀ hb₁ h01, hL01, hsy01] at hsum; linarith
  have hpy41 : prefixLen N.weight (N.route hb₄ hb₁ h41).vertices y = 1 := by
    have hsy41 := (suffixLen_eq_of_same_receiver hb₄ hb₀ hb₁ h41 h01 hy41 hy01).trans hsy01
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₄ hb₁ h41) hy41
    rw [← N.routeLength_eq hb₄ hb₁ h41, hL41, hsy41] at hsum; linarith
  have hy43 : y ∈ (N.route hb₄ hb₃ h43).vertices := by
    refine (N.le_pcdSource_iff_mem_route hb₄ hb₁ hb₃ h41 h43 hy41).1 ?_
    have hpcd : N.pcdSource (eB g₄).1 (eB g₁).1 (eB g₃).1 = 1 := by
      rw [← hsrc g₄ g₁ g₃, g5_pcdSource_eq (by decide) (by decide)]
      exact_mod_cast (by decide :
        (pathArcs (commonPrefix (g5Route 4 1) (g5Route 4 3))).length = 1)
    linarith
  have hsy43 : suffixLen N.weight (N.route hb₄ hb₃ h43).vertices y = 1 := by
    have hpy43 := (prefixLen_eq_of_same_source hb₄ hb₃ hb₁ h43 h41 hy43 hy41).trans hpy41
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₄ hb₃ h43) hy43
    rw [← N.routeLength_eq hb₄ hb₃ h43, hL43, hpy43] at hsum; linarith
  have hy23 : y ∈ (N.route hb₂ hb₃ h23).vertices := by
    refine (N.le_pcdReceiver_iff_mem_route hb₄ hb₂ hb₃ h43 h23 hy43).1 ?_
    have hpcd : N.pcdReceiver (eB g₄).1 (eB g₂).1 (eB g₃).1 = 1 := by
      rw [← hrcv g₄ g₂ g₃, g5_pcdReceiver_eq (by decide) (by decide)]
      exact_mod_cast (by decide :
        (pathArcs (commonSuffix (g5Route 4 3) (g5Route 2 3))).length = 1)
    linarith
  have hpy23 : prefixLen N.weight (N.route hb₂ hb₃ h23).vertices y = 2 := by
    have hsy23 := (suffixLen_eq_of_same_receiver hb₂ hb₄ hb₃ h23 h43 hy23 hy43).trans hsy43
    have hsum := prefixLen_add_suffixLen N.weight (N.route_vertices_nodup hb₂ hb₃ h23) hy23
    rw [← N.routeLength_eq hb₂ hb₃ h23, hL23, hsy23] at hsum; linarith
  have hw01 := (adj_and_weight_of_isolated_segment hc hb₀ hb₁ h01 hx01 hy01 (by linarith)
    (fun w hw hw1 h0w ↦ by
      obtain ⟨g, hg⟩ := eB.surjective ⟨w, hw⟩
      have hgw : (eB g).1 = w := congrArg Subtype.val hg
      have hg1 : g.1 ≠ 1 := fun he ↦ hw1 (hgw ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      have h0g : (0 : Fin 8) ≠ g.1 :=
        fun he ↦ h0w (hgw ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      rw [← hgw, ← hsrc g₀ g₁ g, g5_pcdSource_eq (by decide) h0g, hpx01]
      exact_mod_cast (by decide : ∀ b : Fin 8, b ∈ g5Boundary → b ≠ 1 → (0 : Fin 8) ≠ b →
        (pathArcs (commonPrefix (g5Route 0 1) (g5Route 0 b))).length ≤ 1) g.1 g.2 hg1 h0g)
    (fun u' hu' hu'0 hu'1 ↦ by
      obtain ⟨g, hg⟩ := eB.surjective ⟨u', hu'⟩
      have hgu : (eB g).1 = u' := congrArg Subtype.val hg
      have hg0 : g.1 ≠ 0 := fun he ↦ hu'0 (hgu ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      have hg1 : g.1 ≠ 1 := fun he ↦ hu'1 (hgu ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      have hle : N.pcdReceiver (eB g₀).1 (eB g).1 (eB g₁).1 ≤ 1 := by
        rw [← hrcv g₀ g g₁, g5_pcdReceiver_eq (by decide) hg1]
        exact_mod_cast (by decide : ∀ b : Fin 8, b ∈ g5Boundary → b ≠ 0 → b ≠ 1 →
          (pathArcs (commonSuffix (g5Route 0 1) (g5Route b 1))).length ≤ 1) g.1 g.2 hg0 hg1
      rw [← hgu]; linarith)).2
  have hw23 := (adj_and_weight_of_isolated_segment hc hb₂ hb₃ h23 hx23 hy23 (by linarith)
    (fun w hw hw3 h2w ↦ by
      obtain ⟨g, hg⟩ := eB.surjective ⟨w, hw⟩
      have hgw : (eB g).1 = w := congrArg Subtype.val hg
      have hg3 : g.1 ≠ 3 := fun he ↦ hw3 (hgw ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      have h2g : (2 : Fin 8) ≠ g.1 :=
        fun he ↦ h2w (hgw ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      rw [← hgw, ← hsrc g₂ g₃ g, g5_pcdSource_eq (by decide) h2g, hpx23]
      exact_mod_cast (by decide : ∀ b : Fin 8, b ∈ g5Boundary → b ≠ 3 → (2 : Fin 8) ≠ b →
        (pathArcs (commonPrefix (g5Route 2 3) (g5Route 2 b))).length ≤ 1) g.1 g.2 hg3 h2g)
    (fun u' hu' hu'2 hu'3 ↦ by
      obtain ⟨g, hg⟩ := eB.surjective ⟨u', hu'⟩
      have hgu : (eB g).1 = u' := congrArg Subtype.val hg
      have hg2 : g.1 ≠ 2 := fun he ↦ hu'2 (hgu ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      have hg3 : g.1 ≠ 3 := fun he ↦ hu'3 (hgu ▸ congrArg (fun t ↦ (eB t).1) (Subtype.ext he))
      have hle : N.pcdReceiver (eB g₂).1 (eB g).1 (eB g₃).1 ≤ 1 := by
        rw [← hrcv g₂ g g₃, g5_pcdReceiver_eq (by decide) hg3]
        exact_mod_cast (by decide : ∀ b : Fin 8, b ∈ g5Boundary → b ≠ 2 → b ≠ 3 →
          (pathArcs (commonSuffix (g5Route 2 3) (g5Route b 3))).length ≤ 1) g.1 g.2 hg2 hg3
      rw [← hgu]; linarith)).2
  linarith

end G5SharedEndpointCounterexample

end Papers.arxiv_1804_04574
