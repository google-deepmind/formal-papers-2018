module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.Symmetric
public import Papers.arxiv_1804_04574.Examples
import Mathlib.Tactic.NormNum

/-!
# Section 5 Minimality Counterexamples (Link Count and Average Degree)

This module formalizes finite counterexamples refuting the Section 5 (`section5.tex`) claims that
the reconstructed (compliant) graph with the same Path Correlation Data (PCD) always minimizes the
number of links, has no vertices of degree `2`, and minimizes the average degree among vertices of
degree `3` or more:

1. **Link-count minimality refuted** (`n8Network`, `n8Network_no_symmCompliant_le_arcCount`,
   `n8Network_no_compliant_le_arcCount`): the `8`-vertex unit-weight all-pairs tree-consistent
   symmetric-routing network `n8Network` (`V^B = {0..5}`, `V^I = {6, 7}`) satisfies
   `NoUnusedEdges`, `HasNoIsolatedInternal`, and has no symmetric-trivial internal vertices, yet has
   `34` directed arcs (`17` undirected edges), whereas its unique symmetric-compliant representative
   `n8SymmCompliant` (`9` vertices) and unique general compliant representative `n8Compliant`
   (`12` vertices) both have `36` directed arcs.
2. **Degree-2 exclusion applies only to internal vertices** (`trivialVertexNetworkB_degree_two`,
   `k3BoundaryNetwork`, `k3BoundaryNetwork_isSymmCompliant`, `k3BoundaryNetwork_outDegree_two`):
   boundary vertices in compliant and symmetric-compliant networks can have total directed degree
   `2` (`inDegree = 1, outDegree = 1` in `trivialVertexNetworkB`) or undirected degree `2`
   (`outDegree = 2, inDegree = 2` in `k3BoundaryNetwork`).
3. **Average-degree minimality among degree-`≥ 3` vertices refuted** (`n7Network`,
   `n7Network_strictly_smaller_avgOutDeg_ge_three`,
   `n7Network_strictly_smaller_avgTotalDeg_ge_three`,
   `n7Network_strictly_smaller_internal_avgOutDeg`,
   `n7Network_strictly_smaller_internal_avgTotalDeg`): the `7`-vertex unit-weight all-pairs
   tree-consistent symmetric-routing network `n7Network` (`V^B = {0..4}`, `V^I = {5, 6}`) has no
   symmetric-trivial internal vertices, yet every compliant or symmetric-compliant representative
   sharing its PCD is isomorphic to `n7Compliant` (`6` vertices), which has strictly larger
   average degree under all four interpretations (out-degree `≥ 3`: `18/5 < 16/4`; total directed
   degree `≥ 3`: `44/7 < 40/6`; internal out-degree: `7/2 < 5/1`; internal total degree:
   `14/2 < 10/1`).

## Main declarations

- **Link-count counterexample (`n8Network`)**:
  `n8Network`, `n8Network_isAllPairsTreeConsistent`, `n8Network_hasSymmetricRouting`,
  `n8Network_hasSymmetricWeights`, `n8Network_noUnusedEdges`,
  `n8Network_not_isSymmTrivialInternal`, `n8Network_arcCount`, `n8SymmCompliant`,
  `n8SymmCompliant_isSymmCompliant`, `n8SymmCompliant_samePCD`, `n8SymmCompliant_arcCount`,
  `n8Compliant`, `n8Compliant_isCompliant`, `n8Compliant_samePCD`, `n8Compliant_arcCount`,
  `n8Network_no_symmCompliant_le_arcCount`, `n8Network_no_compliant_le_arcCount`.
- **Boundary degree-2 examples**:
  `trivialVertexNetworkB_degree_two`, `k3BoundaryNetwork`, `k3BoundaryNetwork_isCompliant`,
  `k3BoundaryNetwork_isSymmCompliant`, `k3BoundaryNetwork_outDegree_two`.
- **Average-degree counterexample (`n7Network`)**:
  `n7Network`, `n7Network_isAllPairsTreeConsistent`, `n7Network_hasSymmetricRouting`,
  `n7Network_hasSymmetricWeights`, `n7Network_noUnusedEdges`,
  `n7Network_not_isSymmTrivialInternal`, `n7Compliant`, `n7Compliant_isCompliant`,
  `n7Compliant_isSymmCompliant`, `n7Compliant_samePCD`,
  `n7Network_strictly_smaller_avgOutDeg_ge_three`,
  `n7Network_strictly_smaller_avgTotalDeg_ge_three`,
  `n7Network_strictly_smaller_internal_avgOutDeg`,
  `n7Network_strictly_smaller_internal_avgTotalDeg`.

## Source correspondence

- `section5.tex` (`arXiv:1804.04574v2`, Section 5):
  - Minimality assertions ("minimal number of links, no vertices of degree 2 and the minimal
    average degree among vertices of degree 3 or more"):
    `n8Network_no_symmCompliant_le_arcCount`, `n8Network_no_compliant_le_arcCount`,
    `trivialVertexNetworkB_degree_two`, `k3BoundaryNetwork_outDegree_two`,
    `n7Network_strictly_smaller_avgOutDeg_ge_three`,
    `n7Network_strictly_smaller_avgTotalDeg_ge_three`,
    `n7Network_strictly_smaller_internal_avgOutDeg`,
    `n7Network_strictly_smaller_internal_avgTotalDeg`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on these Section 5 notes.
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section MinimalityHelpers

private lemma iso_outDegree_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) (x : V₁) :
    N₂.graph.outDegree (φ.toEquiv x) = N₁.graph.outDegree x :=
  φ.toDigraphIso.outDegree_eq x

private lemma iso_inDegree_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) (x : V₁) :
    N₂.graph.inDegree (φ.toEquiv x) = N₁.graph.inDegree x :=
  φ.toDigraphIso.inDegree_eq x

private theorem sum_outDegree_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) {p₁ : V₁ → Prop} {p₂ : V₂ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hp : ∀ x : V₁, p₁ x ↔ p₂ (φ.toEquiv x)) :
    (∑ x ∈ Finset.univ.filter p₁, N₁.graph.outDegree x) =
      ∑ y ∈ Finset.univ.filter p₂, N₂.graph.outDegree y := by
  refine Finset.sum_bij (fun x _ ↦ φ.toEquiv x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ φ.toEquiv.injective h)
    (fun y hy ↦ ⟨φ.toEquiv.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hp _).2 (by simpa using (Finset.mem_filter.1 hy).2)⟩, φ.toEquiv.apply_symm_apply y⟩)
    (fun x _ ↦ ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp x).1 (Finset.mem_filter.1 hx).2⟩
  · exact (iso_outDegree_eq φ x).symm

private theorem sum_totalDegree_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) {p₁ : V₁ → Prop} {p₂ : V₂ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hp : ∀ x : V₁, p₁ x ↔ p₂ (φ.toEquiv x)) :
    (∑ x ∈ Finset.univ.filter p₁, (N₁.graph.inDegree x + N₁.graph.outDegree x)) =
      ∑ y ∈ Finset.univ.filter p₂, (N₂.graph.inDegree y + N₂.graph.outDegree y) := by
  refine Finset.sum_bij (fun x _ ↦ φ.toEquiv x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ φ.toEquiv.injective h)
    (fun y hy ↦ ⟨φ.toEquiv.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hp _).2 (by simpa using (Finset.mem_filter.1 hy).2)⟩, φ.toEquiv.apply_symm_apply y⟩)
    (fun x _ ↦ ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp x).1 (Finset.mem_filter.1 hx).2⟩
  · rw [iso_inDegree_eq φ x, iso_outDegree_eq φ x]

private theorem card_filter_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) {p₁ : V₁ → Prop} {p₂ : V₂ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hp : ∀ x : V₁, p₁ x ↔ p₂ (φ.toEquiv x)) :
    (Finset.univ.filter p₁).card = (Finset.univ.filter p₂).card := by
  refine Finset.card_bij (fun x _ ↦ φ.toEquiv x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ φ.toEquiv.injective h)
    (fun y hy ↦ ⟨φ.toEquiv.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hp _).2 (by simpa using (Finset.mem_filter.1 hy).2)⟩, φ.toEquiv.apply_symm_apply y⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp x).1 (Finset.mem_filter.1 hx).2⟩

end MinimalityHelpers

/-! ### Link-Count Minimality Counterexample (`N8`) -/

section N8LinkCountCounterexample

/-- Boundary `{0, 1, 2, 3, 4, 5}` in `Fin 8` for `n8Network`. -/
def n8Boundary : Finset (Fin 8) := {0, 1, 2, 3, 4, 5}

/-- Route table of `n8Network` on `Fin 8`:
`0↔1 = [0, 6, 1]`, `0↔2 = [0, 6, 7, 2]`, `0↔4 = [0, 6, 7, 4]`,
`1↔3 = [1, 6, 7, 3]`, `1↔5 = [1, 6, 7, 5]`, and direct `[b₁, b₂]` otherwise. -/
def n8Route (b₁ b₂ : Fin 8) : List (Fin 8) :=
  match b₁.1, b₂.1 with
  | 0, 1 => [0, 6, 1] | 1, 0 => [1, 6, 0]
  | 0, 2 => [0, 6, 7, 2] | 2, 0 => [2, 7, 6, 0]
  | 0, 4 => [0, 6, 7, 4] | 4, 0 => [4, 7, 6, 0]
  | 1, 3 => [1, 6, 7, 3] | 3, 1 => [3, 7, 6, 1]
  | 1, 5 => [1, 6, 7, 5] | 5, 1 => [5, 7, 6, 1]
  | _, _ => [b₁, b₂]

/-- Directed adjacency of `n8Network` on `Fin 8` (exactly the arcs traversed by `n8Route`). -/
def n8Adj (u v : Fin 8) : Prop :=
  ∃ b₁ ∈ n8Boundary, ∃ b₂ ∈ n8Boundary, b₁ ≠ b₂ ∧ (u, v) ∈ pathArcs (n8Route b₁ b₂)

/-- Decidability of `n8Adj`. -/
instance instDecidableRelN8Adj : DecidableRel n8Adj := fun u v ↦ by unfold n8Adj; infer_instance

private def n8Par (v : Fin 8) : Option (Fin 8) :=
  match v.1 with
  | 6 => none
  | 0 => some 6
  | 1 => some 6
  | 7 => some 6
  | _ => some 7

private def n8Rank (v : Fin 8) : ℕ :=
  match v.1 with
  | 6 => 0
  | 7 => 1
  | _ => 2

private theorem n8_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 8},
    b₁ ∈ n8Boundary → b₁' ∈ n8Boundary → b₁ ≠ b₁' →
    b₂ ∈ n8Boundary → b₂' ∈ n8Boundary → b₂ ≠ b₂' →
    PathsIntersectConnected (n8Route b₁ b₁') (n8Route b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct n8Par n8Rank
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unit-weight `8`-vertex symmetric-routing all-pairs tree-consistent network graph (`34` directed
arcs) with no unused edges and no symmetric-trivial internal vertices, whose unique symmetric-
compliant and general-compliant PCD representatives both require `36` directed arcs. -/
def n8Network : NetworkGraph (Fin 8) :=
  mkFiniteNetwork ⟨n8Adj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) n8Boundary n8Route
    (fun {b₁ b₂} hb₁ hb₂ hne ↦ by
      rw [isChain_iff_forall_mem_pathArcs]
      intro ⟨u, v⟩ huv
      exact ⟨b₁, hb₁, b₂, hb₂, hne, huv⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n8_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n8_allPairs hb₁ hb h₁ hb₂ hb h₂)

private lemma n8_route {b₁ b₂ : Fin 8} (hb₁ : b₁ ∈ n8Network.boundary)
    (hb₂ : b₂ ∈ n8Network.boundary) (hne : b₁ ≠ b₂) :
    (n8Network.route hb₁ hb₂ hne).vertices = n8Route b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `n8Network` satisfies all-pairs tree consistency. -/
theorem n8Network_isAllPairsTreeConsistent : n8Network.IsAllPairsTreeConsistent :=
  fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
    rw [n8_route, n8_route]; exact n8_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂

/-- `n8Network` has symmetric routing. -/
theorem n8Network_hasSymmetricRouting : n8Network.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide : ∀ ⦃u v : Fin 8⦄, n8Adj u v → n8Adj v u),
    fun {b₁ b₂} hb₁ hb₂ hne ↦ by rw [n8_route, n8_route]; revert b₁ b₂ hb₁ hb₂ hne; decide⟩

/-- `n8Network` has symmetric edge weights. -/
theorem n8Network_hasSymmetricWeights : n8Network.HasSymmetricWeights := fun _ _ _ ↦ rfl

/-- `n8Network` has no unused edges. -/
theorem n8Network_noUnusedEdges : n8Network.NoUnusedEdges :=
  noUnusedEdges_of_routes n8_route (fun _ _ huv ↦ huv)

/-- `n8Network` has no symmetric-trivial internal vertices (`outDegree 6 = 3`,
`outDegree 7 = 5`). -/
theorem n8Network_not_isSymmTrivialInternal :
    ∀ x ∈ n8Network.internalVertices, ¬ n8Network.IsSymmTrivialInternal x := by
  intro x hx
  rw [n8Network_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
  rw [NetworkGraph.mem_internalVertices_iff] at hx
  have hge : 3 ≤ n8Network.graph.outDegree x := by
    change 3 ≤ (⟨n8Adj⟩ : Digraph (Fin 8)).outDegree x
    rw [Digraph.outDegree_eq_card_filter]
    exact (by decide : ∀ y : Fin 8, y ∉ n8Boundary →
      3 ≤ (Finset.univ.filter fun w : Fin 8 ↦ n8Adj y w).card) x hx
  omega

/-- `n8Network` has `34` directed arcs (`17` undirected edges). -/
theorem n8Network_arcCount : n8Network.graph.arcCount = 34 := by
  change (⟨n8Adj⟩ : Digraph (Fin 8)).arcCount = 34
  rw [Digraph.arcCount_eq_card_filter]; decide

/-- Boundary `{0..5}` in `Fin 9` for `n8SymmCompliant`. -/
def n8SymmBoundary : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}

/-- Route table of `n8SymmCompliant` on `Fin 9`: splitting vertex `7` of `n8Network` into `7` (for
`{0, 2, 4}`) and `8` (for `{1, 3, 5}`). -/
def n8SymmRoute (b₁ b₂ : Fin 9) : List (Fin 9) :=
  match b₁.1, b₂.1 with
  | 0, 1 => [0, 6, 1] | 1, 0 => [1, 6, 0]
  | 0, 2 => [0, 6, 7, 2] | 2, 0 => [2, 7, 6, 0]
  | 0, 4 => [0, 6, 7, 4] | 4, 0 => [4, 7, 6, 0]
  | 1, 3 => [1, 6, 8, 3] | 3, 1 => [3, 8, 6, 1]
  | 1, 5 => [1, 6, 8, 5] | 5, 1 => [5, 8, 6, 1]
  | _, _ => [b₁, b₂]

/-- Directed adjacency of `n8SymmCompliant` on `Fin 9`. -/
def n8SymmAdj (u v : Fin 9) : Prop :=
  ∃ b₁ ∈ n8SymmBoundary, ∃ b₂ ∈ n8SymmBoundary, b₁ ≠ b₂ ∧ (u, v) ∈ pathArcs (n8SymmRoute b₁ b₂)

/-- Decidability of `n8SymmAdj`. -/
instance instDecidableRelN8SymmAdj : DecidableRel n8SymmAdj :=
  fun u v ↦ by unfold n8SymmAdj; infer_instance

private def n8SymmPar (v : Fin 9) : Option (Fin 9) :=
  match v.1 with
  | 6 => none
  | 0 => some 6
  | 1 => some 6
  | 7 => some 6
  | 8 => some 6
  | 2 => some 7
  | 4 => some 7
  | _ => some 8

private def n8SymmRank (v : Fin 9) : ℕ :=
  match v.1 with
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | _ => 2

private theorem n8Symm_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 9},
    b₁ ∈ n8SymmBoundary → b₁' ∈ n8SymmBoundary → b₁ ≠ b₁' →
    b₂ ∈ n8SymmBoundary → b₂' ∈ n8SymmBoundary → b₂ ≠ b₂' →
    PathsIntersectConnected (n8SymmRoute b₁ b₁') (n8SymmRoute b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct n8SymmPar n8SymmRank
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unique symmetric-compliant network graph (`9` vertices, `36` directed arcs) sharing the same PCD
as `n8Network`. -/
def n8SymmCompliant : NetworkGraph (Fin 9) :=
  mkFiniteNetwork ⟨n8SymmAdj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) n8SymmBoundary n8SymmRoute
    (fun {b₁ b₂} hb₁ hb₂ hne ↦ by
      rw [isChain_iff_forall_mem_pathArcs]; intro ⟨u, v⟩ huv; exact ⟨b₁, hb₁, b₂, hb₂, hne, huv⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n8Symm_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n8Symm_allPairs hb₁ hb h₁ hb₂ hb h₂)

private lemma n8Symm_route {b₁ b₂ : Fin 9} (hb₁ : b₁ ∈ n8SymmCompliant.boundary)
    (hb₂ : b₂ ∈ n8SymmCompliant.boundary) (hne : b₁ ≠ b₂) :
    (n8SymmCompliant.route hb₁ hb₂ hne).vertices = n8SymmRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `n8SymmCompliant` has symmetric routing. -/
theorem n8SymmCompliant_hasSymmetricRouting : n8SymmCompliant.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]
      exact (by decide : ∀ ⦃u v : Fin 9⦄, n8SymmAdj u v → n8SymmAdj v u),
    fun {b₁ b₂} hb₁ hb₂ hne ↦ by rw [n8Symm_route, n8Symm_route]; revert b₁ b₂ hb₁ hb₂ hne; decide⟩

/-- `n8SymmCompliant` is symmetric-compliant (`36` arcs). -/
theorem n8SymmCompliant_isSymmCompliant : n8SymmCompliant.IsSymmCompliant := by
  have hno : n8SymmCompliant.NoUnusedEdges := noUnusedEdges_of_routes n8Symm_route (fun _ _ h ↦ h)
  have hnt : ∀ x ∈ n8SymmCompliant.internalVertices, ¬ n8SymmCompliant.IsSymmTrivialInternal x := by
    intro x hx
    rw [n8SymmCompliant_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hge : 3 ≤ n8SymmCompliant.graph.outDegree x := by
      change 3 ≤ (⟨n8SymmAdj⟩ : Digraph (Fin 9)).outDegree x
      rw [Digraph.outDegree_eq_card_filter]
      exact (by decide : ∀ y : Fin 9, y ∉ n8SymmBoundary →
        3 ≤ (Finset.univ.filter fun w : Fin 9 ↦ n8SymmAdj y w).card) x hx
    omega
  have hns : ∀ x ∈ n8SymmCompliant.internalVertices, ¬ n8SymmCompliant.IsSymmSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx678 : x = 6 ∨ x = 7 ∨ x = 8 :=
      (by decide : ∀ y : Fin 9, y ∉ n8SymmBoundary → y = 6 ∨ y = 7 ∨ y = 8) x hx
    have hreach_base : ∀ b₀ ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)),
        (∀ S₁ S₂ : Finset (Fin 9), Disjoint S₁ S₂ → S₁ ∪ S₂ = n8SymmCompliant.sourcesOf x →
          (∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂, ∀ (hb₁ : b₁ ∈ n8SymmCompliant.boundary)
            (hb₂ : b₂ ∈ n8SymmCompliant.boundary) (hne : b₁ ≠ b₂),
            x ∉ (n8SymmCompliant.route hb₁ hb₂ hne).vertices) →
          ∀ b ∈ n8SymmCompliant.sourcesOf x, b ∈ S₁ ↔ b₀ ∈ S₁) →
        ¬ n8SymmCompliant.IsSymmSeparable x :=
      fun _ _ h ↦ not_isSymmSeparable_of_base h
    rcases hx678 with rfl | rfl | rfl
    · refine hreach_base 0 (by decide) fun S₁ _ _ hu hc b hb ↦ ?_
      have s01 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 0) (b₂ := 1) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      have s02 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 0) (b₂ := 2) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      have s04 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 0) (b₂ := 4) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      have s13 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 1) (b₂ := 3) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      have s15 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 1) (b₂ := 5) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      have hb6 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 :=
        (by decide : ∀ y : Fin 9, y ∈ n8SymmBoundary →
          y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) b hbB
      rcases hb6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact s01.symm
      · exact s02.symm
      · exact s13.symm.trans s01.symm
      · exact s04.symm
      · exact s15.symm.trans s01.symm
    · refine hreach_base 0 (by decide) fun S₁ _ _ hu hc b hb ↦ ?_
      have s02 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 0) (b₂ := 2) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      have s04 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 0) (b₂ := 4) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Symm_route] at hm
      have hb024 : b = 0 ∨ b = 2 ∨ b = 4 :=
        (by decide : ∀ u v : Fin 9, u ∈ n8SymmBoundary → v ∈ n8SymmBoundary → u ≠ v →
          7 ∈ n8SymmRoute u v → u = 0 ∨ u = 2 ∨ u = 4) b b' hbB hb'B hbb' hm
      rcases hb024 with rfl | rfl | rfl
      · rfl
      · exact s02.symm
      · exact s04.symm
    · refine hreach_base 1 (by decide) fun S₁ _ _ hu hc b hb ↦ ?_
      have s13 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 1) (b₂ := 3) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      have s15 := symm_same_side n8SymmCompliant_hasSymmetricRouting hu hc
        (b₁ := 1) (b₂ := 5) (by decide) (by decide) (by decide) (by rw [n8Symm_route]; decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Symm_route] at hm
      have hb135 : b = 1 ∨ b = 3 ∨ b = 5 :=
        (by decide : ∀ u v : Fin 9, u ∈ n8SymmBoundary → v ∈ n8SymmBoundary → u ≠ v →
          8 ∈ n8SymmRoute u v → u = 1 ∨ u = 3 ∨ u = 5) b b' hbB hb'B hbb' hm
      rcases hb135 with rfl | rfl | rfl
      · rfl
      · exact s13.symm
      · exact s15.symm
  exact ⟨n8SymmCompliant_hasSymmetricRouting, hno, hnt, hns⟩

/-- Canonical boundary bijection between `n8Network` (`Fin 8`) and `n8SymmCompliant` (`Fin 9`). -/
def n8SymmBoundaryEquiv :
    {b // b ∈ n8Network.boundary} ≃ {b // b ∈ n8SymmCompliant.boundary} :=
  finPrefixEquiv (k := 6) (by decide) (by decide)
    (by intro x; change x ∈ n8Boundary ↔ x.1 < 6; revert x; decide)
    (by intro x; change x ∈ n8SymmBoundary ↔ x.1 < 6; revert x; decide)

/-- `n8Network` and `n8SymmCompliant` have identical Path Correlation Data. -/
theorem n8SymmCompliant_samePCD :
    n8Network.SamePCD n8SymmCompliant n8SymmBoundaryEquiv :=
  samePCD_of_symm_natWeights (fun _ _ ↦ 1) (fun _ _ ↦ 1) n8Route n8SymmRoute
    n8SymmBoundaryEquiv n8Network_hasSymmetricRouting n8Network_hasSymmetricWeights
    n8SymmCompliant_hasSymmetricRouting (fun _ _ _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    n8_route n8Symm_route
    (fun b₁ b₂ hne ↦ by
      have h : ∀ (x y : Fin 8), x ∈ n8Boundary → y ∈ n8Boundary → x ≠ y →
          natPathLength (fun _ _ ↦ 1) (n8Route x y) =
          natPathLength (fun _ _ ↦ 1)
            (n8SymmRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)) := by decide
      exact h b₁.1 b₂.1 b₁.2 b₂.2 hne)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      have h : ∀ (x y z : Fin 8), x ∈ n8Boundary → y ∈ n8Boundary → z ∈ n8Boundary →
          x ≠ y → x ≠ z →
          natPathLength (fun _ _ ↦ 1) (commonPrefix (n8Route x y) (n8Route x z)) =
          natPathLength (fun _ _ ↦ 1) (commonPrefix
            (n8SymmRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) y))
            (n8SymmRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) z))) := by decide
      exact h b.1 b₁.1 b₂.1 b.2 b₁.2 b₂.2 h₁ h₂)

/-- `n8SymmCompliant` has `36` directed arcs (`18` undirected edges). -/
theorem n8SymmCompliant_arcCount : n8SymmCompliant.graph.arcCount = 36 := by
  change (⟨n8SymmAdj⟩ : Digraph (Fin 9)).arcCount = 36
  rw [Digraph.arcCount_eq_card_filter]; decide

/-- Every symmetric-compliant network graph with the same PCD as `n8Network` has `36` directed arcs
(strictly exceeding `n8Network.graph.arcCount = 34`). -/
theorem n8Network_no_symmCompliant_le_arcCount {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hc : N'.IsSymmCompliant)
    (eB : {b // b ∈ n8Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n8Network.SamePCD N' eB) :
    N'.graph.arcCount = 36 ∧ n8Network.graph.arcCount < N'.graph.arcCount := by
  have hsame' : n8SymmCompliant.SamePCD N' (n8SymmBoundaryEquiv.symm.trans eB) :=
    n8SymmCompliant_samePCD.symm.trans hsame
  obtain ⟨φ, _⟩ := networkIso_of_samePCD_isSymmCompliant n8SymmCompliant N'
    n8SymmCompliant_isSymmCompliant hc hsame'
  have harc : N'.graph.arcCount = 36 :=
    φ.toDigraphIso.arcCount_eq.trans n8SymmCompliant_arcCount
  exact ⟨harc, by rw [n8Network_arcCount, harc]; omega⟩

/-- Boundary `{0..5}` in `Fin 12` for `n8Compliant`. -/
def n8GenBoundary : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}

/-- Route table of the unique general compliant representative `n8Compliant` on `Fin 12`, splitting
`6` into `{6, 7}` and `7` into `{8, 9, 10, 11}`. -/
def n8GenRoute (b₁ b₂ : Fin 12) : List (Fin 12) :=
  match b₁.1, b₂.1 with
  | 0, 1 => [0, 6, 1]
  | 0, 2 => [0, 6, 8, 2]
  | 0, 4 => [0, 6, 8, 4]
  | 1, 0 => [1, 7, 0]
  | 1, 3 => [1, 7, 10, 3]
  | 1, 5 => [1, 7, 10, 5]
  | 2, 0 => [2, 9, 7, 0]
  | 4, 0 => [4, 9, 7, 0]
  | 3, 1 => [3, 11, 6, 1]
  | 5, 1 => [5, 11, 6, 1]
  | _, _ => [b₁, b₂]

/-- Directed adjacency of `n8Compliant` on `Fin 12`. -/
def n8GenAdj (u v : Fin 12) : Prop :=
  ∃ b₁ ∈ n8GenBoundary, ∃ b₂ ∈ n8GenBoundary, b₁ ≠ b₂ ∧ (u, v) ∈ pathArcs (n8GenRoute b₁ b₂)

/-- Decidability of `n8GenAdj`. -/
instance instDecidableRelN8GenAdj : DecidableRel n8GenAdj :=
  fun u v ↦ by unfold n8GenAdj; infer_instance

private def n8GenSrcPar (b v : Fin 12) : Option (Fin 12) :=
  match b.1, v.1 with
  | 0, 6 => some 0 | 0, 1 => some 6 | 0, 8 => some 6 | 0, 2 => some 8 | 0, 4 => some 8
  | 1, 7 => some 1 | 1, 0 => some 7 | 1, 10 => some 7 | 1, 3 => some 10 | 1, 5 => some 10
  | 2, 9 => some 2 | 2, 7 => some 9 | 2, 0 => some 7
  | 4, 9 => some 4 | 4, 7 => some 9 | 4, 0 => some 7
  | 3, 11 => some 3 | 3, 6 => some 11 | 3, 1 => some 6
  | 5, 11 => some 5 | 5, 6 => some 11 | 5, 1 => some 6
  | _, _ => none

private def n8GenSrcRank (b v : Fin 12) : ℕ :=
  match b.1, v.1 with
  | 0, 6 => 1 | 0, 8 => 2 | 0, 1 => 2 | 0, 2 => 3 | 0, 4 => 3
  | 1, 7 => 1 | 1, 10 => 2 | 1, 0 => 2 | 1, 3 => 3 | 1, 5 => 3
  | 2, 9 => 1 | 2, 7 => 2 | 2, 0 => 3
  | 4, 9 => 1 | 4, 7 => 2 | 4, 0 => 3
  | 3, 11 => 1 | 3, 6 => 2 | 3, 1 => 3
  | 5, 11 => 1 | 5, 6 => 2 | 5, 1 => 3
  | _, _ => 0

private def n8GenRcvPar (b v : Fin 12) : Option (Fin 12) :=
  match b.1, v.1 with
  | 1, 6 => some 1 | 1, 0 => some 6 | 1, 11 => some 6 | 1, 3 => some 11 | 1, 5 => some 11
  | 0, 7 => some 0 | 0, 1 => some 7 | 0, 9 => some 7 | 0, 2 => some 9 | 0, 4 => some 9
  | 2, 8 => some 2 | 2, 6 => some 8 | 2, 0 => some 6
  | 4, 8 => some 4 | 4, 6 => some 8 | 4, 0 => some 6
  | 3, 10 => some 3 | 3, 7 => some 10 | 3, 1 => some 7
  | 5, 10 => some 5 | 5, 7 => some 10 | 5, 1 => some 7
  | _, _ => none

private def n8GenRcvRank (b v : Fin 12) : ℕ :=
  match b.1, v.1 with
  | 1, 6 => 1 | 1, 11 => 2 | 1, 0 => 2 | 1, 3 => 3 | 1, 5 => 3
  | 0, 7 => 1 | 0, 9 => 2 | 0, 1 => 2 | 0, 2 => 3 | 0, 4 => 3
  | 2, 8 => 1 | 2, 6 => 2 | 2, 0 => 3
  | 4, 8 => 1 | 4, 6 => 2 | 4, 0 => 3
  | 3, 10 => 1 | 3, 7 => 2 | 3, 1 => 3
  | 5, 10 => 1 | 5, 7 => 2 | 5, 1 => 3
  | _, _ => 0

private theorem n8Gen_src : ∀ {b b₁ b₂ : Fin 12},
    b ∈ n8GenBoundary → b₁ ∈ n8GenBoundary → b₂ ∈ n8GenBoundary →
    b ≠ b₁ → b ≠ b₂ → PathsIntersectConnected (n8GenRoute b b₁) (n8GenRoute b b₂) :=
  shared_source_of_local_tree n8GenSrcPar n8GenSrcRank
    (fun b {u v} huv ↦ by fin_cases b <;> revert u v huv <;> decide)
    (by decide) (by decide) (by decide)

private theorem n8Gen_rcv : ∀ {b b₁ b₂ : Fin 12},
    b ∈ n8GenBoundary → b₁ ∈ n8GenBoundary → b₂ ∈ n8GenBoundary →
    b₁ ≠ b → b₂ ≠ b → PathsIntersectConnected (n8GenRoute b₁ b) (n8GenRoute b₂ b) := by
  intro b b₁ b₂ hb hb₁ hb₂ h₁ h₂
  have hpic := shared_source_of_local_tree (boundary := n8GenBoundary)
    (routeList := fun x y ↦ (n8GenRoute y x).reverse) n8GenRcvPar n8GenRcvRank
    (fun c {u v} huv ↦ by fin_cases c <;> revert u v huv <;> decide)
    (by decide) (by decide) (by decide) hb hb₁ hb₂ h₁.symm h₂.symm
  simpa using hpic.reverse_left.reverse_right

/-- Unique general compliant network graph (`12` vertices, `36` directed arcs) sharing the same PCD
as `n8Network`. -/
def n8Compliant : NetworkGraph (Fin 12) :=
  mkFiniteNetwork ⟨n8GenAdj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) n8GenBoundary n8GenRoute
    (fun {b₁ b₂} hb₁ hb₂ hne ↦ by
      rw [isChain_iff_forall_mem_pathArcs]; intro ⟨u, v⟩ huv; exact ⟨b₁, hb₁, b₂, hb₂, hne, huv⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n8Gen_src hb hb₁ hb₂ h₁ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n8Gen_rcv hb hb₁ hb₂ h₁ h₂)

private lemma n8Gen_route {b₁ b₂ : Fin 12} (hb₁ : b₁ ∈ n8Compliant.boundary)
    (hb₂ : b₂ ∈ n8Compliant.boundary) (hne : b₁ ≠ b₂) :
    (n8Compliant.route hb₁ hb₂ hne).vertices = n8GenRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `n8Compliant` is compliant in the general (non-symmetric) sense (`36` arcs). -/
theorem n8Compliant_isCompliant : n8Compliant.IsCompliant := by
  have hno : n8Compliant.NoUnusedEdges := noUnusedEdges_of_routes n8Gen_route (fun _ _ h ↦ h)
  have hiso : n8Compliant.HasNoIsolatedInternal := fun x hx ↦ by
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    exact (by decide : ∀ y : Fin 12, y ∉ n8GenBoundary →
      (∃ u : Fin 12, n8GenAdj u y) ∨ (∃ w : Fin 12, n8GenAdj y w)) x hx
  have hnt : ∀ x ∈ n8Compliant.internalVertices, ¬ n8Compliant.IsTrivialInternal x := by
    intro x hx ⟨_, hin, hout⟩
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hdeg : n8Compliant.graph.inDegree x = 2 ∨ n8Compliant.graph.outDegree x = 2 := by
      change (⟨n8GenAdj⟩ : Digraph (Fin 12)).inDegree x = 2 ∨
        (⟨n8GenAdj⟩ : Digraph (Fin 12)).outDegree x = 2
      rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      exact (by decide : ∀ y : Fin 12, y ∉ n8GenBoundary →
        (Finset.univ.filter fun u : Fin 12 ↦ n8GenAdj u y).card = 2 ∨
        (Finset.univ.filter fun w : Fin 12 ↦ n8GenAdj y w).card = 2) x hx
    omega
  have hns : ∀ x ∈ n8Compliant.internalVertices, ¬ n8Compliant.IsSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hxlist : x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 :=
      (by decide : ∀ y : Fin 12, y ∉ n8GenBoundary →
        y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11) x hx
    have hbase : ∀ (b₀ : Fin 12) (hreach : ∀ S₁ S₂ R₁ R₂ : Finset (Fin 12),
          Disjoint S₁ S₂ → Disjoint R₁ R₂ →
          S₁ ∪ S₂ = n8Compliant.sourcesOf x → R₁ ∪ R₂ = n8Compliant.receiversOf x →
          (∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ n8Compliant.boundary)
            (hb' : b' ∈ n8Compliant.boundary) (hne : b ≠ b'),
            x ∉ (n8Compliant.route hb hb' hne).vertices) →
          (∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ n8Compliant.boundary)
            (hb' : b' ∈ n8Compliant.boundary) (hne : b ≠ b'),
            x ∉ (n8Compliant.route hb hb' hne).vertices) →
          ∀ b ∈ n8Compliant.sourcesOf x, b ∈ S₁ ↔ b₀ ∈ S₁),
        ¬ n8Compliant.IsSeparable x := fun _ h ↦ not_isSeparable_of_base h
    rcases hxlist with rfl | rfl | rfl | rfl | rfl | rfl
    · refine hbase 0 fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
      have e : ∀ {u v : Fin 12} (hu : u ∈ n8Compliant.boundary) (hv : v ∈ n8Compliant.boundary)
          (huv : u ≠ v), (6 : Fin 12) ∈ n8GenRoute u v → (u ∈ S₁ ↔ v ∈ R₁) := fun hu hv huv hm ↦
        mem_left_iff_of_route_mem huS huR h12 h21 hu hv huv ((n8Gen_route hu hv huv).symm ▸ hm)
      have e01 := e (u := 0) (v := 1) (by decide) (by decide) (by decide) (by decide)
      have e31 := e (u := 3) (v := 1) (by decide) (by decide) (by decide) (by decide)
      have e51 := e (u := 5) (v := 1) (by decide) (by decide) (by decide) (by decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Gen_route] at hm
      have hb035 : b = 0 ∨ b = 3 ∨ b = 5 :=
        (by decide : ∀ u v : Fin 12, u ∈ n8GenBoundary → v ∈ n8GenBoundary → u ≠ v →
          6 ∈ n8GenRoute u v → u = 0 ∨ u = 3 ∨ u = 5) b b' hbB hb'B hbb' hm
      rcases hb035 with rfl | rfl | rfl
      · rfl
      · exact e31.trans e01.symm
      · exact e51.trans e01.symm
    · refine hbase 1 fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
      have e : ∀ {u v : Fin 12} (hu : u ∈ n8Compliant.boundary) (hv : v ∈ n8Compliant.boundary)
          (huv : u ≠ v), (7 : Fin 12) ∈ n8GenRoute u v → (u ∈ S₁ ↔ v ∈ R₁) := fun hu hv huv hm ↦
        mem_left_iff_of_route_mem huS huR h12 h21 hu hv huv ((n8Gen_route hu hv huv).symm ▸ hm)
      have e10 := e (u := 1) (v := 0) (by decide) (by decide) (by decide) (by decide)
      have e20 := e (u := 2) (v := 0) (by decide) (by decide) (by decide) (by decide)
      have e40 := e (u := 4) (v := 0) (by decide) (by decide) (by decide) (by decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Gen_route] at hm
      have hb124 : b = 1 ∨ b = 2 ∨ b = 4 :=
        (by decide : ∀ u v : Fin 12, u ∈ n8GenBoundary → v ∈ n8GenBoundary → u ≠ v →
          7 ∈ n8GenRoute u v → u = 1 ∨ u = 2 ∨ u = 4) b b' hbB hb'B hbb' hm
      rcases hb124 with rfl | rfl | rfl
      · rfl
      · exact e20.trans e10.symm
      · exact e40.trans e10.symm
    · refine hbase 0 fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Gen_route] at hm
      have hb0 : b = 0 :=
        (by decide : ∀ u v : Fin 12, u ∈ n8GenBoundary → v ∈ n8GenBoundary → u ≠ v →
          8 ∈ n8GenRoute u v → u = 0) b b' hbB hb'B hbb' hm
      rw [hb0]
    · refine hbase 2 fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
      have e : ∀ {u v : Fin 12} (hu : u ∈ n8Compliant.boundary) (hv : v ∈ n8Compliant.boundary)
          (huv : u ≠ v), (9 : Fin 12) ∈ n8GenRoute u v → (u ∈ S₁ ↔ v ∈ R₁) := fun hu hv huv hm ↦
        mem_left_iff_of_route_mem huS huR h12 h21 hu hv huv ((n8Gen_route hu hv huv).symm ▸ hm)
      have e20 := e (u := 2) (v := 0) (by decide) (by decide) (by decide) (by decide)
      have e40 := e (u := 4) (v := 0) (by decide) (by decide) (by decide) (by decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Gen_route] at hm
      have hb24 : b = 2 ∨ b = 4 :=
        (by decide : ∀ u v : Fin 12, u ∈ n8GenBoundary → v ∈ n8GenBoundary → u ≠ v →
          9 ∈ n8GenRoute u v → u = 2 ∨ u = 4) b b' hbB hb'B hbb' hm
      rcases hb24 with rfl | rfl
      · rfl
      · exact e40.trans e20.symm
    · refine hbase 1 fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Gen_route] at hm
      have hb1 : b = 1 :=
        (by decide : ∀ u v : Fin 12, u ∈ n8GenBoundary → v ∈ n8GenBoundary → u ≠ v →
          10 ∈ n8GenRoute u v → u = 1) b b' hbB hb'B hbb' hm
      rw [hb1]
    · refine hbase 3 fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
      have e : ∀ {u v : Fin 12} (hu : u ∈ n8Compliant.boundary) (hv : v ∈ n8Compliant.boundary)
          (huv : u ≠ v), (11 : Fin 12) ∈ n8GenRoute u v → (u ∈ S₁ ↔ v ∈ R₁) := fun hu hv huv hm ↦
        mem_left_iff_of_route_mem huS huR h12 h21 hu hv huv ((n8Gen_route hu hv huv).symm ▸ hm)
      have e31 := e (u := 3) (v := 1) (by decide) (by decide) (by decide) (by decide)
      have e51 := e (u := 5) (v := 1) (by decide) (by decide) (by decide) (by decide)
      rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, b', hb'B, hbb', hm⟩ := hb
      rw [n8Gen_route] at hm
      have hb35 : b = 3 ∨ b = 5 :=
        (by decide : ∀ u v : Fin 12, u ∈ n8GenBoundary → v ∈ n8GenBoundary → u ≠ v →
          11 ∈ n8GenRoute u v → u = 3 ∨ u = 5) b b' hbB hb'B hbb' hm
      rcases hb35 with rfl | rfl
      · rfl
      · exact e51.trans e31.symm
  exact ⟨hno, hiso, hnt, hns⟩

/-- Canonical boundary bijection between `n8Network` (`Fin 8`) and `n8Compliant` (`Fin 12`). -/
def n8GenBoundaryEquiv :
    {b // b ∈ n8Network.boundary} ≃ {b // b ∈ n8Compliant.boundary} :=
  finPrefixEquiv (k := 6) (by decide) (by decide)
    (by intro x; change x ∈ n8Boundary ↔ x.1 < 6; revert x; decide)
    (by intro x; change x ∈ n8GenBoundary ↔ x.1 < 6; revert x; decide)

/-- `n8Network` and `n8Compliant` have identical Path Correlation Data. -/
theorem n8Compliant_samePCD : n8Network.SamePCD n8Compliant n8GenBoundaryEquiv :=
  samePCD_of_natWeights (fun _ _ ↦ 1) (fun _ _ ↦ 1) n8Route n8GenRoute n8GenBoundaryEquiv
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp)
    n8_route n8Gen_route
    (fun b₁ b₂ hne ↦ by
      have h : ∀ (x y : Fin 8), x ∈ n8Boundary → y ∈ n8Boundary → x ≠ y →
          natPathLength (fun _ _ ↦ 1) (n8Route x y) =
          natPathLength (fun _ _ ↦ 1)
            (n8GenRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) y)) := by decide
      exact h b₁.1 b₂.1 b₁.2 b₂.2 hne)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      have h : ∀ (x y z : Fin 8), x ∈ n8Boundary → y ∈ n8Boundary → z ∈ n8Boundary →
          x ≠ y → x ≠ z →
          natPathLength (fun _ _ ↦ 1) (commonPrefix (n8Route x y) (n8Route x z)) =
          natPathLength (fun _ _ ↦ 1) (commonPrefix
            (n8GenRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) y))
            (n8GenRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) z))) := by decide
      exact h b.1 b₁.1 b₂.1 b.2 b₁.2 b₂.2 h₁ h₂)
    (fun b₁ b₂ b h₁ h₂ ↦ by
      have h : ∀ (x y z : Fin 8), x ∈ n8Boundary → y ∈ n8Boundary → z ∈ n8Boundary →
          x ≠ z → y ≠ z →
          natPathLength (fun _ _ ↦ 1) (commonSuffix (n8Route x z) (n8Route y z)) =
          natPathLength (fun _ _ ↦ 1) (commonSuffix
            (n8GenRoute (Fin.castLE (by decide) x) (Fin.castLE (by decide) z))
            (n8GenRoute (Fin.castLE (by decide) y) (Fin.castLE (by decide) z))) := by decide
      exact h b₁.1 b₂.1 b.1 b₁.2 b₂.2 b.2 h₁ h₂)

/-- `n8Compliant` has `36` directed arcs (`18` bidirectional edges). -/
theorem n8Compliant_arcCount : n8Compliant.graph.arcCount = 36 := by
  change (⟨n8GenAdj⟩ : Digraph (Fin 12)).arcCount = 36
  rw [Digraph.arcCount_eq_card_filter]; decide

/-- Every general compliant network graph with the same PCD as `n8Network` has `36` directed arcs
(strictly exceeding `n8Network.graph.arcCount = 34`). -/
theorem n8Network_no_compliant_le_arcCount {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hc : N'.IsCompliant)
    (eB : {b // b ∈ n8Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n8Network.SamePCD N' eB) :
    N'.graph.arcCount = 36 ∧ n8Network.graph.arcCount < N'.graph.arcCount := by
  have hsame' : n8Compliant.SamePCD N' (n8GenBoundaryEquiv.symm.trans eB) :=
    n8Compliant_samePCD.symm.trans hsame
  obtain ⟨φ, _⟩ :=
    networkIso_of_samePCD_isCompliant n8Compliant N' n8Compliant_isCompliant hc hsame'
  have harc : N'.graph.arcCount = 36 :=
    φ.toDigraphIso.arcCount_eq.trans n8Compliant_arcCount
  exact ⟨harc, by rw [n8Network_arcCount, harc]; omega⟩

end N8LinkCountCounterexample

/-! ### Degree-2 Boundary Vertices in Compliant Networks -/

section BoundaryDegreeTwoExamples

/-- In the compliant and symmetric-compliant network `trivialVertexNetworkB` (`Fin 2`,
`V^B = {0, 1}`), every vertex is a boundary vertex of total directed degree `2` (`inDegree = 1`,
`outDegree = 1`). -/
theorem trivialVertexNetworkB_degree_two (v : Fin 2) :
    trivialVertexNetworkB.graph.inDegree v = 1 ∧
      trivialVertexNetworkB.graph.outDegree v = 1 ∧
      trivialVertexNetworkB.graph.inDegree v + trivialVertexNetworkB.graph.outDegree v = 2 := by
  have hin : trivialVertexNetworkB.graph.inDegree v = 1 := by
    change (⟨trivialVertexAdjB⟩ : Digraph (Fin 2)).inDegree v = 1
    rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  have hout : trivialVertexNetworkB.graph.outDegree v = 1 := by
    clear hin
    change (⟨trivialVertexAdjB⟩ : Digraph (Fin 2)).outDegree v = 1
    rw [Digraph.outDegree_eq_card_filter]; revert v; decide
  exact ⟨hin, hout, by omega⟩

private theorem k3_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 3},
    b₁ ∈ (Finset.univ : Finset (Fin 3)) → b₁' ∈ (Finset.univ : Finset (Fin 3)) → b₁ ≠ b₁' →
    b₂ ∈ (Finset.univ : Finset (Fin 3)) → b₂' ∈ (Finset.univ : Finset (Fin 3)) → b₂ ≠ b₂' →
    PathsIntersectConnected [b₁, b₁'] [b₂, b₂'] :=
  isAllPairsTreeConsistent_of_tree_or_direct
    (fun _ : Fin 3 ↦ none) (fun _ ↦ 0) (fun h ↦ nomatch h)
    (by decide) (by decide) (by decide) (fun _ _ _ ↦ Or.inl rfl)

/-- Direct complete `K₃` network on `Fin 3` (`V^B = {0, 1, 2}`): compliant and symmetric-compliant,
with every vertex having undirected degree `2` (`outDegree = 2`, `inDegree = 2`). -/
def k3BoundaryNetwork : NetworkGraph (Fin 3) :=
  mkFiniteNetwork ⟨fun u v : Fin 3 ↦ u ≠ v⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) Finset.univ (fun b₁ b₂ ↦ [b₁, b₂])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact k3_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact k3_allPairs hb₁ hb h₁ hb₂ hb h₂)

private lemma k3Boundary_route {b₁ b₂ : Fin 3} (hb₁ : b₁ ∈ k3BoundaryNetwork.boundary)
    (hb₂ : b₂ ∈ k3BoundaryNetwork.boundary) (hne : b₁ ≠ b₂) :
    (k3BoundaryNetwork.route hb₁ hb₂ hne).vertices = [b₁, b₂] :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `k3BoundaryNetwork` has no internal vertices and is compliant. -/
theorem k3BoundaryNetwork_isCompliant : k3BoundaryNetwork.IsCompliant :=
  ⟨noUnusedEdges_of_routes k3Boundary_route
      (fun u v huv ↦ ⟨u, Finset.mem_univ u, v, Finset.mem_univ v, huv, by simp⟩),
    fun x hx ↦ by
      rw [NetworkGraph.mem_internalVertices_iff] at hx; exact (hx (Finset.mem_univ x)).elim,
    fun x hx ↦ by
      rw [NetworkGraph.mem_internalVertices_iff] at hx; exact (hx (Finset.mem_univ x)).elim,
    fun x hx ↦ by
      rw [NetworkGraph.mem_internalVertices_iff] at hx; exact (hx (Finset.mem_univ x)).elim⟩

/-- `k3BoundaryNetwork` has symmetric routing and is symmetric-compliant. -/
theorem k3BoundaryNetwork_isSymmCompliant : k3BoundaryNetwork.IsSymmCompliant :=
  ⟨⟨by rw [Digraph.isSymmetric_iff]; exact fun _ _ huv ↦ huv.symm,
      fun hb₁ hb₂ hne ↦ by rw [k3Boundary_route, k3Boundary_route]; rfl⟩,
    k3BoundaryNetwork_isCompliant.1,
    fun x hx ↦ by
      rw [NetworkGraph.mem_internalVertices_iff] at hx; exact (hx (Finset.mem_univ x)).elim,
    fun x hx ↦ by
      rw [NetworkGraph.mem_internalVertices_iff] at hx; exact (hx (Finset.mem_univ x)).elim⟩

/-- Every vertex of `k3BoundaryNetwork` has undirected degree `2` (`outDegree = 2`,
`inDegree = 2`). -/
theorem k3BoundaryNetwork_outDegree_two (v : Fin 3) :
    k3BoundaryNetwork.graph.outDegree v = 2 ∧ k3BoundaryNetwork.graph.inDegree v = 2 := by
  have hout : k3BoundaryNetwork.graph.outDegree v = 2 := by
    change (⟨fun a b : Fin 3 ↦ a ≠ b⟩ : Digraph (Fin 3)).outDegree v = 2
    rw [Digraph.outDegree_eq_card_filter]; revert v; decide
  have hin : k3BoundaryNetwork.graph.inDegree v = 2 := by
    clear hout
    change (⟨fun a b : Fin 3 ↦ a ≠ b⟩ : Digraph (Fin 3)).inDegree v = 2
    rw [Digraph.inDegree_eq_card_filter]; revert v; decide
  exact ⟨hout, hin⟩

end BoundaryDegreeTwoExamples

/-! ### Average-Degree Minimality Counterexample (`N7`) -/

section N7AverageDegreeCounterexample

/-- Boundary `{0, 1, 2, 3, 4}` in `Fin 7` for `n7Network`. -/
def n7Boundary : Finset (Fin 7) := {0, 1, 2, 3, 4}

/-- Route table of `n7Network` on `Fin 7`:
`0↔1 = [0, 5, 1]`, `0↔4 = [0, 5, 4]`, `1↔4 = [1, 5, 4]`,
`0↔2 = [0, 5, 6, 2]`, `1↔3 = [1, 5, 6, 3]`, and direct `[b₁, b₂]` otherwise. -/
def n7Route (b₁ b₂ : Fin 7) : List (Fin 7) :=
  match b₁.1, b₂.1 with
  | 0, 1 => [0, 5, 1] | 1, 0 => [1, 5, 0]
  | 0, 4 => [0, 5, 4] | 4, 0 => [4, 5, 0]
  | 1, 4 => [1, 5, 4] | 4, 1 => [4, 5, 1]
  | 0, 2 => [0, 5, 6, 2] | 2, 0 => [2, 6, 5, 0]
  | 1, 3 => [1, 5, 6, 3] | 3, 1 => [3, 6, 5, 1]
  | _, _ => [b₁, b₂]

/-- Directed adjacency of `n7Network` on `Fin 7`. -/
def n7Adj (u v : Fin 7) : Prop :=
  ∃ b₁ ∈ n7Boundary, ∃ b₂ ∈ n7Boundary, b₁ ≠ b₂ ∧ (u, v) ∈ pathArcs (n7Route b₁ b₂)

/-- Decidability of `n7Adj`. -/
instance instDecidableRelN7Adj : DecidableRel n7Adj := fun u v ↦ by unfold n7Adj; infer_instance

private def n7Par (v : Fin 7) : Option (Fin 7) :=
  match v.1 with
  | 5 => none
  | 0 => some 5
  | 1 => some 5
  | 4 => some 5
  | 6 => some 5
  | _ => some 6

private def n7Rank (v : Fin 7) : ℕ :=
  match v.1 with
  | 5 => 0
  | 6 => 1
  | _ => 2

private theorem n7_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 7},
    b₁ ∈ n7Boundary → b₁' ∈ n7Boundary → b₁ ≠ b₁' →
    b₂ ∈ n7Boundary → b₂' ∈ n7Boundary → b₂ ≠ b₂' →
    PathsIntersectConnected (n7Route b₁ b₁') (n7Route b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct n7Par n7Rank
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unit-weight `7`-vertex symmetric-routing all-pairs tree-consistent network graph
(`V^B = {0..4}`, `V^I = {5, 6}`) with no unused edges and no symmetric-trivial internal vertices,
whose unique compliant and symmetric-compliant representative `n7Compliant` has strictly higher
average degree among degree-`≥ 3` vertices (and among internal vertices). -/
def n7Network : NetworkGraph (Fin 7) :=
  mkFiniteNetwork ⟨n7Adj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_lt_one) n7Boundary n7Route
    (fun {b₁ b₂} hb₁ hb₂ hne ↦ by
      rw [isChain_iff_forall_mem_pathArcs]; intro ⟨u, v⟩ huv; exact ⟨b₁, hb₁, b₂, hb₂, hne, huv⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n7_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n7_allPairs hb₁ hb h₁ hb₂ hb h₂)

private lemma n7_route {b₁ b₂ : Fin 7} (hb₁ : b₁ ∈ n7Network.boundary)
    (hb₂ : b₂ ∈ n7Network.boundary) (hne : b₁ ≠ b₂) :
    (n7Network.route hb₁ hb₂ hne).vertices = n7Route b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `n7Network` satisfies all-pairs tree consistency. -/
theorem n7Network_isAllPairsTreeConsistent : n7Network.IsAllPairsTreeConsistent :=
  fun hb₁ hb₁' h₁ hb₂ hb₂' h₂ ↦ by
    rw [n7_route, n7_route]; exact n7_allPairs hb₁ hb₁' h₁ hb₂ hb₂' h₂

/-- `n7Network` has symmetric routing. -/
theorem n7Network_hasSymmetricRouting : n7Network.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide : ∀ ⦃u v : Fin 7⦄, n7Adj u v → n7Adj v u),
    fun {b₁ b₂} hb₁ hb₂ hne ↦ by rw [n7_route, n7_route]; revert b₁ b₂ hb₁ hb₂ hne; decide⟩

/-- `n7Network` has symmetric edge weights. -/
theorem n7Network_hasSymmetricWeights : n7Network.HasSymmetricWeights := fun _ _ _ ↦ rfl

/-- `n7Network` has no unused edges. -/
theorem n7Network_noUnusedEdges : n7Network.NoUnusedEdges :=
  noUnusedEdges_of_routes n7_route (fun _ _ huv ↦ huv)

/-- `n7Network` has no symmetric-trivial internal vertices (`outDegree 5 = 4`,
`outDegree 6 = 3`). -/
theorem n7Network_not_isSymmTrivialInternal :
    ∀ x ∈ n7Network.internalVertices, ¬ n7Network.IsSymmTrivialInternal x := by
  intro x hx
  rw [n7Network_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
  rw [NetworkGraph.mem_internalVertices_iff] at hx
  have hge : 3 ≤ n7Network.graph.outDegree x := by
    change 3 ≤ (⟨n7Adj⟩ : Digraph (Fin 7)).outDegree x
    rw [Digraph.outDegree_eq_card_filter]
    exact (by decide : ∀ y : Fin 7, y ∉ n7Boundary →
      3 ≤ (Finset.univ.filter fun w : Fin 7 ↦ n7Adj y w).card) x hx
  omega

/-- Boundary `{0, 1, 2, 3, 4}` in `Fin 6` for `n7Compliant`. -/
def n7CBoundary : Finset (Fin 6) := {0, 1, 2, 3, 4}

/-- Route table of `n7Compliant` on `Fin 6`: suppressing the split copies of vertex `6` yields
`0↔2 = [0, 5, 2]` and `1↔3 = [1, 5, 3]` with weight `2` on edges `5↔2` and `5↔3`. -/
def n7CRoute (b₁ b₂ : Fin 6) : List (Fin 6) :=
  match b₁.1, b₂.1 with
  | 0, 1 => [0, 5, 1] | 1, 0 => [1, 5, 0]
  | 0, 4 => [0, 5, 4] | 4, 0 => [4, 5, 0]
  | 1, 4 => [1, 5, 4] | 4, 1 => [4, 5, 1]
  | 0, 2 => [0, 5, 2] | 2, 0 => [2, 5, 0]
  | 1, 3 => [1, 5, 3] | 3, 1 => [3, 5, 1]
  | _, _ => [b₁, b₂]

/-- Directed adjacency of `n7Compliant` on `Fin 6`. -/
def n7CAdj (u v : Fin 6) : Prop :=
  ∃ b₁ ∈ n7CBoundary, ∃ b₂ ∈ n7CBoundary, b₁ ≠ b₂ ∧ (u, v) ∈ pathArcs (n7CRoute b₁ b₂)

/-- Decidability of `n7CAdj`. -/
instance instDecidableRelN7CAdj : DecidableRel n7CAdj := fun u v ↦ by unfold n7CAdj; infer_instance

/-- Natural edge weights on `Fin 6` for `n7Compliant`: `2` on `5↔2` and `5↔3`, `1` elsewhere. -/
def n7CWeight (u v : Fin 6) : ℕ :=
  if (u = 5 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 5) then 2 else 1

private def n7CPar (v : Fin 6) : Option (Fin 6) :=
  if v = 5 then none else some 5

private def n7CRank (v : Fin 6) : ℕ :=
  if v = 5 then 0 else 1

private theorem n7C_allPairs : ∀ {b₁ b₁' b₂ b₂' : Fin 6},
    b₁ ∈ n7CBoundary → b₁' ∈ n7CBoundary → b₁ ≠ b₁' →
    b₂ ∈ n7CBoundary → b₂' ∈ n7CBoundary → b₂ ≠ b₂' →
    PathsIntersectConnected (n7CRoute b₁ b₁') (n7CRoute b₂ b₂') :=
  isAllPairsTreeConsistent_of_tree_or_direct n7CPar n7CRank
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Unique compliant and symmetric-compliant `6`-vertex network graph sharing the same PCD as
`n7Network`. -/
def n7Compliant : NetworkGraph (Fin 6) :=
  mkFiniteNetwork ⟨n7CAdj⟩ (by rw [Digraph.isLoopless_iff]; decide)
    (fun u v ↦ (n7CWeight u v : ℝ))
    (fun u v _ ↦ by have h : 0 < n7CWeight u v := by revert u v; decide
                    exact_mod_cast h)
    n7CBoundary n7CRoute
    (fun {b₁ b₂} hb₁ hb₂ hne ↦ by
      rw [isChain_iff_forall_mem_pathArcs]; intro ⟨u, v⟩ huv; exact ⟨b₁, hb₁, b₂, hb₂, hne, huv⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n7C_allPairs hb hb₁ h₁ hb hb₂ h₂)
    (by intro _ _ _ hb hb₁ hb₂ h₁ h₂; exact n7C_allPairs hb₁ hb h₁ hb₂ hb h₂)

private lemma n7C_route {b₁ b₂ : Fin 6} (hb₁ : b₁ ∈ n7Compliant.boundary)
    (hb₂ : b₂ ∈ n7Compliant.boundary) (hne : b₁ ≠ b₂) :
    (n7Compliant.route hb₁ hb₂ hne).vertices = n7CRoute b₁ b₂ :=
  mkFiniteNetwork_route_vertices _ _ _ _ _ _ _ _ _ _ _ _ _ hb₁ hb₂ hne

/-- `n7Compliant` has symmetric routing. -/
theorem n7Compliant_hasSymmetricRouting : n7Compliant.HasSymmetricRouting :=
  ⟨by rw [Digraph.isSymmetric_iff]; exact (by decide : ∀ ⦃u v : Fin 6⦄, n7CAdj u v → n7CAdj v u),
    fun {b₁ b₂} hb₁ hb₂ hne ↦ by rw [n7C_route, n7C_route]; revert b₁ b₂ hb₁ hb₂ hne; decide⟩

/-- `n7Compliant` has symmetric edge weights. -/
theorem n7Compliant_hasSymmetricWeights : n7Compliant.HasSymmetricWeights := fun u v _ ↦
  congrArg Nat.cast ((by decide : ∀ a b : Fin 6, n7CWeight a b = n7CWeight b a) u v)

/-- `n7Compliant` is symmetric-compliant. -/
theorem n7Compliant_isSymmCompliant : n7Compliant.IsSymmCompliant := by
  have hno : n7Compliant.NoUnusedEdges := noUnusedEdges_of_routes n7C_route (fun _ _ h ↦ h)
  have hnt : ∀ x ∈ n7Compliant.internalVertices, ¬ n7Compliant.IsSymmTrivialInternal x := by
    intro x hx
    rw [n7Compliant_hasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two hx]
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx5 : x = 5 := (by decide : ∀ y : Fin 6, y ∉ n7CBoundary → y = 5) x hx
    subst hx5
    have hdeg : n7Compliant.graph.outDegree 5 = 5 := by
      change (⟨n7CAdj⟩ : Digraph (Fin 6)).outDegree 5 = 5
      rw [Digraph.outDegree_eq_card_filter]; decide
    omega
  have hns : ∀ x ∈ n7Compliant.internalVertices, ¬ n7Compliant.IsSymmSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx5 : x = 5 := (by decide : ∀ y : Fin 6, y ∉ n7CBoundary → y = 5) x hx
    subst hx5
    refine not_isSymmSeparable_of_base (b₀ := 0) fun S₁ _ _ hu hc b hb ↦ ?_
    have s01 := symm_same_side n7Compliant_hasSymmetricRouting hu hc
      (b₁ := 0) (b₂ := 1) (by decide) (by decide) (by decide) (by rw [n7C_route]; decide)
    have s02 := symm_same_side n7Compliant_hasSymmetricRouting hu hc
      (b₁ := 0) (b₂ := 2) (by decide) (by decide) (by decide) (by rw [n7C_route]; decide)
    have s04 := symm_same_side n7Compliant_hasSymmetricRouting hu hc
      (b₁ := 0) (b₂ := 4) (by decide) (by decide) (by decide) (by rw [n7C_route]; decide)
    have s13 := symm_same_side n7Compliant_hasSymmetricRouting hu hc
      (b₁ := 1) (b₂ := 3) (by decide) (by decide) (by decide) (by rw [n7C_route]; decide)
    rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, _⟩ := hb
    fin_cases b
    · rfl
    · exact s01.symm
    · exact s02.symm
    · exact s13.symm.trans s01.symm
    · exact s04.symm
    · exact ((by decide : (5 : Fin 6) ∉ n7CBoundary) hbB).elim
  exact ⟨n7Compliant_hasSymmetricRouting, hno, hnt, hns⟩

/-- `n7Compliant` is compliant in the general (non-symmetric) sense. -/
theorem n7Compliant_isCompliant : n7Compliant.IsCompliant := by
  have hno : n7Compliant.NoUnusedEdges := noUnusedEdges_of_routes n7C_route (fun _ _ h ↦ h)
  have hiso : n7Compliant.HasNoIsolatedInternal :=
    n7Compliant_hasSymmetricRouting.hasNoIsolatedInternal_of_not_isSymmTrivialInternal
      n7Compliant_isSymmCompliant.2.2.1
  have hnt : ∀ x ∈ n7Compliant.internalVertices, ¬ n7Compliant.IsTrivialInternal x := by
    intro x hx ⟨_, hin, _⟩
    rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx5 : x = 5 := (by decide : ∀ y : Fin 6, y ∉ n7CBoundary → y = 5) x hx
    subst hx5
    have hdeg : n7Compliant.graph.inDegree 5 = 5 := by
      change (⟨n7CAdj⟩ : Digraph (Fin 6)).inDegree 5 = 5
      rw [Digraph.inDegree_eq_card_filter]; decide
    omega
  have hns : ∀ x ∈ n7Compliant.internalVertices, ¬ n7Compliant.IsSeparable x := by
    intro x hx; rw [NetworkGraph.mem_internalVertices_iff] at hx
    have hx5 : x = 5 := (by decide : ∀ y : Fin 6, y ∉ n7CBoundary → y = 5) x hx
    subst hx5
    refine not_isSeparable_of_base (b₀ := 0) fun S₁ _ R₁ _ _ _ huS huR h12 h21 b hb ↦ ?_
    have e : ∀ {u v : Fin 6} (hu : u ∈ n7Compliant.boundary) (hv : v ∈ n7Compliant.boundary)
        (huv : u ≠ v), (5 : Fin 6) ∈ n7CRoute u v → (u ∈ S₁ ↔ v ∈ R₁) := fun hu hv huv hm ↦
      mem_left_iff_of_route_mem huS huR h12 h21 hu hv huv ((n7C_route hu hv huv).symm ▸ hm)
    have e01 := e (u := 0) (v := 1) (by decide) (by decide) (by decide) (by decide)
    have e04 := e (u := 0) (v := 4) (by decide) (by decide) (by decide) (by decide)
    have e14 := e (u := 1) (v := 4) (by decide) (by decide) (by decide) (by decide)
    have e20 := e (u := 2) (v := 0) (by decide) (by decide) (by decide) (by decide)
    have e31 := e (u := 3) (v := 1) (by decide) (by decide) (by decide) (by decide)
    have e40 := e (u := 4) (v := 0) (by decide) (by decide) (by decide) (by decide)
    have e41 := e (u := 4) (v := 1) (by decide) (by decide) (by decide) (by decide)
    rw [NetworkGraph.mem_sourcesOf_iff] at hb; obtain ⟨hbB, _⟩ := hb
    fin_cases b
    · rfl
    · exact e14.trans e04.symm
    · exact e20.trans (e40.symm.trans (e41.trans e01.symm))
    · exact e31.trans e01.symm
    · exact e41.trans e01.symm
    · exact ((by decide : (5 : Fin 6) ∉ n7CBoundary) hbB).elim
  exact ⟨hno, hiso, hnt, hns⟩

/-- Canonical boundary bijection between `n7Network` (`Fin 7`) and `n7Compliant` (`Fin 6`). -/
def n7BoundaryEquiv :
    {b // b ∈ n7Network.boundary} ≃ {b // b ∈ n7Compliant.boundary} :=
  finPrefixEquiv (k := 5) (by decide) (by decide)
    (by intro x; change x ∈ n7Boundary ↔ x.1 < 5; revert x; decide)
    (by intro x; change x ∈ n7CBoundary ↔ x.1 < 5; revert x; decide)

private def n7To6 (x : Fin 7) : Fin 6 := ⟨x.1 % 6, Nat.mod_lt _ (by decide)⟩

private lemma n7To6_eq {x : Fin 7} {h6 : x.1 < 6} :
    (⟨x.1, h6⟩ : Fin 6) = n7To6 x :=
  Fin.ext (Nat.mod_eq_of_lt h6).symm

/-- `n7Network` and `n7Compliant` have identical Path Correlation Data. -/
theorem n7Compliant_samePCD : n7Network.SamePCD n7Compliant n7BoundaryEquiv :=
  samePCD_of_symm_natWeights (fun _ _ ↦ 1) n7CWeight n7Route n7CRoute n7BoundaryEquiv
    n7Network_hasSymmetricRouting n7Network_hasSymmetricWeights
    n7Compliant_hasSymmetricRouting n7Compliant_hasSymmetricWeights
    (funext fun _ ↦ funext fun _ ↦ by change (1 : ℝ) = ((1 : ℕ) : ℝ); simp) rfl
    n7_route n7C_route
    (fun b₁ b₂ hne ↦ by
      change natPathLength (fun _ _ ↦ 1) (n7Route b₁.1 b₂.1) =
        natPathLength n7CWeight (n7CRoute ⟨b₁.1.1, _⟩ ⟨b₂.1.1, _⟩)
      rw [n7To6_eq, n7To6_eq]
      have h : ∀ (x y : Fin 7), x ∈ n7Boundary → y ∈ n7Boundary → x ≠ y →
          natPathLength (fun _ _ ↦ 1) (n7Route x y) =
          natPathLength n7CWeight (n7CRoute (n7To6 x) (n7To6 y)) := by decide
      exact h b₁.1 b₂.1 b₁.2 b₂.2 hne)
    (fun b b₁ b₂ h₁ h₂ ↦ by
      change natPathLength (fun _ _ ↦ 1)
          (commonPrefix (n7Route b.1 b₁.1) (n7Route b.1 b₂.1)) =
        natPathLength n7CWeight (commonPrefix
          (n7CRoute ⟨b.1.1, _⟩ ⟨b₁.1.1, _⟩) (n7CRoute ⟨b.1.1, _⟩ ⟨b₂.1.1, _⟩))
      rw [n7To6_eq, n7To6_eq, n7To6_eq]
      have h : ∀ (x y z : Fin 7), x ∈ n7Boundary → y ∈ n7Boundary → z ∈ n7Boundary →
          x ≠ y → x ≠ z →
          natPathLength (fun _ _ ↦ 1) (commonPrefix (n7Route x y) (n7Route x z)) =
          natPathLength n7CWeight (commonPrefix
            (n7CRoute (n7To6 x) (n7To6 y)) (n7CRoute (n7To6 x) (n7To6 z))) := by decide
      exact h b.1 b₁.1 b₂.1 b.2 b₁.2 b₂.2 h₁ h₂)

private lemma n7_sum_out3 :
    (∑ x ∈ Finset.univ.filter fun v : Fin 7 ↦ 3 ≤ n7Network.graph.outDegree v,
      n7Network.graph.outDegree x) = 18 ∧
    (Finset.univ.filter fun v : Fin 7 ↦ 3 ≤ n7Network.graph.outDegree v).card = 5 := by
  classical
  have hsum : ∀ x : Fin 7, n7Network.graph.outDegree x =
      (Finset.univ.filter fun w : Fin 7 ↦ n7Adj x w).card := fun x ↦ by
    change (⟨n7Adj⟩ : Digraph (Fin 7)).outDegree x = _
    rw [Digraph.outDegree_eq_card_filter]
  simp_rw [hsum]
  exact ⟨by decide, by decide⟩

private lemma n7C_sum_out3 :
    (∑ x ∈ Finset.univ.filter fun v : Fin 6 ↦ 3 ≤ n7Compliant.graph.outDegree v,
      n7Compliant.graph.outDegree x) = 16 ∧
    (Finset.univ.filter fun v : Fin 6 ↦ 3 ≤ n7Compliant.graph.outDegree v).card = 4 := by
  classical
  have hsum : ∀ x : Fin 6, n7Compliant.graph.outDegree x =
      (Finset.univ.filter fun w : Fin 6 ↦ n7CAdj x w).card := fun x ↦ by
    change (⟨n7CAdj⟩ : Digraph (Fin 6)).outDegree x = _
    rw [Digraph.outDegree_eq_card_filter]
  simp_rw [hsum]
  exact ⟨by decide, by decide⟩

private lemma n7_sum_tot3 :
    (∑ x ∈ Finset.univ.filter
        fun v : Fin 7 ↦ 3 ≤ n7Network.graph.inDegree v + n7Network.graph.outDegree v,
      (n7Network.graph.inDegree x + n7Network.graph.outDegree x)) = 44 ∧
    (Finset.univ.filter
      fun v : Fin 7 ↦ 3 ≤ n7Network.graph.inDegree v + n7Network.graph.outDegree v).card = 7 := by
  classical
  have hin : ∀ x : Fin 7, n7Network.graph.inDegree x =
      (Finset.univ.filter fun w : Fin 7 ↦ n7Adj w x).card := fun x ↦ by
    change (⟨n7Adj⟩ : Digraph (Fin 7)).inDegree x = _
    rw [Digraph.inDegree_eq_card_filter]
  have hout : ∀ x : Fin 7, n7Network.graph.outDegree x =
      (Finset.univ.filter fun w : Fin 7 ↦ n7Adj x w).card := fun x ↦ by
    change (⟨n7Adj⟩ : Digraph (Fin 7)).outDegree x = _
    rw [Digraph.outDegree_eq_card_filter]
  simp_rw [hin, hout]
  exact ⟨by decide, by decide⟩

private lemma n7C_sum_tot3 :
    (∑ x ∈ Finset.univ.filter
        fun v : Fin 6 ↦ 3 ≤ n7Compliant.graph.inDegree v + n7Compliant.graph.outDegree v,
      (n7Compliant.graph.inDegree x + n7Compliant.graph.outDegree x)) = 40 ∧
    (Finset.univ.filter
        fun v : Fin 6 ↦ 3 ≤ n7Compliant.graph.inDegree v + n7Compliant.graph.outDegree v).card =
      6 := by
  classical
  have hin : ∀ x : Fin 6, n7Compliant.graph.inDegree x =
      (Finset.univ.filter fun w : Fin 6 ↦ n7CAdj w x).card := fun x ↦ by
    change (⟨n7CAdj⟩ : Digraph (Fin 6)).inDegree x = _
    rw [Digraph.inDegree_eq_card_filter]
  have hout : ∀ x : Fin 6, n7Compliant.graph.outDegree x =
      (Finset.univ.filter fun w : Fin 6 ↦ n7CAdj x w).card := fun x ↦ by
    change (⟨n7CAdj⟩ : Digraph (Fin 6)).outDegree x = _
    rw [Digraph.outDegree_eq_card_filter]
  simp_rw [hin, hout]
  exact ⟨by decide, by decide⟩

private lemma n7_sum_int :
    (∑ x ∈ n7Network.internalVertices, n7Network.graph.outDegree x) = 7 ∧
    (∑ x ∈ n7Network.internalVertices,
      (n7Network.graph.inDegree x + n7Network.graph.outDegree x)) = 14 ∧
    n7Network.internalVertices.card = 2 := by
  classical
  have hmem : ∀ x : Fin 7, x ∈ n7Network.internalVertices ↔ x ∉ n7Boundary := fun x ↦
    n7Network.mem_internalVertices_iff
  have hf : n7Network.internalVertices = Finset.univ.filter fun x : Fin 7 ↦ x ∉ n7Boundary := by
    ext x; simp [hmem]
  have hin : ∀ x : Fin 7, n7Network.graph.inDegree x =
      (Finset.univ.filter fun w : Fin 7 ↦ n7Adj w x).card := fun x ↦ by
    change (⟨n7Adj⟩ : Digraph (Fin 7)).inDegree x = _
    rw [Digraph.inDegree_eq_card_filter]
  have hout : ∀ x : Fin 7, n7Network.graph.outDegree x =
      (Finset.univ.filter fun w : Fin 7 ↦ n7Adj x w).card := fun x ↦ by
    change (⟨n7Adj⟩ : Digraph (Fin 7)).outDegree x = _
    rw [Digraph.outDegree_eq_card_filter]
  rw [hf]; simp_rw [hin, hout]
  exact ⟨by decide, by decide, by decide⟩

private lemma n7C_sum_int :
    (∑ x ∈ n7Compliant.internalVertices, n7Compliant.graph.outDegree x) = 5 ∧
    (∑ x ∈ n7Compliant.internalVertices,
      (n7Compliant.graph.inDegree x + n7Compliant.graph.outDegree x)) = 10 ∧
    n7Compliant.internalVertices.card = 1 := by
  classical
  have hmem : ∀ x : Fin 6, x ∈ n7Compliant.internalVertices ↔ x ∉ n7CBoundary := fun x ↦
    n7Compliant.mem_internalVertices_iff
  have hf : n7Compliant.internalVertices = Finset.univ.filter fun x : Fin 6 ↦ x ∉ n7CBoundary := by
    ext x; simp [hmem]
  have hin : ∀ x : Fin 6, n7Compliant.graph.inDegree x =
      (Finset.univ.filter fun w : Fin 6 ↦ n7CAdj w x).card := fun x ↦ by
    change (⟨n7CAdj⟩ : Digraph (Fin 6)).inDegree x = _
    rw [Digraph.inDegree_eq_card_filter]
  have hout : ∀ x : Fin 6, n7Compliant.graph.outDegree x =
      (Finset.univ.filter fun w : Fin 6 ↦ n7CAdj x w).card := fun x ↦ by
    change (⟨n7CAdj⟩ : Digraph (Fin 6)).outDegree x = _
    rw [Digraph.outDegree_eq_card_filter]
  rw [hf]; simp_rw [hin, hout]
  exact ⟨by decide, by decide, by decide⟩

private lemma n7_iso_of_samePCD {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hcomp : N'.IsCompliant ∨ N'.IsSymmCompliant)
    (eB : {b // b ∈ n7Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n7Network.SamePCD N' eB) :
    Nonempty (NetworkIso n7Compliant N') := by
  have hsame' : n7Compliant.SamePCD N' (n7BoundaryEquiv.symm.trans eB) :=
    n7Compliant_samePCD.symm.trans hsame
  rcases hcomp with hc | hc
  · obtain ⟨φ, _⟩ := networkIso_of_samePCD_isCompliant n7Compliant N' n7Compliant_isCompliant hc
      hsame'
    exact ⟨φ⟩
  · obtain ⟨φ, _⟩ := networkIso_of_samePCD_isSymmCompliant n7Compliant N'
      n7Compliant_isSymmCompliant hc hsame'
    exact ⟨φ⟩

/-- Every compliant or symmetric-compliant network graph with the same PCD as `n7Network` has
strictly higher average out-degree among vertices of out-degree `≥ 3` (`18/5 < 16/4`). -/
theorem n7Network_strictly_smaller_avgOutDeg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hcomp : N'.IsCompliant ∨ N'.IsSymmCompliant)
    (eB : {b // b ∈ n7Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n7Network.SamePCD N' eB) :
    let S₁ := Finset.univ.filter fun v : Fin 7 ↦ 3 ≤ n7Network.graph.outDegree v
    let S₂ := Finset.univ.filter fun v : V ↦ 3 ≤ N'.graph.outDegree v
    ((∑ v ∈ S₁, n7Network.graph.outDegree v : ℕ) : ℝ) / (S₁.card : ℝ) <
      ((∑ v ∈ S₂, N'.graph.outDegree v : ℕ) : ℝ) / (S₂.card : ℝ) := by
  classical
  obtain ⟨φ⟩ := n7_iso_of_samePCD N' hcomp eB hsame
  have hsum2 : (∑ v ∈ Finset.univ.filter fun v : V ↦ 3 ≤ N'.graph.outDegree v,
      N'.graph.outDegree v) = 16 :=
    (sum_outDegree_iso φ (fun x ↦ by rw [iso_outDegree_eq φ x])).symm.trans n7C_sum_out3.1
  have hcard2 : (Finset.univ.filter fun v : V ↦ 3 ≤ N'.graph.outDegree v).card = 4 :=
    (card_filter_iso φ (fun x ↦ by rw [iso_outDegree_eq φ x])).symm.trans n7C_sum_out3.2
  dsimp only
  have h1 := n7_sum_out3.1
  have h1c := n7_sum_out3.2
  rw [show (∑ v ∈ Finset.univ.filter fun v : Fin 7 ↦ 3 ≤ n7Network.graph.outDegree v,
      n7Network.graph.outDegree v) = 18 from h1,
    show (Finset.univ.filter fun v : Fin 7 ↦ 3 ≤ n7Network.graph.outDegree v).card = 5 from h1c]
  rw [show (∑ v ∈ Finset.univ.filter fun v : V ↦ 3 ≤ N'.graph.outDegree v,
      N'.graph.outDegree v) = 16 from hsum2,
    show (Finset.univ.filter fun v : V ↦ 3 ≤ N'.graph.outDegree v).card = 4 from hcard2]
  norm_num

/-- Every compliant or symmetric-compliant network graph with the same PCD as `n7Network` has
strictly higher average total directed degree (`inDegree + outDegree`) among vertices of total
degree `≥ 3` (`44/7 < 40/6`). -/
theorem n7Network_strictly_smaller_avgTotalDeg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hcomp : N'.IsCompliant ∨ N'.IsSymmCompliant)
    (eB : {b // b ∈ n7Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n7Network.SamePCD N' eB) :
    let S₁ := Finset.univ.filter
      fun v : Fin 7 ↦ 3 ≤ n7Network.graph.inDegree v + n7Network.graph.outDegree v
    let S₂ := Finset.univ.filter
      fun v : V ↦ 3 ≤ N'.graph.inDegree v + N'.graph.outDegree v
    ((∑ v ∈ S₁, (n7Network.graph.inDegree v + n7Network.graph.outDegree v) : ℕ) : ℝ) /
        (S₁.card : ℝ) <
      ((∑ v ∈ S₂, (N'.graph.inDegree v + N'.graph.outDegree v) : ℕ) : ℝ) / (S₂.card : ℝ) := by
  classical
  obtain ⟨φ⟩ := n7_iso_of_samePCD N' hcomp eB hsame
  have hsum2 : (∑ v ∈ Finset.univ.filter
      fun v : V ↦ 3 ≤ N'.graph.inDegree v + N'.graph.outDegree v,
      (N'.graph.inDegree v + N'.graph.outDegree v)) = 40 :=
    (sum_totalDegree_iso φ
      (fun x ↦ by rw [iso_inDegree_eq φ x, iso_outDegree_eq φ x])).symm.trans
      n7C_sum_tot3.1
  have hcard2 : (Finset.univ.filter
      fun v : V ↦ 3 ≤ N'.graph.inDegree v + N'.graph.outDegree v).card = 6 :=
    (card_filter_iso φ
      (fun x ↦ by rw [iso_inDegree_eq φ x, iso_outDegree_eq φ x])).symm.trans
      n7C_sum_tot3.2
  dsimp only
  rw [show (∑ v ∈ Finset.univ.filter
      fun v : Fin 7 ↦ 3 ≤ n7Network.graph.inDegree v + n7Network.graph.outDegree v,
      (n7Network.graph.inDegree v + n7Network.graph.outDegree v)) = 44 from n7_sum_tot3.1,
    show (Finset.univ.filter
      fun v : Fin 7 ↦ 3 ≤ n7Network.graph.inDegree v + n7Network.graph.outDegree v).card = 7 from
      n7_sum_tot3.2,
    hsum2, hcard2]
  norm_num

/-- Every compliant or symmetric-compliant network graph with the same PCD as `n7Network` has
strictly higher average internal out-degree (`7/2 < 5/1`). -/
theorem n7Network_strictly_smaller_internal_avgOutDeg {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hcomp : N'.IsCompliant ∨ N'.IsSymmCompliant)
    (eB : {b // b ∈ n7Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n7Network.SamePCD N' eB) :
    ((∑ v ∈ n7Network.internalVertices, n7Network.graph.outDegree v : ℕ) : ℝ) /
        (n7Network.internalVertices.card : ℝ) <
      ((∑ v ∈ N'.internalVertices, N'.graph.outDegree v : ℕ) : ℝ) /
        (N'.internalVertices.card : ℝ) := by
  classical
  obtain ⟨φ⟩ := n7_iso_of_samePCD N' hcomp eB hsame
  have hmem : ∀ x : Fin 6, x ∈ n7Compliant.internalVertices ↔ φ.toEquiv x ∈ N'.internalVertices :=
    fun x ↦ by
      rw [NetworkGraph.mem_internalVertices_iff, NetworkGraph.mem_internalVertices_iff,
        φ.mem_boundary_iff]
  have hsum2 : (∑ v ∈ N'.internalVertices, N'.graph.outDegree v) = 5 := by
    have h1 : n7Compliant.internalVertices =
        Finset.univ.filter fun x : Fin 6 ↦ x ∈ n7Compliant.internalVertices := by ext x; simp
    have h2 : N'.internalVertices =
        Finset.univ.filter fun y : V ↦ y ∈ N'.internalVertices := by ext y; simp
    rw [h2, ← sum_outDegree_iso φ hmem, ← h1]; exact n7C_sum_int.1
  have hcard2 : N'.internalVertices.card = 1 := by
    have h1 : n7Compliant.internalVertices =
        Finset.univ.filter fun x : Fin 6 ↦ x ∈ n7Compliant.internalVertices := by ext x; simp
    have h2 : N'.internalVertices =
        Finset.univ.filter fun y : V ↦ y ∈ N'.internalVertices := by ext y; simp
    rw [h2, ← card_filter_iso φ hmem, ← h1]; exact n7C_sum_int.2.2
  rw [n7_sum_int.1, n7_sum_int.2.2, hsum2, hcard2]
  norm_num

/-- Every compliant or symmetric-compliant network graph with the same PCD as `n7Network` has
strictly higher average internal total directed degree (`14/2 < 10/1`). -/
theorem n7Network_strictly_smaller_internal_avgTotalDeg {V : Type*} [Fintype V] [DecidableEq V]
    (N' : NetworkGraph V) (hcomp : N'.IsCompliant ∨ N'.IsSymmCompliant)
    (eB : {b // b ∈ n7Network.boundary} ≃ {b // b ∈ N'.boundary})
    (hsame : n7Network.SamePCD N' eB) :
    ((∑ v ∈ n7Network.internalVertices,
        (n7Network.graph.inDegree v + n7Network.graph.outDegree v) : ℕ) : ℝ) /
        (n7Network.internalVertices.card : ℝ) <
      ((∑ v ∈ N'.internalVertices,
        (N'.graph.inDegree v + N'.graph.outDegree v) : ℕ) : ℝ) /
        (N'.internalVertices.card : ℝ) := by
  classical
  obtain ⟨φ⟩ := n7_iso_of_samePCD N' hcomp eB hsame
  have hmem : ∀ x : Fin 6, x ∈ n7Compliant.internalVertices ↔ φ.toEquiv x ∈ N'.internalVertices :=
    fun x ↦ by
      rw [NetworkGraph.mem_internalVertices_iff, NetworkGraph.mem_internalVertices_iff,
        φ.mem_boundary_iff]
  have hsum2 : (∑ v ∈ N'.internalVertices, (N'.graph.inDegree v + N'.graph.outDegree v)) = 10 := by
    have h1 : n7Compliant.internalVertices =
        Finset.univ.filter fun x : Fin 6 ↦ x ∈ n7Compliant.internalVertices := by ext x; simp
    have h2 : N'.internalVertices =
        Finset.univ.filter fun y : V ↦ y ∈ N'.internalVertices := by ext y; simp
    rw [h2, ← sum_totalDegree_iso φ hmem, ← h1]; exact n7C_sum_int.2.1
  have hcard2 : N'.internalVertices.card = 1 := by
    have h1 : n7Compliant.internalVertices =
        Finset.univ.filter fun x : Fin 6 ↦ x ∈ n7Compliant.internalVertices := by ext x; simp
    have h2 : N'.internalVertices =
        Finset.univ.filter fun y : V ↦ y ∈ N'.internalVertices := by ext y; simp
    rw [h2, ← card_filter_iso φ hmem, ← h1]; exact n7C_sum_int.2.2
  rw [n7_sum_int.2.1, n7_sum_int.2.2, hsum2, hcard2]
  norm_num

end N7AverageDegreeCounterexample

end Papers.arxiv_1804_04574
