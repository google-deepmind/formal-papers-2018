module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene F. Dumitrescu, Allison L. Fisher,
   Timothy D. Goodrich, Travis S. Humble, Blair D. Sullivan, Andrew L. Wright, "Benchmarking
   treewidth as a practical component of tensor-network--based quantum simulation",
   arXiv:1807.04599, https://arxiv.org/abs/1807.04599, DOI:
   https://doi.org/10.1371/journal.pone.0207827. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Definitions for Treewidth, Elimination Orderings, and Tensor-Network Contraction Complexity

This module defines the graph-theoretic and tensor-network notions from the Background section
(`main.tex:360-406`) of Dumitrescu, Fisher, Goodrich, Humble, Sullivan, and Wright,
*Benchmarking treewidth as a practical component of tensor-network--based quantum simulation*
(`arXiv:1807.04599`):

1. **Tree decompositions, width, treewidth, and line graphs (`main.tex:380-392`)**:
   recalled from `PaperLib.Combinatorics.GraphMinor.Treewidth` (`SimpleGraph.IsTreeDecomposition`,
   `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`) and
   `Mathlib.Combinatorics.SimpleGraph.LineGraph` (`SimpleGraph.lineGraph`), together with the
   explicit bag-width functional `treeDecompositionWidth` and the path-closure characterization
   matching `main.tex:382-387`.
2. **Elimination orderings and fill-in graphs (`main.tex:399-403`)**:
   iterated vertex elimination (`elimStep`, `fillInStage`, `fillInGraph`), higher-numbered
   neighbors (`higherNeighbors`), elimination width (`elimWidth`), and minimum elimination width
   (`minElimWidth`).
3. **Contraction sequences and contraction complexity (`main.tex:365-376`)**:
   step-by-step edge contraction (`ContractionState`, `contractEdgeStep`, `contractionStateAfter`),
   the merged super-vertex and its open incident edge set (`mergedVertex`, `mergedIncidentEdges`,
   `mergedDegree`), sequence complexity (`contractionSeqComplexity`), and graph contraction
   complexity (`contractionComplexity`).

## Main definitions

* `Papers.arxiv_1807_04599.IsTreeDecomposition`,
  `Papers.arxiv_1807_04599.treeDecompositionWidth`,
  `Papers.arxiv_1807_04599.HasTreewidthLe`, `Papers.arxiv_1807_04599.treewidth`,
  `Papers.arxiv_1807_04599.lineGraph`
* `Papers.arxiv_1807_04599.elimStep`, `Papers.arxiv_1807_04599.fillInStage`,
  `Papers.arxiv_1807_04599.fillInGraph`, `Papers.arxiv_1807_04599.higherNeighbors`,
  `Papers.arxiv_1807_04599.elimWidth`, `Papers.arxiv_1807_04599.HasElimWidthLe`,
  `Papers.arxiv_1807_04599.minElimWidth`
* `Papers.arxiv_1807_04599.ContractionState`, `Papers.arxiv_1807_04599.contractEdgeStep`,
  `Papers.arxiv_1807_04599.contractionStateAfter`, `Papers.arxiv_1807_04599.prefixGraph`,
  `Papers.arxiv_1807_04599.mergedVertex`, `Papers.arxiv_1807_04599.mergedIncidentEdges`,
  `Papers.arxiv_1807_04599.mergedDegree`, `Papers.arxiv_1807_04599.contractionSeqComplexity`,
  `Papers.arxiv_1807_04599.HasContractionComplexityLe`,
  `Papers.arxiv_1807_04599.contractionComplexity`
-/

public section

namespace Papers.arxiv_1807_04599

open SimpleGraph

section TreewidthAndLineGraph

variable {V I : Type*}

/-- Tree decomposition of a simple graph `G` (`main.tex:380-387`), recalling
`SimpleGraph.IsTreeDecomposition` from `PaperLib.Combinatorics.GraphMinor.Treewidth`. -/
public abbrev IsTreeDecomposition := @SimpleGraph.IsTreeDecomposition

/-- Bounded-width tree decomposition predicate (`main.tex:388`), recalling
`SimpleGraph.IsTreeDecompositionOfWidthLe`. -/
public abbrev IsTreeDecompositionOfWidthLe := @SimpleGraph.IsTreeDecompositionOfWidthLe

/-- Bounded treewidth predicate (`main.tex:388`), recalling `SimpleGraph.HasTreewidthLe`. -/
public abbrev HasTreewidthLe := @SimpleGraph.HasTreewidthLe

/-- Treewidth `tw(G)` of a finite simple graph (`main.tex:388`), recalling
`SimpleGraph.treewidth`. -/
public noncomputable abbrev treewidth := @SimpleGraph.treewidth

/-- Line graph `L(G)` of a simple graph (`main.tex:391-392`), recalling
`SimpleGraph.lineGraph` from `Mathlib.Combinatorics.SimpleGraph.LineGraph`. -/
public abbrev lineGraph := @SimpleGraph.lineGraph

/-- Path-closure characterization of `IsTreeDecomposition`, matching the three conditions in
`main.tex:382-387` verbatim: vertex coverage, edge coverage, and subtree path closure. -/
theorem isTreeDecomposition_iff_pathClosure {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} :
    G.IsTreeDecomposition T X ↔
      T.IsTree ∧ (⋃ t, X t) = Set.univ ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : I, u ∈ X t ∧ v ∈ X t) ∧
        (∀ ⦃w : V⦄ ⦃r s : I⦄, w ∈ X r → w ∈ X s →
          ∀ ⦃p : T.Walk r s⦄, p.IsPath → ∀ ⦃t : I⦄, t ∈ p.support → w ∈ X t) := by
  rw [SimpleGraph.isTreeDecomposition_iff]
  refine ⟨fun ⟨hT, hV, hE, hP⟩ ↦ ⟨hT, hV, hE, fun w r s hr hs p hp t ht ↦
      (hT.preconnected_induce_iff_forall_isPath_subset.mp (hP w)) hr hs hp ht⟩,
    fun ⟨hT, hV, hE, hPath⟩ ↦ ⟨hT, hV, hE, fun w ↦
      hT.preconnected_induce_iff_forall_isPath_subset.mpr fun _ _ hr hs _ hp _ ht ↦
        hPath hr hs hp ht⟩⟩

/-- Width of a finitely indexed bag family `X : I → Set V`, defined as
`max_{t ∈ I} |X t| - 1` (`main.tex:388`). -/
noncomputable def treeDecompositionWidth [Fintype I] (X : I → Set V) : ℕ :=
  (Finset.univ.sup fun t ↦ (X t).ncard) - 1

/-- `treeDecompositionWidth X ≤ k` if and only if every bag `X t` has cardinality at most
`k + 1`. -/
theorem treeDecompositionWidth_le_iff [Fintype I] {X : I → Set V} {k : ℕ} :
    treeDecompositionWidth X ≤ k ↔ ∀ t : I, (X t).ncard ≤ k + 1 := by
  rw [treeDecompositionWidth, Nat.sub_le_iff_le_add, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- A finitely indexed tree decomposition with finite bags has `IsTreeDecompositionOfWidthLe`
at bound `k` iff its `treeDecompositionWidth` is at most `k`. -/
theorem isTreeDecompositionOfWidthLe_iff_treeDecompositionWidth_le [Fintype I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {k : ℕ} :
    G.IsTreeDecompositionOfWidthLe T X k ↔
      G.IsTreeDecomposition T X ∧ (∀ t : I, (X t).Finite) ∧ treeDecompositionWidth X ≤ k := by
  rw [SimpleGraph.isTreeDecompositionOfWidthLe_iff, treeDecompositionWidth_le_iff]
  constructor
  · rintro ⟨hTD, hbags⟩
    exact ⟨hTD, fun t ↦ (hbags t).1, fun t ↦ (hbags t).2⟩
  · rintro ⟨hTD, hfin, hcard⟩
    exact ⟨hTD, fun t ↦ ⟨hfin t, hcard t⟩⟩

end TreewidthAndLineGraph

section EliminationOrderings

variable {V : Type*}

/-- One step of the elimination game (`main.tex:401-402`): add edges to `G` making the
neighbors of `v` in `rem` a clique. -/
def elimStep (G : SimpleGraph V) (v : V) (rem : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ x ∈ rem ∧ y ∈ rem ∧ G.Adj v x ∧ G.Adj v y)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, hx, hy, hvx, hvy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, hy, hx, hvy, hvx⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hne, -⟩
    · exact G.loopless.irrefl x h
    · exact hne rfl⟩

/-- Adjacency characterization of `elimStep`. -/
theorem elimStep_adj {G : SimpleGraph V} {v : V} {rem : Set V} {x y : V} :
    (elimStep G v rem).Adj x y ↔
      G.Adj x y ∨ (x ≠ y ∧ x ∈ rem ∧ y ∈ rem ∧ G.Adj v x ∧ G.Adj v y) := by
  rfl

/-- `elimStep` only adds edges: `G ≤ elimStep G v rem`. -/
theorem le_elimStep (G : SimpleGraph V) (v : V) (rem : Set V) : G ≤ elimStep G v rem :=
  fun _ _ h ↦ elimStep_adj.mpr (Or.inl h)

/-- Stage `k` of the elimination game along an ordering `π : Fin n ≃ V` (`main.tex:401-402`),
after eliminating the first `k` vertices `π 0, …, π (k - 1)`. -/
def fillInStage (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) : ℕ → SimpleGraph V
  | 0 => G
  | k + 1 =>
    if hk : k < n then
      elimStep (fillInStage G π k) (π ⟨k, hk⟩) {u | k < (π.symm u).val}
    else
      fillInStage G π k

/-- Stage `0` of the elimination game is the original graph `G`. -/
@[simp]
theorem fillInStage_zero (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    fillInStage G π 0 = G := by
  rfl

/-- Step equation for `fillInStage` when `k < n`. -/
theorem fillInStage_succ_of_lt (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) {k : ℕ}
    (hk : k < n) :
    fillInStage G π (k + 1) =
      elimStep (fillInStage G π k) (π ⟨k, hk⟩) {u | k < (π.symm u).val} := by
  simp [fillInStage, hk]

/-- Step equation for `fillInStage` when `n ≤ k`. -/
theorem fillInStage_succ_of_le (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) {k : ℕ}
    (hk : n ≤ k) :
    fillInStage G π (k + 1) = fillInStage G π k := by
  simp [fillInStage, Nat.not_lt.mpr hk]

/-- The fill-in graph `G_π` obtained by running the elimination game along `π : Fin n ≃ V`
(`main.tex:401-402`). -/
def fillInGraph (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) : SimpleGraph V :=
  fillInStage G π n

/-- The fill-in graph `fillInGraph G π` equals stage `n` of `fillInStage G π`. -/
theorem fillInGraph_eq_fillInStage (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    fillInGraph G π = fillInStage G π n := by
  rfl

/-- The higher-numbered neighbors of `π i` in the fill-in graph `G_π` (`main.tex:403`). -/
noncomputable def higherNeighbors (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ i < j ∧ (fillInGraph G π).Adj (π i) (π j)

/-- Membership characterization of `higherNeighbors`. -/
theorem mem_higherNeighbors {G : SimpleGraph V} {n : ℕ} {π : Fin n ≃ V} {i j : Fin n} :
    j ∈ higherNeighbors G π i ↔ i < j ∧ (fillInGraph G π).Adj (π i) (π j) := by
  classical
  simp [higherNeighbors]

/-- The width of an elimination ordering `π`: the maximum over `i` of the number of
higher-numbered neighbors of `π i` in `G_π` (`main.tex:403`). -/
noncomputable def elimWidth (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (higherNeighbors G π i).card

/-- `elimWidth G π ≤ k` iff every vertex `π i` has at most `k` higher-numbered neighbors in
`G_π`. -/
theorem elimWidth_le_iff {G : SimpleGraph V} {n : ℕ} {π : Fin n ≃ V} {k : ℕ} :
    elimWidth G π ≤ k ↔ ∀ i : Fin n, (higherNeighbors G π i).card ≤ k := by
  rw [elimWidth, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Upper bound on a single vertex's higher-neighbor count by `elimWidth`. -/
theorem card_higherNeighbors_le_elimWidth (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V)
    (i : Fin n) : (higherNeighbors G π i).card ≤ elimWidth G π :=
  elimWidth_le_iff.mp le_rfl i

/-- `G` admits an elimination ordering of width at most `k` (`main.tex:403`). -/
def HasElimWidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (π : Fin n ≃ V), elimWidth G π ≤ k

/-- Characterization of `HasElimWidthLe`. -/
theorem hasElimWidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    HasElimWidthLe G k ↔ ∃ (n : ℕ) (π : Fin n ≃ V), elimWidth G π ≤ k := by
  rfl

/-- Monotonicity of `HasElimWidthLe` in the width bound. -/
theorem HasElimWidthLe.mono {G : SimpleGraph V} {k m : ℕ} (h : HasElimWidthLe G k)
    (hkm : k ≤ m) : HasElimWidthLe G m :=
  let ⟨n, π, hπ⟩ := hasElimWidthLe_iff.mp h
  hasElimWidthLe_iff.mpr ⟨n, π, hπ.trans hkm⟩

/-- Every finite graph `G` admits an elimination ordering of width at most `Nat.card V`. -/
theorem hasElimWidthLe_natCard [Finite V] (G : SimpleGraph V) :
    HasElimWidthLe G (Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  refine hasElimWidthLe_iff.mpr ⟨Fintype.card V, (Fintype.equivFin V).symm, ?_⟩
  rw [elimWidth_le_iff]
  intro i
  calc (higherNeighbors G (Fintype.equivFin V).symm i).card
      ≤ (Finset.univ : Finset (Fin (Fintype.card V))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_fin _
    _ = Nat.card V := (Nat.card_eq_fintype_card).symm

/-- Minimum elimination width over all finite elimination orderings of `G` (defaults to `0` if
`V` is infinite). -/
noncomputable def minElimWidth (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasElimWidthLe G k}

/-- Every finite graph `G` attains `minElimWidth G` on some elimination ordering. -/
theorem hasElimWidthLe_minElimWidth [Finite V] (G : SimpleGraph V) :
    HasElimWidthLe G (minElimWidth G) :=
  Nat.sInf_mem (s := {k : ℕ | HasElimWidthLe G k}) ⟨Nat.card V, hasElimWidthLe_natCard G⟩

/-- On a finite vertex type, `minElimWidth G ≤ k` iff `HasElimWidthLe G k`. -/
theorem minElimWidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    minElimWidth G ≤ k ↔ HasElimWidthLe G k :=
  ⟨(hasElimWidthLe_minElimWidth G).mono, fun hk ↦ Nat.sInf_le hk⟩

/-- Every elimination ordering gives an upper bound on `minElimWidth G`. -/
theorem minElimWidth_le_elimWidth [Finite V] {G : SimpleGraph V} {n : ℕ} (π : Fin n ≃ V) :
    minElimWidth G ≤ elimWidth G π :=
  minElimWidth_le_iff.mpr (hasElimWidthLe_iff.mpr ⟨n, π, le_rfl⟩)

end EliminationOrderings

section ContractionSequences

variable {V : Type*}

/-- Operational state during sequential edge contraction of a tensor-network graph `G`
(`main.tex:365-376`): `cluster v` is the set of original vertices currently merged with `v`,
and `remaining` is the set of uncontracted edges. -/
@[ext]
structure ContractionState (G : SimpleGraph V) where
  /-- The merged super-vertex containing each original vertex `v`. -/
  cluster : V → Set V
  /-- The set of uncontracted edges remaining in the network. -/
  remaining : Set G.edgeSet

/-- Initial contraction state before any edge is contracted: singleton vertex clusters and all
edges uncontracted. -/
def initialContractionState (G : SimpleGraph V) : ContractionState G where
  cluster v := {v}
  remaining := Set.univ

/-- Initial cluster of `v` is the singleton `{v}`. -/
@[simp]
theorem initialContractionState_cluster (G : SimpleGraph V) (v : V) :
    (initialContractionState G).cluster v = {v} := by
  rfl

/-- Initial remaining edge set is `Set.univ`. -/
@[simp]
theorem initialContractionState_remaining (G : SimpleGraph V) :
    (initialContractionState G).remaining = Set.univ := by
  rfl

/-- The set of remaining uncontracted edges incident to a merged super-vertex `C`. -/
def openIncidentEdges {G : SimpleGraph V} (rem : Set G.edgeSet) (C : Set V) : Set G.edgeSet :=
  {f : G.edgeSet | f ∈ rem ∧ ∃ w ∈ C, w ∈ (f : Sym2 V)}

/-- Membership characterization of `openIncidentEdges`. -/
theorem mem_openIncidentEdges {G : SimpleGraph V} {rem : Set G.edgeSet} {C : Set V}
    {f : G.edgeSet} :
    f ∈ openIncidentEdges rem C ↔ f ∈ rem ∧ ∃ w ∈ C, w ∈ (f : Sym2 V) := by
  rfl

/-- Merging two clusters `A` and `B` along edge `e` yields open incident edge set
`(I(A) ∪ I(B)) \ {e}`, the edge-index contraction law corresponding to `main.tex:366`. -/
theorem openIncidentEdges_union_sdiff {G : SimpleGraph V} (rem : Set G.edgeSet)
    (A B : Set V) (e : G.edgeSet) :
    openIncidentEdges (rem \ {e}) (A ∪ B) =
      (openIncidentEdges rem A ∪ openIncidentEdges rem B) \ {e} := by
  ext f
  simp only [openIncidentEdges, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_union]
  constructor
  · rintro ⟨⟨hf, hne⟩, w, hwA | hwB, hwf⟩
    · exact ⟨Or.inl ⟨hf, w, hwA, hwf⟩, hne⟩
    · exact ⟨Or.inr ⟨hf, w, hwB, hwf⟩, hne⟩
  · rintro ⟨⟨hf, w, hwA, hwf⟩ | ⟨hf, w, hwB, hwf⟩, hne⟩
    · exact ⟨⟨hf, hne⟩, w, Or.inl hwA, hwf⟩
    · exact ⟨⟨hf, hne⟩, w, Or.inr hwB, hwf⟩

/-- The merged super-vertex obtained by contracting edge `e` in state `st`: the union of the
clusters of the endpoints of `e`. -/
def mergedClusterOfEdge {G : SimpleGraph V} (st : ContractionState G) (e : G.edgeSet) : Set V :=
  ⋃ u ∈ (e : Sym2 V), st.cluster u

/-- Membership characterization of `mergedClusterOfEdge`. -/
theorem mem_mergedClusterOfEdge {G : SimpleGraph V} {st : ContractionState G} {e : G.edgeSet}
    {w : V} : w ∈ mergedClusterOfEdge st e ↔ ∃ u, u ∈ (e : Sym2 V) ∧ w ∈ st.cluster u := by
  simp [mergedClusterOfEdge]

/-- One operational edge-contraction step: merge the clusters of the endpoints of `e` into
`mergedClusterOfEdge st e` and remove `e` from the remaining edges. -/
noncomputable def contractEdgeStep {G : SimpleGraph V} (st : ContractionState G)
    (e : G.edgeSet) : ContractionState G where
  cluster w := by
    classical
    exact if w ∈ mergedClusterOfEdge st e then mergedClusterOfEdge st e else st.cluster w
  remaining := st.remaining \ {e}

/-- The remaining edges after `contractEdgeStep st e` are `st.remaining \ {e}`. -/
@[simp]
theorem contractEdgeStep_remaining {G : SimpleGraph V} (st : ContractionState G)
    (e : G.edgeSet) : (contractEdgeStep st e).remaining = st.remaining \ {e} := by
  rfl

/-- Cluster update for a vertex lying in the merged super-vertex of `e`. -/
theorem contractEdgeStep_cluster_of_mem {G : SimpleGraph V} (st : ContractionState G)
    (e : G.edgeSet) {w : V} (hw : w ∈ mergedClusterOfEdge st e) :
    (contractEdgeStep st e).cluster w = mergedClusterOfEdge st e := by
  classical
  simp [contractEdgeStep, hw]

/-- Cluster update for a vertex outside the merged super-vertex of `e`. -/
theorem contractEdgeStep_cluster_of_notMem {G : SimpleGraph V} (st : ContractionState G)
    (e : G.edgeSet) {w : V} (hw : w ∉ mergedClusterOfEdge st e) :
    (contractEdgeStep st e).cluster w = st.cluster w := by
  classical
  simp [contractEdgeStep, hw]

/-- The operational contraction state after contracting the first `k` edges of an edge ordering
`σ : Fin n ≃ G.edgeSet` (`main.tex:373-376`). -/
noncomputable def contractionStateAfter (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) :
    ℕ → ContractionState G
  | 0 => initialContractionState G
  | k + 1 =>
    if hk : k < n then
      contractEdgeStep (contractionStateAfter G σ k) (σ ⟨k, hk⟩)
    else
      contractionStateAfter G σ k

/-- At `k = 0`, `contractionStateAfter` is the initial state. -/
@[simp]
theorem contractionStateAfter_zero (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) :
    contractionStateAfter G σ 0 = initialContractionState G := by
  rfl

/-- Step equation for `contractionStateAfter` when `k < n`. -/
theorem contractionStateAfter_succ_of_lt (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : k < n) :
    contractionStateAfter G σ (k + 1) =
      contractEdgeStep (contractionStateAfter G σ k) (σ ⟨k, hk⟩) := by
  simp [contractionStateAfter, hk]

/-- Step equation for `contractionStateAfter` when `n ≤ k`. -/
theorem contractionStateAfter_succ_of_le (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    {k : ℕ} (hk : n ≤ k) :
    contractionStateAfter G σ (k + 1) = contractionStateAfter G σ k := by
  simp [contractionStateAfter, Nat.not_lt.mpr hk]

/-- The spanning subgraph of `G` consisting of the first `k` edges in ordering `σ`. -/
def prefixGraph (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (k : ℕ) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, (σ.symm ⟨s(u, v), h⟩).val < k
  symm := ⟨fun u v ⟨h, hlt⟩ ↦ by
    refine ⟨h.symm, ?_⟩
    have heq : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩

/-- Adjacency characterization of `prefixGraph`. -/
theorem prefixGraph_adj {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet} {k : ℕ} {u v : V} :
    (prefixGraph G σ k).Adj u v ↔ ∃ h : G.Adj u v, (σ.symm ⟨s(u, v), h⟩).val < k := by
  rfl

/-- `prefixGraph` is a spanning subgraph of `G`. -/
theorem prefixGraph_le (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (k : ℕ) :
    prefixGraph G σ k ≤ G :=
  fun _ _ h ↦ (prefixGraph_adj.mp h).1

/-- `prefixGraph` is monotone in the prefix length `k`. -/
theorem prefixGraph_mono (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) {k m : ℕ}
    (hkm : k ≤ m) : prefixGraph G σ k ≤ prefixGraph G σ m :=
  fun _ _ h ↦
    let ⟨hadj, hlt⟩ := prefixGraph_adj.mp h
    prefixGraph_adj.mpr ⟨hadj, lt_of_lt_of_le hlt hkm⟩

/-- At `k = 0`, `prefixGraph` is the edgeless graph `⊥`. -/
@[simp]
theorem prefixGraph_zero (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) :
    prefixGraph G σ 0 = ⊥ := by
  ext u v
  simp [prefixGraph_adj]

/-- The merged super-vertex created at step `i` of contraction sequence `σ` (`main.tex:374`). -/
noncomputable def mergedVertex (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    Set V :=
  mergedClusterOfEdge (contractionStateAfter G σ i.val) (σ i)

/-- Expression for `mergedVertex` in terms of `mergedClusterOfEdge`. -/
theorem mergedVertex_eq (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    mergedVertex G σ i = mergedClusterOfEdge (contractionStateAfter G σ i.val) (σ i) := by
  rfl

/-- The set of uncontracted edges incident to the merged super-vertex created at step `i` of
contraction sequence `σ` (`main.tex:374`). -/
noncomputable def mergedIncidentEdges (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    (i : Fin n) : Set G.edgeSet :=
  openIncidentEdges (contractionStateAfter G σ (i.val + 1)).remaining (mergedVertex G σ i)

/-- Expression for `mergedIncidentEdges` in terms of `openIncidentEdges`. -/
theorem mergedIncidentEdges_eq (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    mergedIncidentEdges G σ i =
      openIncidentEdges (contractionStateAfter G σ (i.val + 1)).remaining
        (mergedVertex G σ i) := by
  rfl

/-- The degree (number of open incident uncontracted edges) of the merged super-vertex created
at step `i` of contraction sequence `σ` (`main.tex:374`). -/
noncomputable def mergedDegree (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet)
    (i : Fin n) : ℕ :=
  (mergedIncidentEdges G σ i).ncard

/-- Expression for `mergedDegree` as the cardinality of `mergedIncidentEdges`. -/
theorem mergedDegree_eq_ncard (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    mergedDegree G σ i = (mergedIncidentEdges G σ i).ncard := by
  rfl

/-- The complexity of a contraction sequence `σ`: the largest degree of a merged vertex created
while contracting `G` according to `σ` (`main.tex:373-376`). -/
noncomputable def contractionSeqComplexity (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ G.edgeSet) :
    ℕ :=
  Finset.univ.sup fun i : Fin n ↦ mergedDegree G σ i

/-- `contractionSeqComplexity G σ ≤ k` iff every step `i` creates a merged vertex of degree at
most `k`. -/
theorem contractionSeqComplexity_le_iff {G : SimpleGraph V} {n : ℕ} {σ : Fin n ≃ G.edgeSet}
    {k : ℕ} :
    contractionSeqComplexity G σ ≤ k ↔ ∀ i : Fin n, mergedDegree G σ i ≤ k := by
  rw [contractionSeqComplexity, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

/-- Upper bound on a single step's merged degree by `contractionSeqComplexity`. -/
theorem mergedDegree_le_contractionSeqComplexity (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ G.edgeSet) (i : Fin n) :
    mergedDegree G σ i ≤ contractionSeqComplexity G σ :=
  contractionSeqComplexity_le_iff.mp le_rfl i

/-- `G` admits a contraction sequence of complexity at most `k` (`main.tex:375`). -/
def HasContractionComplexityLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (σ : Fin n ≃ G.edgeSet), contractionSeqComplexity G σ ≤ k

/-- Characterization of `HasContractionComplexityLe`. -/
theorem hasContractionComplexityLe_iff {G : SimpleGraph V} {k : ℕ} :
    HasContractionComplexityLe G k ↔
      ∃ (n : ℕ) (σ : Fin n ≃ G.edgeSet), contractionSeqComplexity G σ ≤ k := by
  rfl

/-- The contraction complexity `cc(G)` of a tensor-network graph `G`: the minimum complexity over
all finite contraction sequences of `G` (`main.tex:373-376`; meaningful for finite `G`, defaulting
to `0` when `G.edgeSet` is infinite). -/
noncomputable def contractionComplexity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasContractionComplexityLe G k}

/-- Every finite graph `G` admits a contraction sequence (of length `Nat.card G.edgeSet`) whose
complexity is at most `Nat.card G.edgeSet`. -/
theorem hasContractionComplexityLe_natCard_edgeSet [Finite V] (G : SimpleGraph V) :
    HasContractionComplexityLe G (Nat.card G.edgeSet) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine hasContractionComplexityLe_iff.mpr
    ⟨Fintype.card G.edgeSet, (Fintype.equivFin G.edgeSet).symm, ?_⟩
  rw [contractionSeqComplexity_le_iff]
  intro i
  rw [mergedDegree_eq_ncard]
  calc (mergedIncidentEdges G (Fintype.equivFin G.edgeSet).symm i).ncard
      ≤ (Set.univ : Set G.edgeSet).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card G.edgeSet := Set.ncard_univ G.edgeSet

/-- Every finite graph `G` achieves its contraction complexity with some contraction sequence. -/
theorem hasContractionComplexityLe_contractionComplexity [Finite V] (G : SimpleGraph V) :
    HasContractionComplexityLe G (contractionComplexity G) :=
  Nat.sInf_mem (s := {k : ℕ | HasContractionComplexityLe G k})
    ⟨Nat.card G.edgeSet, hasContractionComplexityLe_natCard_edgeSet G⟩

/-- Monotonicity of `HasContractionComplexityLe` in the bound `k`. -/
theorem HasContractionComplexityLe.mono {G : SimpleGraph V} {k m : ℕ}
    (h : HasContractionComplexityLe G k) (hkm : k ≤ m) : HasContractionComplexityLe G m :=
  let ⟨n, σ, hσ⟩ := hasContractionComplexityLe_iff.mp h
  hasContractionComplexityLe_iff.mpr ⟨n, σ, hσ.trans hkm⟩

/-- For any finite graph `G`, `contractionComplexity G ≤ k` iff `HasContractionComplexityLe G k`. -/
theorem contractionComplexity_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    contractionComplexity G ≤ k ↔ HasContractionComplexityLe G k :=
  ⟨(hasContractionComplexityLe_contractionComplexity G).mono, fun hk ↦ Nat.sInf_le hk⟩

/-- Every contraction sequence provides an upper bound on `contractionComplexity G`. -/
theorem contractionComplexity_le_contractionSeqComplexity [Finite V] {G : SimpleGraph V}
    {n : ℕ} (σ : Fin n ≃ G.edgeSet) :
    contractionComplexity G ≤ contractionSeqComplexity G σ :=
  contractionComplexity_le_iff.mpr (hasContractionComplexityLe_iff.mpr ⟨n, σ, le_rfl⟩)

end ContractionSequences

end Papers.arxiv_1807_04599
