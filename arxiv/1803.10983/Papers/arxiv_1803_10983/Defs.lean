module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import PaperLib.Combinatorics.StructuralDecomposition.KPlanarDrawing
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Sum

/-!
# Core Definitions for Max-Cut on Embedded 1-Planar Graphs

Core carriers and operations for Section 2 (`\label{se:preliminaries}`) and Section 3
(`\label{se:algkalmost}`) of Dahn, Kriege, and Mutzel,
*A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs*
(`arXiv:1803.10983`):

- `WeightedGraph V R`: undirected weighted simple graph `(V, E, c)` with symmetric weights
  vanishing off `graph.Adj`, directly bridged to `Cslib.WeightedCut.cutWeight`.
- `WeightedGraph.cutEdges`, `WeightedGraph.cutWeight`, `WeightedGraph.IsMaxCut`: cuts
  `δ(S, G)`, cut values `c(δ(S, G))`, and maximum-cut optimality.
- `WeightedGraph.deleteEdge`, `ContractVert`, `contractMap`, `contractSimpleGraph`,
  `WeightedGraph.contract`, `contractCut`, `splitCut`: edge removal `G - e`, vertex
  contraction `G / xy`, cut projection `S / xy`, and cut splitting `Split(S, v_{xy})`.
- `IsKAlmostPlanar`, `IsCrossingPair`, `IsOnePlanarCrossingSet`, `planarization`,
  `OnePlanarEmbedding`, `survivingCrossings`, `updateCrossings`: topological $k$-almost-planarity
  on `SimpleGraph.IsKPlanarDrawing`, 1-planar embeddings via planarizations, and the crossing
  update operation `Update(X, x, y)`.
-/

public section

namespace Papers.arxiv_1803_10983

open SimpleGraph

/-! ### 1. Weighted Graphs and Cuts -/

/-- An undirected weighted simple graph `G = (V, E, c)` with weights in `R`: `weight` is
symmetric and vanishes on non-adjacent vertex pairs. -/
@[ext]
structure WeightedGraph (V : Type*) (R : Type*) [Zero R] where
  /-- The underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- Symmetric edge weight function vanishing outside `graph.Adj`. -/
  weight : V → V → R
  /-- Symmetry of edge weights. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Edge weights vanish on non-edges. -/
  weight_eq_zero_of_not_adj : ∀ ⦃u v⦄, ¬ graph.Adj u v → weight u v = 0

namespace WeightedGraph

variable {V R : Type*}

/-- Every diagonal weight of a weighted simple graph vanishes. -/
@[simp]
theorem weight_self [Zero R] (G : WeightedGraph V R) (u : V) : G.weight u u = 0 :=
  G.weight_eq_zero_of_not_adj (G.graph.loopless.irrefl u)

/-- A weighted graph has nonnegative edge weights if `0 ≤ G.weight u v` for all `u, v`. -/
def NonnegWeights [Zero R] [LE R] (G : WeightedGraph V R) : Prop :=
  ∀ u v, 0 ≤ G.weight u v

theorem nonnegWeights_iff [Zero R] [LE R] {G : WeightedGraph V R} :
    G.NonnegWeights ↔ ∀ u v, 0 ≤ G.weight u v := Iff.rfl

theorem NonnegWeights.apply [Zero R] [LE R] {G : WeightedGraph V R}
    (hG : G.NonnegWeights) (u v : V) : 0 ≤ G.weight u v := hG u v

/-- The unordered edge weight on `Sym2 V` lifted from `G.weight`. -/
@[expose]
def edgeWeight [Zero R] (G : WeightedGraph V R) : Sym2 V → R :=
  Sym2.lift ⟨G.weight, G.weight_symm⟩

@[simp]
theorem edgeWeight_mk [Zero R] (G : WeightedGraph V R) (u v : V) :
    G.edgeWeight s(u, v) = G.weight u v := rfl

/-- The unordered edge set `δ(S, G)` of edges crossing the cut `(S, V \ S)`. -/
@[expose]
def cutEdges [Zero R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R) [DecidableRel G.graph.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.graph.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (u ∈ S) != decide (v ∈ S), fun _ _ ↦ bne_comm⟩ e

theorem mem_cutEdges_iff [Zero R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    [DecidableRel G.graph.Adj] (S : Finset V) {u v : V} :
    s(u, v) ∈ G.cutEdges S ↔ G.graph.Adj u v ∧ (u ∈ S ↔ v ∉ S) := by
  simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide]
  tauto

/-- The value `c(δ(S, G))` of the cut defined by `S ⊆ V`, using `Cslib.WeightedCut.cutWeight`. -/
@[expose]
def cutWeight [AddCommMonoid R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    (S : Finset V) : R :=
  Cslib.WeightedCut.cutWeight G.weight S

/-- Express `G.cutWeight S` directly as the double sum over `S` and `V \ S`. -/
theorem cutWeight_eq_sum [AddCommMonoid R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    (S : Finset V) : G.cutWeight S = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, G.weight u v :=
  rfl

/-- Complementing the cut side preserves the cut value. -/
theorem cutWeight_compl [AddCommMonoid R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    (S : Finset V) : G.cutWeight (Finset.univ \ S) = G.cutWeight S :=
  Cslib.WeightedCut.cutWeight_univ_sdiff_of_symm G.weight_symm S

/-- The cut value equals the sum of edge weights over the unordered cut edge set `δ(S, G)`. -/
theorem cutWeight_eq_sum_cutEdges [AddCommMonoid R] [Fintype V] [DecidableEq V]
    (G : WeightedGraph V R) [DecidableRel G.graph.Adj] (S : Finset V) :
    G.cutWeight S = ∑ e ∈ G.cutEdges S, G.edgeWeight e := by
  unfold cutWeight Cslib.WeightedCut.cutWeight
  rw [← Finset.sum_product']
  let P : Finset (V × V) := (S ×ˢ (Finset.univ \ S)).filter fun p ↦ G.graph.Adj p.1 p.2
  have hfilter : ∑ p ∈ S ×ˢ (Finset.univ \ S), G.weight p.1 p.2 = ∑ p ∈ P, G.weight p.1 p.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with h
    · rfl
    · exact G.weight_eq_zero_of_not_adj h
  rw [hfilter]
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    exact (G.mem_cutEdges_iff S).mpr ⟨hp.2, by tauto⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hp₁.1.2 (h2 ▸ hp₂.1.1)).elim
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [G.mem_cutEdges_iff S] at he
    by_cases hu : u ∈ S
    · have hv : v ∉ S := he.2.mp hu
      exact ⟨(u, v), by simp [P, hu, hv, he.1], rfl⟩
    · have hv : v ∈ S := by tauto
      exact ⟨(v, u), by simp [P, hu, hv, he.1.symm], Sym2.eq_swap⟩
  · intro _ _; rfl

/-- `S` defines a maximum cut in `G` if no vertex subset achieves a strictly larger cut value. -/
def IsMaxCut [AddCommMonoid R] [LE R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    (S : Finset V) : Prop :=
  ∀ T : Finset V, G.cutWeight T ≤ G.cutWeight S

theorem isMaxCut_iff [AddCommMonoid R] [LE R] [Fintype V] [DecidableEq V]
    {G : WeightedGraph V R} {S : Finset V} :
    G.IsMaxCut S ↔ ∀ T : Finset V, G.cutWeight T ≤ G.cutWeight S := Iff.rfl

theorem IsMaxCut.le [AddCommMonoid R] [LE R] [Fintype V] [DecidableEq V]
    {G : WeightedGraph V R} {S : Finset V} (h : G.IsMaxCut S) (T : Finset V) :
    G.cutWeight T ≤ G.cutWeight S := h T

/-- Deleting the unordered edge `{x, y}` from a weighted graph `G`. -/
@[expose]
def deleteEdge [Zero R] [DecidableEq V] (G : WeightedGraph V R) (x y : V) : WeightedGraph V R where
  graph := G.graph.deleteEdges {s(x, y)}
  weight u v := if s(u, v) = s(x, y) then 0 else G.weight u v
  weight_symm u v := by
    rw [Sym2.eq_swap (a := u) (b := v), G.weight_symm u v]
  weight_eq_zero_of_not_adj u v h := by
    split_ifs with hxy
    · rfl
    · apply G.weight_eq_zero_of_not_adj
      intro hadj
      exact h (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hxy⟩)

/-- The underlying simple graph of `G.deleteEdge x y` removes `{s(x, y)}`. -/
theorem deleteEdge_graph [Zero R] [DecidableEq V] (G : WeightedGraph V R) (x y : V) :
    (G.deleteEdge x y).graph = G.graph.deleteEdges {s(x, y)} := rfl

/-- The edge weight of `G.deleteEdge x y` zeros `{x, y}` and preserves all other weights. -/
theorem deleteEdge_weight [Zero R] [DecidableEq V] (G : WeightedGraph V R) (x y u v : V) :
    (G.deleteEdge x y).weight u v = if s(u, v) = s(x, y) then 0 else G.weight u v := rfl

theorem deleteEdge_nonnegWeights [Zero R] [Preorder R] [DecidableEq V] {G : WeightedGraph V R}
    (hG : G.NonnegWeights) (x y : V) : (G.deleteEdge x y).NonnegWeights := by
  intro u v
  dsimp [deleteEdge]
  split_ifs
  · exact le_rfl
  · exact hG u v

end WeightedGraph

/-! ### 2. Vertex Contraction and Cut Projection / Splitting -/

section Contraction

variable {V R : Type*}

/-- Vertex type of the contracted graph `G / xy`, obtained by removing `y` and representing the
contracted vertex `v_{xy}` by `⟨x, hxy⟩`. -/
abbrev ContractVert (V : Type*) (y : V) : Type _ :=
  { v : V // v ≠ y }

/-- The contracted vertex `v_{xy}` in `ContractVert V y`. -/
@[expose]
def contractedNode (x y : V) (hxy : x ≠ y) : ContractVert V y :=
  ⟨x, hxy⟩

/-- The underlying vertex representative of `contractedNode x y hxy` is `x`. -/
theorem contractedNode_val (x y : V) (hxy : x ≠ y) :
    (contractedNode x y hxy).1 = x := rfl

/-- The canonical surjection `V → V(G / xy)` mapping both `x` and `y` to `v_{xy}` and fixing all
other vertices. -/
@[expose]
def contractMap [DecidableEq V] (x y : V) (hxy : x ≠ y) (v : V) : ContractVert V y :=
  if h : v = y then ⟨x, hxy⟩ else ⟨v, h⟩

theorem contractMap_left [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    contractMap x y hxy x = contractedNode x y hxy := by
  simp [contractMap, contractedNode, hxy]

theorem contractMap_right [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    contractMap x y hxy y = contractedNode x y hxy := by
  simp [contractMap, contractedNode]

theorem contractMap_of_ne [DecidableEq V] {x y u : V} (hxy : x ≠ y) (huy : u ≠ y) :
    contractMap x y hxy u = ⟨u, huy⟩ := by
  simp [contractMap, huy]

theorem contractMap_surjective [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    Function.Surjective (contractMap x y hxy) := fun u ↦
  ⟨u.1, by simp [contractMap, u.2]⟩

theorem contractMap_eq_iff [DecidableEq V] {x y u v : V} (hxy : x ≠ y) :
    contractMap x y hxy u = contractMap x y hxy v ↔
      u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  by_cases hu : u = y <;> by_cases hv : v = y
  · subst hu hv; simp [contractMap]
  · subst hu
    have hvu : u ≠ v := Ne.symm hv
    simp only [contractMap, ↓reduceDIte, hv, Subtype.mk.injEq, hvu, hxy.symm, false_and,
      false_or, true_and]
    exact eq_comm
  · subst hv; simp [contractMap, hu]
  · simp [contractMap, hu, hv]

theorem contractMap_eq_contractedNode_iff [DecidableEq V] {x y u : V} (hxy : x ≠ y) :
    contractMap x y hxy u = contractedNode x y hxy ↔ u = x ∨ u = y := by
  by_cases hu : u = y
  · subst hu; simp [contractMap, contractedNode]
  · simp [contractMap, contractedNode, hu]

/-- Contraction `G / xy` of an unweighted simple graph `G`: merges `x` and `y` into `v_{xy}`,
collapses parallel edges, and deletes self-loops. -/
@[expose]
def contractSimpleGraph [DecidableEq V] (G : SimpleGraph V) (x y : V) (hxy : x ≠ y) :
    SimpleGraph (ContractVert V y) where
  Adj a b := a ≠ b ∧ ∃ u v, G.Adj u v ∧ contractMap x y hxy u = a ∧ contractMap x y hxy v = b
  symm := ⟨fun _ _ ⟨hne, u, v, huv, hu, hv⟩ ↦ ⟨hne.symm, v, u, huv.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem contractSimpleGraph_adj_iff [DecidableEq V] (G : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    (a b : ContractVert V y) :
    (contractSimpleGraph G x y hxy).Adj a b ↔
      a ≠ b ∧ ∃ u v, G.Adj u v ∧ contractMap x y hxy u = a ∧ contractMap x y hxy v = b :=
  Iff.rfl

theorem contractSimpleGraph_adj_cases [DecidableEq V] (G : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    {a b : ContractVert V y} (hab : a ≠ b) :
    (contractSimpleGraph G x y hxy).Adj a b ↔
      if a.1 = x then G.Adj x b.1 ∨ G.Adj y b.1
      else if b.1 = x then G.Adj a.1 x ∨ G.Adj a.1 y
      else G.Adj a.1 b.1 := by
  rw [contractSimpleGraph_adj_iff]
  refine ⟨fun ⟨_, u, v, huv, hu, hv⟩ ↦ ?_, fun h ↦ ⟨hab, ?_⟩⟩
  · split_ifs with ha hb
    · have ha' : a = contractedNode x y hxy := Subtype.ext ha
      have huxy : u = x ∨ u = y := (contractMap_eq_contractedNode_iff hxy).mp (hu.trans ha')
      have hvb : v = b.1 := by
        have hne : b ≠ contractedNode x y hxy := fun heq ↦ hab (ha'.trans heq.symm)
        have hvy : v ≠ y := fun hvy ↦ hne (hv.symm.trans (hvy ▸ contractMap_right hxy))
        have := hv
        rw [contractMap_of_ne hxy hvy] at this
        exact congrArg Subtype.val this
      subst hvb
      rcases huxy with rfl | rfl
      · exact Or.inl huv
      · exact Or.inr huv
    · have hb' : b = contractedNode x y hxy := Subtype.ext hb
      have hvxy : v = x ∨ v = y := (contractMap_eq_contractedNode_iff hxy).mp (hv.trans hb')
      have hua : u = a.1 := by
        have hne : a ≠ contractedNode x y hxy := fun heq ↦ ha (congrArg Subtype.val heq)
        have huy : u ≠ y := fun huy ↦ hne (hu.symm.trans (huy ▸ contractMap_right hxy))
        have := hu
        rw [contractMap_of_ne hxy huy] at this
        exact congrArg Subtype.val this
      subst hua
      rcases hvxy with rfl | rfl
      · exact Or.inl huv
      · exact Or.inr huv
    · have hua : u = a.1 := by
        have hne : a ≠ contractedNode x y hxy := fun heq ↦ ha (congrArg Subtype.val heq)
        have huy : u ≠ y := fun huy ↦ hne (hu.symm.trans (huy ▸ contractMap_right hxy))
        have := hu
        rw [contractMap_of_ne hxy huy] at this
        exact congrArg Subtype.val this
      have hvb : v = b.1 := by
        have hne : b ≠ contractedNode x y hxy := fun heq ↦ hb (congrArg Subtype.val heq)
        have hvy : v ≠ y := fun hvy ↦ hne (hv.symm.trans (hvy ▸ contractMap_right hxy))
        have := hv
        rw [contractMap_of_ne hxy hvy] at this
        exact congrArg Subtype.val this
      exact hua ▸ hvb ▸ huv
  · split_ifs at h with ha hb
    · rcases h with h1 | h2
      · exact ⟨x, b.1, h1, by rw [contractMap_left]; exact Subtype.ext ha.symm,
          contractMap_of_ne hxy b.2⟩
      · exact ⟨y, b.1, h2, by rw [contractMap_right]; exact Subtype.ext ha.symm,
          contractMap_of_ne hxy b.2⟩
    · rcases h with h1 | h2
      · exact ⟨a.1, x, h1, contractMap_of_ne hxy a.2,
          by rw [contractMap_left]; exact Subtype.ext hb.symm⟩
      · exact ⟨a.1, y, h2, contractMap_of_ne hxy a.2,
          by rw [contractMap_right]; exact Subtype.ext hb.symm⟩
    · exact ⟨a.1, b.1, h, contractMap_of_ne hxy a.2, contractMap_of_ne hxy b.2⟩

/-- Contraction `G / xy` of a weighted graph `G`: merges `x` and `y` into `v_{xy}`, sums weights
of parallel edges incident to `v_{xy}`, and deletes self-loops. -/
@[expose]
def WeightedGraph.contract [AddCommMonoid R] [DecidableEq V] (G : WeightedGraph V R)
    (x y : V) (hxy : x ≠ y) : WeightedGraph (ContractVert V y) R where
  graph := contractSimpleGraph G.graph x y hxy
  weight a b :=
    if a = b then 0
    else if a.1 = x then G.weight x b.1 + G.weight y b.1
    else if b.1 = x then G.weight a.1 x + G.weight a.1 y
    else G.weight a.1 b.1
  weight_symm a b := by
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      by_cases ha : a.1 = x
      · have hb : b.1 ≠ x := fun hb ↦ hab (Subtype.ext (ha.trans hb.symm))
        simp [ha, hb, G.weight_symm]
      · by_cases hb : b.1 = x
        · simp [ha, hb, G.weight_symm]
        · simp [ha, hb, G.weight_symm]
  weight_eq_zero_of_not_adj a b h := by
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      rw [contractSimpleGraph_adj_cases G.graph hxy hab] at h
      split_ifs at h ⊢ with ha hb
      · push Not at h
        rw [G.weight_eq_zero_of_not_adj h.1, G.weight_eq_zero_of_not_adj h.2, add_zero]
      · push Not at h
        rw [G.weight_eq_zero_of_not_adj h.1, G.weight_eq_zero_of_not_adj h.2, add_zero]
      · exact G.weight_eq_zero_of_not_adj h

/-- The edge weight of `G.contract x y hxy` merges parallel edges incident to `v_{xy}`. -/
theorem WeightedGraph.contract_weight [AddCommMonoid R] [DecidableEq V] (G : WeightedGraph V R)
    {x y : V} (hxy : x ≠ y) (a b : ContractVert V y) :
    (G.contract x y hxy).weight a b =
      if a = b then 0
      else if a.1 = x then G.weight x b.1 + G.weight y b.1
      else if b.1 = x then G.weight a.1 x + G.weight a.1 y
      else G.weight a.1 b.1 := rfl

/-- Contracting two vertices preserves nonnegative edge weights. -/
theorem WeightedGraph.contract_nonnegWeights [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] [DecidableEq V] {G : WeightedGraph V R} (hG : G.NonnegWeights)
    {x y : V} (hxy : x ≠ y) : (G.contract x y hxy).NonnegWeights := by
  intro a b
  dsimp [WeightedGraph.contract]
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hG _ _) (hG _ _)
  · exact add_nonneg (hG _ _) (hG _ _)
  · exact hG _ _

/-- For `ℕ`-weighted graphs, `G.contract x y hxy` is a `Cslib.WeightedCut.IsContractionOf` along
`contractMap x y hxy`. -/
theorem WeightedGraph.isContractionOf_contract [Fintype V] [DecidableEq V]
    (G : WeightedGraph V ℕ) {x y : V} (hxy : x ≠ y) :
    Cslib.WeightedCut.IsContractionOf G.weight (contractMap x y hxy)
      (G.contract x y hxy).weight where
  surj := contractMap_surjective hxy
  multigraph := ⟨(G.contract x y hxy).weight_symm, (G.contract x y hxy).weight_self⟩
  offDiag a b hab := by
    have hfib : ∀ c : ContractVert V y,
        Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = c) =
          if c.1 = x then {x, y} else {c.1} := by
      intro c
      split_ifs with hc
      · have hc' : c = contractedNode x y hxy := Subtype.ext hc
        ext u
        simp [hc', contractMap_eq_contractedNode_iff hxy]
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hu
          by_cases huy : u = y
          · subst huy
            rw [contractMap_right] at hu
            exact (hc (congrArg Subtype.val hu.symm)).elim
          · rw [contractMap_of_ne hxy huy] at hu
            exact congrArg Subtype.val hu
        · rintro rfl
          exact contractMap_of_ne hxy c.2
    rw [hfib a, hfib b]
    dsimp [WeightedGraph.contract]
    simp only [hab, ↓reduceIte]
    split_ifs with ha hb
    · exact (hab (Subtype.ext (ha.trans hb.symm))).elim
    · simp [Finset.sum_pair hxy]
    · simp [Finset.sum_pair hxy]
    · simp

/-- Projected vertex set `S / xy` in `G / xy` (`main.tex` lines 371–375). When `x` and `y` lie on
the same side of `S`, `v_{xy} ∈ S / xy ↔ x ∈ S ∧ y ∈ S`. -/
@[expose]
def contractCut [Fintype V] [DecidableEq V] (x y : V) (_hxy : x ≠ y) (S : Finset V) :
    Finset (ContractVert V y) :=
  Finset.univ.filter fun u ↦ u.1 ∈ S

theorem mem_contractCut_iff [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y) (S : Finset V)
    (u : ContractVert V y) : u ∈ contractCut x y hxy S ↔ u.1 ∈ S := by
  simp [contractCut]

/-- Restored vertex set `Split(S, v_{xy})` in `G` (`main.tex` lines 376–380): pulls back `S`
along `contractMap x y hxy` via `Cslib.WeightedCut.pullbackCut`. -/
@[expose]
def splitCut [Fintype V] [DecidableEq V] (x y : V) (hxy : x ≠ y)
    (S : Finset (ContractVert V y)) : Finset V :=
  Cslib.WeightedCut.pullbackCut (contractMap x y hxy) S

theorem mem_splitCut_iff [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (S : Finset (ContractVert V y)) (u : V) :
    u ∈ splitCut x y hxy S ↔ contractMap x y hxy u ∈ S :=
  Cslib.WeightedCut.mem_pullbackCut _ _ _

/-- `splitCut` matches the piecewise formula of Section 2 (`main.tex` lines 376–380). -/
theorem splitCut_eq_ite [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (S : Finset (ContractVert V y)) :
    splitCut x y hxy S =
      if contractedNode x y hxy ∈ S then
        (S.image Subtype.val) ∪ {x, y}
      else
        S.image Subtype.val := by
  ext u
  rw [mem_splitCut_iff]
  split_ifs with hv
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    by_cases huy : u = y
    · subst huy; simp [contractMap_right, hv]
    · rw [contractMap_of_ne hxy huy]
      constructor
      · intro hu; exact Or.inl ⟨⟨u, huy⟩, hu, rfl⟩
      · rintro (⟨⟨w, hw⟩, hmem, rfl⟩ | rfl | rfl)
        · exact hmem
        · exact hv
        · exact (huy rfl).elim
  · simp only [Finset.mem_image]
    by_cases huy : u = y
    · subst huy
      simp only [contractMap_right, hv, false_iff, not_exists, not_and]
      intro a _ h
      exact a.2 h
    · rw [contractMap_of_ne hxy huy]
      exact ⟨fun hu ↦ ⟨⟨u, huy⟩, hu, rfl⟩, fun ⟨⟨w, hw⟩, hmem, heq⟩ ↦ by subst heq; exact hmem⟩

/-- Both contracted endpoints lie on the same side of `splitCut x y hxy S`. -/
theorem splitCut_same_side [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (S : Finset (ContractVert V y)) :
    x ∈ splitCut x y hxy S ↔ y ∈ splitCut x y hxy S := by
  simp [mem_splitCut_iff, contractMap_left, contractMap_right]

/-- Splitting a contracted cut restores `S` whenever `x` and `y` lie on the same side of `S`. -/
theorem splitCut_contractCut [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y) {S : Finset V}
    (hsame : x ∈ S ↔ y ∈ S) :
    splitCut x y hxy (contractCut x y hxy S) = S := by
  ext u
  rw [mem_splitCut_iff, mem_contractCut_iff]
  by_cases huy : u = y
  · subst huy; simp [contractMap_right, contractedNode, hsame]
  · simp [contractMap_of_ne hxy huy]

/-- Contracting a split cut recovers the original cut in `G / xy`. -/
theorem contractCut_splitCut [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (S : Finset (ContractVert V y)) :
    contractCut x y hxy (splitCut x y hxy S) = S := by
  ext u
  rw [mem_contractCut_iff, mem_splitCut_iff, contractMap_of_ne hxy u.2]

end Contraction

/-! ### 3. 1-Planar Crossings, Planarizations, and $k$-Almost-Planarity -/

section OnePlanar

variable {V : Type*}

/-- A graph `G` is **$k$-almost-planar** if it admits a topological `1`-planar simple drawing
(`SimpleGraph.IsKPlanarDrawing G 1`) with at most `k` edge crossings (`main.tex` line 367). -/
def IsKAlmostPlanar (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsKPlanarDrawing 1 ν γ ∧ G.crossingCount ν γ ≤ k

theorem isKAlmostPlanar_iff {G : SimpleGraph V} {k : ℕ} :
    IsKAlmostPlanar G k ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsKPlanarDrawing 1 ν γ ∧ G.crossingCount ν γ ≤ k := Iff.rfl

/-- Every `$k$-almost-planar` graph is `$1$-planar`. -/
theorem IsKAlmostPlanar.isKPlanar_one {G : SimpleGraph V} {k : ℕ} (h : IsKAlmostPlanar G k) :
    G.IsKPlanar 1 :=
  SimpleGraph.isKPlanar_iff.mpr <|
    let ⟨ν, γ, hD, _⟩ := h
    ⟨ν, γ, hD⟩

/-- Monotonicity of `$k$-almost-planarity` in the crossing budget `k`. -/
theorem IsKAlmostPlanar.mono_k {G : SimpleGraph V} {k k' : ℕ} (h : IsKAlmostPlanar G k)
    (hle : k ≤ k') : IsKAlmostPlanar G k' :=
  let ⟨ν, γ, hD, hc⟩ := h
  ⟨ν, γ, hD, hc.trans hle⟩

/-- `0`-almost-planarity is equivalent to topological planarity on finite graphs. -/
theorem isKAlmostPlanar_zero_iff_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) :
    IsKAlmostPlanar G 0 ↔ G.IsTopologicallyPlanar := by
  constructor
  · rintro ⟨ν, γ, hD, hc⟩
    have hc0 : G.crossingCount ν γ = 0 := Nat.eq_zero_of_le_zero hc
    have hsim : G.IsSimpleDrawing ν γ := (SimpleGraph.isKPlanarDrawing_iff.mp hD).1
    have hcr0 : G.topologicalCrossingNumber = 0 :=
      Nat.eq_zero_of_le_zero (hc0 ▸ hsim.topologicalCrossingNumber_le)
    exact (SimpleGraph.isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero G).mpr hcr0
  · intro hplan
    obtain ⟨ν, γ, hP⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp hplan
    have hzero : G.crossingCount ν γ = 0 := by
      rw [SimpleGraph.crossingCount_def]
      have hempty : {q : Sym2 (Sym2 V) × ℂ |
          ∃ (u v u' v' : V) (h₁ : G.Adj u v) (h₂ : G.Adj u' v'),
            q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
              q.2 ∈ (γ h₁ '' Set.Ioo (0 : unitInterval) 1) ∩
                (γ h₂ '' Set.Ioo (0 : unitInterval) 1)} = ∅ := by
        ext ⟨p, z⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, v, u', v', h₁, h₂, _, hne, hz⟩
        exact Set.disjoint_left.mp (hP.disjoint_image_Ioo h₁ h₂ hne) hz.1 hz.2
      rw [hempty, Set.ncard_empty]
    refine ⟨ν, γ, SimpleGraph.isKPlanarDrawing_iff.mpr ⟨hP.isSimpleDrawing, fun e _ ↦ ?_⟩, ?_⟩
    · exact (hP.isSimpleDrawing.edgeCrossingCount_le_crossingCount e).trans (by omega)
    · exact hzero.le

/-- An unordered pair of edges `χ = {e₁, e₂}` is a valid crossing pair in `G` when both `e₁` and
`e₂` are edges of `G` with pairwise disjoint endpoints. -/
def IsCrossingPair (G : SimpleGraph V) (χ : Sym2 (Sym2 V)) : Prop :=
  ∃ e₁ e₂ : Sym2 V,
    χ = s(e₁, e₂) ∧ e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ ∀ w : V, ¬(w ∈ e₁ ∧ w ∈ e₂)

theorem isCrossingPair_iff {G : SimpleGraph V} {χ : Sym2 (Sym2 V)} :
    IsCrossingPair G χ ↔
      ∃ e₁ e₂ : Sym2 V,
        χ = s(e₁, e₂) ∧ e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ ∀ w : V, ¬(w ∈ e₁ ∧ w ∈ e₂) := Iff.rfl

/-- The set of endpoints of the two crossing edges in `χ`. -/
def crossingVertices (χ : Sym2 (Sym2 V)) : Set V :=
  { w : V | ∃ e ∈ χ, w ∈ e }

theorem mem_crossingVertices_iff {χ : Sym2 (Sym2 V)} {w : V} :
    w ∈ crossingVertices χ ↔ ∃ e ∈ χ, w ∈ e := Iff.rfl

/-- A finite set `X` of edge pairs is a valid `1`-planar crossing set on `G` if every pair in `X`
is a crossing pair of `G` and every edge of `G` belongs to at most one crossing in `X`. -/
def IsOnePlanarCrossingSet (G : SimpleGraph V) (X : Finset (Sym2 (Sym2 V))) : Prop :=
  (∀ χ ∈ X, IsCrossingPair G χ) ∧
    ∀ χ₁ ∈ X, ∀ χ₂ ∈ X, ∀ e : Sym2 V, e ∈ χ₁ → e ∈ χ₂ → χ₁ = χ₂

theorem isOnePlanarCrossingSet_iff {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))} :
    IsOnePlanarCrossingSet G X ↔
      (∀ χ ∈ X, IsCrossingPair G χ) ∧
        ∀ χ₁ ∈ X, ∀ χ₂ ∈ X, ∀ e : Sym2 V, e ∈ χ₁ → e ∈ χ₂ → χ₁ = χ₂ := Iff.rfl

theorem IsOnePlanarCrossingSet.isCrossingPair {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (h : IsOnePlanarCrossingSet G X) {χ : Sym2 (Sym2 V)} (hχ : χ ∈ X) :
    IsCrossingPair G χ := h.1 χ hχ

theorem IsOnePlanarCrossingSet.eq_of_mem {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (h : IsOnePlanarCrossingSet G X) {χ₁ χ₂ : Sym2 (Sym2 V)} (h₁ : χ₁ ∈ X) (h₂ : χ₂ ∈ X)
    {e : Sym2 V} (he₁ : e ∈ χ₁) (he₂ : e ∈ χ₂) : χ₁ = χ₂ :=
  h.2 χ₁ h₁ χ₂ h₂ e he₁ he₂

/-- The **planarization** `G^×` of `(G, X)` on `V ⊕ X`: uncrossed edges of `G` remain edges
between vertices of `V`, while each crossing `χ = {e_{vy}, e_{wz}} ∈ X` is replaced by a degree-4
crossing vertex joined by half-edges to its four endpoints `v, y, w, z`. -/
@[expose]
def planarization (G : SimpleGraph V) (X : Finset (Sym2 (Sym2 V))) :
    SimpleGraph (V ⊕ { χ : Sym2 (Sym2 V) // χ ∈ X }) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v ∧ ∀ χ ∈ X, s(u, v) ∉ χ
    | Sum.inl u, Sum.inr χ => ∃ e ∈ χ.1, u ∈ e
    | Sum.inr χ, Sum.inl u => ∃ e ∈ χ.1, u ∈ e
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact ⟨h.1.symm, fun χ hχ hmem ↦ h.2 χ hχ (Sym2.eq_swap ▸ hmem)⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl u => exact G.loopless.irrefl u h.1
    | inr _ => exact h⟩

/-- Adjacency between two original vertices in `planarization G X`. -/
theorem planarization_adj_inl_inl {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (u v : V) :
    (planarization G X).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v ∧ ∀ χ ∈ X, s(u, v) ∉ χ :=
  Iff.rfl

/-- Adjacency between an original vertex and a crossing vertex in `planarization G X`. -/
theorem planarization_adj_inl_inr {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (u : V) (χ : { χ : Sym2 (Sym2 V) // χ ∈ X }) :
    (planarization G X).Adj (Sum.inl u) (Sum.inr χ) ↔ ∃ e ∈ χ.1, u ∈ e :=
  Iff.rfl

/-- Adjacency between a crossing vertex and an original vertex in `planarization G X`. -/
theorem planarization_adj_inr_inl {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (χ : { χ : Sym2 (Sym2 V) // χ ∈ X }) (u : V) :
    (planarization G X).Adj (Sum.inr χ) (Sum.inl u) ↔ ∃ e ∈ χ.1, u ∈ e :=
  Iff.rfl

/-- No two crossing vertices are adjacent in `planarization G X`. -/
theorem planarization_adj_inr_inr {G : SimpleGraph V} {X : Finset (Sym2 (Sym2 V))}
    (χ₁ χ₂ : { χ : Sym2 (Sym2 V) // χ ∈ X }) :
    ¬ (planarization G X).Adj (Sum.inr χ₁) (Sum.inr χ₂) :=
  id

/-- A **1-planar embedding** of `G` represented by its crossing set `X` together with topological
planarity of the planarization `planarization G X` (modeling faces of edges and half-edges as in
Section 2, `main.tex` line 362). -/
@[ext]
structure OnePlanarEmbedding (G : SimpleGraph V) where
  /-- The finite set `X` of crossing edge pairs. -/
  crossings : Finset (Sym2 (Sym2 V))
  /-- Every pair in `X` consists of disjoint edges and each edge crosses at most once. -/
  valid : IsOnePlanarCrossingSet G crossings
  /-- The planarization `G^×` admits a topological planar drawing. -/
  planar_planarization : (planarization G crossings).IsTopologicallyPlanar

/-- When `X = ∅`, the planarization `planarization G ∅` is isomorphic to `G`. -/
def planarizationEmptyIso (G : SimpleGraph V) :
    planarization G ∅ ≃g G where
  toFun := fun | Sum.inl u => u | Sum.inr χ => absurd χ.2 (Finset.notMem_empty _)
  invFun := Sum.inl
  left_inv := fun | Sum.inl _ => rfl | Sum.inr χ => absurd χ.2 (Finset.notMem_empty _)
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | inr χ => exact absurd χ.2 (Finset.notMem_empty _)
    | inl u =>
      cases b with
      | inr χ => exact absurd χ.2 (Finset.notMem_empty _)
      | inl v => simp [planarization]

/-- A `1`-planar embedding with `X = ∅` certifies that `G` is topologically planar. -/
theorem OnePlanarEmbedding.isTopologicallyPlanar_of_empty {G : SimpleGraph V}
    (E : OnePlanarEmbedding G) (hX : E.crossings = ∅) : G.IsTopologicallyPlanar := by
  have hp : (planarization G ∅).IsTopologicallyPlanar := hX ▸ E.planar_planarization
  exact (SimpleGraph.Iso.isTopologicallyPlanar_iff (planarizationEmptyIso G)).mp hp

/-- Computable predicate checking whether edge `e` is incident to `y` and its other endpoint `u ≠ x`
is already adjacent to `x` in `G`. -/
@[expose]
def edgeHasParallelConflict [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun a b ↦
    (decide (a = y) && decide (b ≠ x) && decide (G.Adj b x)) ||
    (decide (b = y) && decide (a ≠ x) && decide (G.Adj a x)),
    fun _ _ ↦ Bool.or_comm _ _⟩

/-- The crossings of `X` that survive contracting `x` and `y` (`Update(X, x, y)` before relabeling):
removes every crossing containing both `x` and `y`, as well as any crossing containing an edge
`{u, y}` that merges in parallel with an existing edge `{u, x}`. -/
@[expose]
def survivingCrossings [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset (Sym2 (Sym2 V))) (x y : V) : Finset (Sym2 (Sym2 V)) :=
  X.filter fun χ ↦
    Sym2.lift ⟨fun e₁ e₂ ↦
      !((decide (x ∈ e₁) || decide (x ∈ e₂)) && (decide (y ∈ e₁) || decide (y ∈ e₂))) &&
      !(edgeHasParallelConflict G x y e₁ || edgeHasParallelConflict G x y e₂),
      fun _ _ ↦ by
        simp only [Bool.or_comm]⟩ χ

/-- Helper to check whether `χ` contains an edge `s(u, y)` whose parallel partner `s(u, x)` is
already present in `G`. -/
def HasParallelConflict (G : SimpleGraph V) (x y : V) (χ : Sym2 (Sym2 V)) : Prop :=
  ∃ u : V, s(u, y) ∈ χ ∧ u ≠ x ∧ G.Adj u x

theorem hasParallelConflict_iff {G : SimpleGraph V} {x y : V} {χ : Sym2 (Sym2 V)} :
    HasParallelConflict G x y χ ↔ ∃ u : V, s(u, y) ∈ χ ∧ u ≠ x ∧ G.Adj u x := Iff.rfl

private theorem edgeHasParallelConflict_eq_true_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (e : Sym2 V) :
    edgeHasParallelConflict G x y e = true ↔ ∃ u : V, e = s(u, y) ∧ u ≠ x ∧ G.Adj u x := by
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeHasParallelConflict, Sym2.lift_mk, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨⟨rfl, hbx⟩, hadj⟩ | ⟨⟨rfl, hax⟩, hadj⟩)
    · exact ⟨b, Sym2.eq_swap, hbx, hadj⟩
    · exact ⟨a, rfl, hax, hadj⟩
  · rintro ⟨u, heq, hux, hadj⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨⟨rfl, hux⟩, hadj⟩
    · exact Or.inl ⟨⟨rfl, hux⟩, hadj⟩

/-- Membership characterization for `survivingCrossings`. -/
theorem mem_survivingCrossings_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset (Sym2 (Sym2 V))) (x y : V) {χ : Sym2 (Sym2 V)} :
    χ ∈ survivingCrossings G X x y ↔
      χ ∈ X ∧ ¬ (x ∈ crossingVertices χ ∧ y ∈ crossingVertices χ) ∧
        ¬ HasParallelConflict G x y χ := by
  induction χ using Sym2.ind with | _ e₁ e₂ =>
  simp only [survivingCrossings, Finset.mem_filter, Sym2.lift_mk, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, mem_crossingVertices_iff, HasParallelConflict,
    Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  have h1 : edgeHasParallelConflict G x y e₁ = false ↔
      ¬ ∃ u : V, e₁ = s(u, y) ∧ u ≠ x ∧ G.Adj u x := by
    rw [← Bool.not_eq_true, edgeHasParallelConflict_eq_true_iff]
  have h2 : edgeHasParallelConflict G x y e₂ = false ↔
      ¬ ∃ u : V, e₂ = s(u, y) ∧ u ≠ x ∧ G.Adj u x := by
    rw [← Bool.not_eq_true, edgeHasParallelConflict_eq_true_iff]
  rw [h1, h2]
  constructor
  · rintro ⟨hχ, hxy, hpar⟩
    refine ⟨hχ, ?_, ?_⟩
    · rintro ⟨hx, hy⟩
      rcases hxy with ⟨h1x, h2x⟩ | ⟨h1y, h2y⟩
      · exact hx.elim h1x h2x
      · exact hy.elim h1y h2y
    · rintro ⟨u, hmem, hux, hadj⟩
      rcases hmem with h | h
      · exact hpar.1 ⟨u, h.symm, hux, hadj⟩
      · exact hpar.2 ⟨u, h.symm, hux, hadj⟩
  · rintro ⟨hχ, hxy, hpar⟩
    refine ⟨hχ, ?_, ?_, ?_⟩
    · by_cases hx : x ∈ e₁ ∨ x ∈ e₂
      · right
        have hny : ¬ (y ∈ e₁ ∨ y ∈ e₂) := fun hy ↦ hxy ⟨hx, hy⟩
        exact ⟨fun h ↦ hny (Or.inl h), fun h ↦ hny (Or.inr h)⟩
      · left
        exact ⟨fun h ↦ hx (Or.inl h), fun h ↦ hx (Or.inr h)⟩
    · rintro ⟨u, rfl, hux, hadj⟩
      exact hpar ⟨u, Or.inl rfl, hux, hadj⟩
    · rintro ⟨u, rfl, hux, hadj⟩
      exact hpar ⟨u, Or.inr rfl, hux, hadj⟩

/-- `Update(X, x, y)`: relabels surviving crossings along `contractMap x y hxy`. -/
@[expose]
def updateCrossings [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset (Sym2 (Sym2 V))) (x y : V) (hxy : x ≠ y) :
    Finset (Sym2 (Sym2 (ContractVert V y))) :=
  (survivingCrossings G X x y).image (Sym2.map (Sym2.map (contractMap x y hxy)))

theorem survivingCrossings_subset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset (Sym2 (Sym2 V))) (x y : V) :
    survivingCrossings G X x y ⊆ X :=
  Finset.filter_subset _ _

/-- Contracting two endpoints `x, y` belonging to a crossing `χ ∈ X` removes at least `χ` from
`survivingCrossings`. -/
theorem survivingCrossings_ssubset_of_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Finset (Sym2 (Sym2 V))} {x y : V} {χ : Sym2 (Sym2 V)} (hχ : χ ∈ X)
    (hx : x ∈ crossingVertices χ) (hy : y ∈ crossingVertices χ) :
    survivingCrossings G X x y ⊂ X := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨survivingCrossings_subset G X x y, fun heq ↦ ?_⟩
  have hmem : χ ∈ survivingCrossings G X x y := heq.symm ▸ hχ
  exact ((mem_survivingCrossings_iff G X x y).mp hmem).2.1 ⟨hx, hy⟩

/-- The cardinality of `updateCrossings G X x y` is strictly less than `X.card` whenever `x` and
`y` belong to a common crossing in `X`. -/
theorem card_updateCrossings_lt [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Finset (Sym2 (Sym2 V))} {x y : V} (hxy : x ≠ y) {χ : Sym2 (Sym2 V)} (hχ : χ ∈ X)
    (hx : x ∈ crossingVertices χ) (hy : y ∈ crossingVertices χ) :
    (updateCrossings G X x y hxy).card < X.card :=
  Finset.card_image_le.trans_lt
    (Finset.card_lt_card (survivingCrossings_ssubset_of_mem G hχ hx hy))

end OnePlanar

end Papers.arxiv_1803_10983
