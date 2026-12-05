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

public import Papers.arxiv_1803_10983.Defs
public import Papers.arxiv_1803_10983.CrossingRemoval
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic

import Mathlib.Data.Nat.Bitwise

/-!
# Computable 3-Way Branching and Leaf Planarity for Encoded 1-Planar Max-Cut

This module builds the binary-encoded instance types, promise problems, computable `3`-way
branching operations, cut-existence equivalence, and leaf-planarity soundness required for the
machine-level fixed-parameter tractability theorem (`Papers.«arxiv-1803.10983».FPT`):

- `RawCrossing`, `OnePlanarMaxCutInstance`, `encRawCrossing`, `encOnePlanarMaxCut`, and
  `OnePlanarMaxCutInstance.numCrossings`.
- `PlanarMaxCutPromise` and `OnePlanarMaxCutPromise` as `Cslib.Complexity.PromiseProblem`s.
- `branchStep`, `branchChoices`, and `branchLeaf`: computable `3`-way branching on binary-encoded
  weighted edge lists and crossing lists.
- `mem_MaxCut_iff_exists_branchLeaf`: unconditional cut-existence equivalence between an encoded
  instance and its `≤ 2 ^ (2 * k)` branching leaves.
- `isPlanarMaxCutInstance_branchLeaf`: every valid leaf reached from a valid embedded `1`-planar
  instance is topologically planar (via Lemma 1: `contractEmbedding`, `deleteEdgeEmbedding`).
-/

public section

namespace Papers.arxiv_1803_10983

open Cslib.Complexity Turing.MultiTapeTM

/-- A raw crossing specification `{e_{vy}, e_{wz}}` over `ℕ`-labeled vertices for binary-encoded
embedded `1`-planar Max-Cut instances. -/
@[ext]
structure RawCrossing where
  /-- First endpoint `v` of the first crossing edge `e_{vy}`. -/
  v : ℕ
  /-- Second endpoint `y` of the first crossing edge `e_{vy}`. -/
  y : ℕ
  /-- First endpoint `w` of the second crossing edge `e_{wz}`. -/
  w : ℕ
  /-- Second endpoint `z` of the second crossing edge `e_{wz}`. -/
  z : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `RawCrossing` as framed nested pairs `(v, (y, (w, z)))`. -/
@[expose]
def encRawCrossing : RawCrossing ↪ List Bool :=
  ⟨fun χ ↦ encPair encNat (encPair encNat (encPair encNat encNat)) (χ.v, (χ.y, (χ.w, χ.z))),
    fun a b h ↦ by
      have hp := (encPair encNat (encPair encNat (encPair encNat encNat))).injective h
      cases a; cases b; simp_all⟩

/-- A binary-encodable instance of the embedded `1`-planar Max-Cut decision problem: a list of
`ℕ`-weighted edges (`MaxCut.WeightedEdge`), a list of crossing pairs (`RawCrossing`), and a target
cut-weight threshold `bound`. -/
@[ext]
structure OnePlanarMaxCutInstance where
  /-- Weighted edges of the graph. -/
  edges : List MaxCut.WeightedEdge
  /-- Crossing pairs of the given `1`-planar embedding. -/
  crossings : List RawCrossing
  /-- Target cut weight threshold. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `OnePlanarMaxCutInstance` as `(edges, (crossings, bound))`. -/
@[expose]
def encOnePlanarMaxCut : OnePlanarMaxCutInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList MaxCut.encWeightedEdge)
      (encPair (encList encRawCrossing) encNat) (x.edges, (x.crossings, x.bound)),
    fun a b h ↦ by
      have hp := (encPair (encList MaxCut.encWeightedEdge)
        (encPair (encList encRawCrossing) encNat)).injective h
      cases a; cases b; simp_all⟩

/-- The parameterization of embedded `1`-planar Max-Cut by the crossing count
`k = x.crossings.length` (`main.tex` Theorem 3, `\label{theo:fpt}`). -/
@[expose]
def OnePlanarMaxCutInstance.numCrossings (x : OnePlanarMaxCutInstance) : ℕ :=
  x.crossings.length

/-- The crossing-count parameter equals the length of `x.crossings`. -/
theorem OnePlanarMaxCutInstance.numCrossings_eq (x : OnePlanarMaxCutInstance) :
    x.numCrossings = x.crossings.length := rfl

/-- Forgetting the crossing list turns a `OnePlanarMaxCutInstance` into a `MaxCutInstance`. -/
@[expose]
def OnePlanarMaxCutInstance.toMaxCutInstance (x : OnePlanarMaxCutInstance) : MaxCutInstance :=
  ⟨x.edges, x.bound⟩

/-- The underlying edge list of `x.toMaxCutInstance` is `x.edges`. -/
theorem OnePlanarMaxCutInstance.toMaxCutInstance_edges (x : OnePlanarMaxCutInstance) :
    x.toMaxCutInstance.edges = x.edges := rfl

/-- The target cut-weight threshold of `x.toMaxCutInstance` is `x.bound`. -/
theorem OnePlanarMaxCutInstance.toMaxCutInstance_bound (x : OnePlanarMaxCutInstance) :
    x.toMaxCutInstance.bound = x.bound := rfl

/-- Underlying simple graph on `ℕ` induced by a `List MaxCut.WeightedEdge` (ignoring self-loops and
merging parallel edges). -/
@[expose]
def edgeListGraph (E : List MaxCut.WeightedEdge) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ∃ e ∈ E, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ ↦ ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `edgeListGraph`. -/
theorem edgeListGraph_adj_iff (E : List MaxCut.WeightedEdge) (u v : ℕ) :
    (edgeListGraph E).Adj u v ↔
      u ≠ v ∧ ∃ e ∈ E, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u) :=
  Iff.rfl

/-- Induced simple graph of `edgeListGraph E` on a finite vertex set `V : Finset ℕ`. -/
@[expose]
def edgeListFinGraph (V : Finset ℕ) (E : List MaxCut.WeightedEdge) : SimpleGraph V :=
  (edgeListGraph E).induce (V : Set ℕ)

/-- Adjacency characterization for `edgeListFinGraph`. -/
theorem edgeListFinGraph_adj_iff (V : Finset ℕ) (E : List MaxCut.WeightedEdge) (u v : V) :
    (edgeListFinGraph V E).Adj u v ↔ (edgeListGraph E).Adj u.1 v.1 :=
  Iff.rfl

/-- A `MaxCutInstance` is planar when the finite simple graph on its edge endpoints is topologically
planar. -/
def IsPlanarMaxCutInstance (y : MaxCutInstance) : Prop :=
  (edgeListFinGraph (MaxCut.endpoints y.edges).toFinset y.edges).IsTopologicallyPlanar

/-- Unfolding lemma for `IsPlanarMaxCutInstance`. -/
theorem isPlanarMaxCutInstance_iff (y : MaxCutInstance) :
    IsPlanarMaxCutInstance y ↔
      (edgeListFinGraph (MaxCut.endpoints y.edges).toFinset y.edges).IsTopologicallyPlanar :=
  Iff.rfl

/-- A `OnePlanarMaxCutInstance` is valid when its edges and listed crossings correspond to a genuine
`OnePlanarEmbedding` on a finite vertex set `V : Finset ℕ` containing all endpoints. -/
def IsValidOnePlanarInstance (x : OnePlanarMaxCutInstance) : Prop :=
  ∃ (V : Finset ℕ) (E : OnePlanarEmbedding (edgeListFinGraph V x.edges)),
    (∀ e ∈ x.edges, e.u ∈ V ∧ e.v ∈ V) ∧
    (∀ χ ∈ x.crossings, ∃ (hv : χ.v ∈ V) (hy : χ.y ∈ V) (hw : χ.w ∈ V) (hz : χ.z ∈ V),
      s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩)) ∈ E.crossings) ∧
    ∀ p ∈ E.crossings, ∃ χ ∈ x.crossings,
      ∃ (hv : χ.v ∈ V) (hy : χ.y ∈ V) (hw : χ.w ∈ V) (hz : χ.z ∈ V),
        p = s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩))

/-- Unfolding lemma for `IsValidOnePlanarInstance`. -/
theorem isValidOnePlanarInstance_iff (x : OnePlanarMaxCutInstance) :
    IsValidOnePlanarInstance x ↔
      ∃ (V : Finset ℕ) (E : OnePlanarEmbedding (edgeListFinGraph V x.edges)),
        (∀ e ∈ x.edges, e.u ∈ V ∧ e.v ∈ V) ∧
        (∀ χ ∈ x.crossings, ∃ (hv : χ.v ∈ V) (hy : χ.y ∈ V) (hw : χ.w ∈ V) (hz : χ.z ∈ V),
          s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩)) ∈ E.crossings) ∧
        ∀ p ∈ E.crossings, ∃ χ ∈ x.crossings,
          ∃ (hv : χ.v ∈ V) (hy : χ.y ∈ V) (hw : χ.w ∈ V) (hz : χ.z ∈ V),
            p = s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩)) :=
  Iff.rfl

/-- Promise problem for planar weighted Max-Cut on binary-encoded `MaxCutInstance`s. -/
def PlanarMaxCutPromise : PromiseProblem MaxCutInstance where
  yes := {y | IsPlanarMaxCutInstance y ∧ y ∈ MaxCut}
  no := {y | IsPlanarMaxCutInstance y ∧ y ∉ MaxCut}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2

/-- Membership characterization for yes-instances of `PlanarMaxCutPromise`. -/
theorem mem_planarMaxCutPromise_yes {y : MaxCutInstance} :
    y ∈ PlanarMaxCutPromise.yes ↔ IsPlanarMaxCutInstance y ∧ y ∈ MaxCut := by
  rfl

/-- Membership characterization for no-instances of `PlanarMaxCutPromise`. -/
theorem mem_planarMaxCutPromise_no {y : MaxCutInstance} :
    y ∈ PlanarMaxCutPromise.no ↔ IsPlanarMaxCutInstance y ∧ y ∉ MaxCut := by
  rfl

/-- Promise problem for embedded `1`-planar weighted Max-Cut on binary-encoded
`OnePlanarMaxCutInstance`s. -/
def OnePlanarMaxCutPromise : PromiseProblem OnePlanarMaxCutInstance where
  yes := {x | IsValidOnePlanarInstance x ∧ x.toMaxCutInstance ∈ MaxCut}
  no := {x | IsValidOnePlanarInstance x ∧ x.toMaxCutInstance ∉ MaxCut}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2

/-- Membership characterization for yes-instances of `OnePlanarMaxCutPromise`. -/
theorem mem_onePlanarMaxCutPromise_yes {x : OnePlanarMaxCutInstance} :
    x ∈ OnePlanarMaxCutPromise.yes ↔
      IsValidOnePlanarInstance x ∧ x.toMaxCutInstance ∈ MaxCut := by
  rfl

/-- Membership characterization for no-instances of `OnePlanarMaxCutPromise`. -/
theorem mem_onePlanarMaxCutPromise_no {x : OnePlanarMaxCutInstance} :
    x ∈ OnePlanarMaxCutPromise.no ↔
      IsValidOnePlanarInstance x ∧ x.toMaxCutInstance ∉ MaxCut := by
  rfl

/-! ### 1. Computable 3-Way Branching Operations -/

/-- Relabel vertex `b` to `a` in every weighted edge (multigraph contraction `G / ab`). -/
@[expose]
def contractEdgeList (E : List MaxCut.WeightedEdge) (a b : ℕ) : List MaxCut.WeightedEdge :=
  E.map fun e ↦ ⟨if e.u == b then a else e.u, if e.v == b then a else e.v, e.weight⟩

/-- Delete all weighted edges between `w` and `z` (edge removal `G - e_{wz}`). -/
@[expose]
def deleteEdgeList (E : List MaxCut.WeightedEdge) (w z : ℕ) : List MaxCut.WeightedEdge :=
  E.filter fun e ↦ !((e.u == w && e.v == z) || (e.u == z && e.v == w))

/-- Boolean adjacency test on `E : List MaxCut.WeightedEdge`. -/
@[expose]
def hasEdgeBool (E : List MaxCut.WeightedEdge) (u v : ℕ) : Bool :=
  u != v && E.any fun e ↦ (e.u == u && e.v == v) || (e.u == v && e.v == u)

/-- Boolean test for whether edge `{u, v}` is incident to `b` and its other endpoint `t ≠ a` is
already adjacent to `a` in `E` (matching `edgeHasParallelConflict`). -/
@[expose]
def edgeConflictBool (E : List MaxCut.WeightedEdge) (a b u v : ℕ) : Bool :=
  (u == b && v != a && hasEdgeBool E v a) || (v == b && u != a && hasEdgeBool E u a)

/-- Boolean survival predicate for a crossing under contracting `b` into `a` (matching
`survivingCrossings`). -/
@[expose]
def crossingSurvivesBool (E : List MaxCut.WeightedEdge) (a b : ℕ) (χ : RawCrossing) : Bool :=
  let hasA := χ.v == a || χ.y == a || χ.w == a || χ.z == a
  let hasB := χ.v == b || χ.y == b || χ.w == b || χ.z == b
  !(hasA && hasB) && !edgeConflictBool E a b χ.v χ.y && !edgeConflictBool E a b χ.w χ.z

/-- Relabel vertex `b` to `a` in a `RawCrossing`. -/
@[expose]
def relabelCrossing (a b : ℕ) (χ : RawCrossing) : RawCrossing :=
  ⟨if χ.v == b then a else χ.v, if χ.y == b then a else χ.y,
   if χ.w == b then a else χ.w, if χ.z == b then a else χ.z⟩

/-- Update a crossing list after contracting `b` into `a` (matching `updateCrossings`). -/
@[expose]
def updateCrossingsList (E : List MaxCut.WeightedEdge) (X : List RawCrossing) (a b : ℕ) :
    List RawCrossing :=
  (X.filter (crossingSurvivesBool E a b)).map (relabelCrossing a b)

/-- Boolean test for whether two pairs denote the same unordered edge. -/
@[expose]
def sameUnorderedEdge (u₁ v₁ u₂ v₂ : ℕ) : Bool :=
  (u₁ == u₂ && v₁ == v₂) || (u₁ == v₂ && v₁ == u₂)

/-- Boolean equality test for two `RawCrossing`s as unordered crossing pairs. -/
@[expose]
def sameCrossingBool (χ₁ χ₂ : RawCrossing) : Bool :=
  (sameUnorderedEdge χ₁.v χ₁.y χ₂.v χ₂.y && sameUnorderedEdge χ₁.w χ₁.z χ₂.w χ₂.z) ||
    (sameUnorderedEdge χ₁.v χ₁.y χ₂.w χ₂.z && sameUnorderedEdge χ₁.w χ₁.z χ₂.v χ₂.y)

/-- Search-tree state `(valid, edges, crossings)` along a root-to-leaf path. -/
abbrev BranchState : Type := Bool × (List MaxCut.WeightedEdge × List RawCrossing)

/-- Framed binary encoding of `BranchState`. -/
abbrev encBranchState : BranchState ↪ List Bool :=
  encPair encBool (encPair (encList MaxCut.encWeightedEdge) (encList encRawCrossing))

/-- One step along the `3`-way branching tree using a `2`-bit branch selector `(b₀, b₁)`:
`(false, false)` contracts `(w, y)`, `(false, true)` contracts `(y, z)`, `(true, false)` deletes
`e_{wz}`, and `(true, true)` marks the fourth unused code invalid. -/
@[expose]
def branchStep (st : BranchState) (choice : Bool × Bool) : BranchState :=
  match st.2.2 with
  | [] => st
  | χ :: rest =>
      if !choice.1 && !choice.2 then
        (st.1, (contractEdgeList st.2.1 χ.w χ.y, updateCrossingsList st.2.1 rest χ.w χ.y))
      else if !choice.1 && choice.2 then
        (st.1, (contractEdgeList st.2.1 χ.y χ.z, updateCrossingsList st.2.1 rest χ.y χ.z))
      else if choice.1 && !choice.2 then
        (st.1, (deleteEdgeList st.2.1 χ.w χ.z, rest.filter fun c ↦ !sameCrossingBool c χ))
      else
        (false, (st.2.1, rest))

/-- Extract the `k` `2`-bit branch selectors from a path index `r < 2 ^ (2 * k)`. -/
@[expose]
def branchChoices (k r : ℕ) : List (Bool × Bool) :=
  (List.range k).map fun j ↦ (r.testBit (2 * j), r.testBit (2 * j + 1))

/-- Leaf `(valid, MaxCutInstance)` reached by following path `r` of length `x.crossings.length`. -/
@[expose]
def branchLeaf (x : OnePlanarMaxCutInstance) (r : ℕ) : Bool × MaxCutInstance :=
  let fin := (branchChoices x.crossings.length r).foldl branchStep (true, (x.edges, x.crossings))
  (fin.1, ⟨fin.2.1, x.bound⟩)

/-- Explicit `List.map` form of `contractEdgeList`. -/
theorem contractEdgeList_eq_map (E : List MaxCut.WeightedEdge) (a b : ℕ) :
    contractEdgeList E a b =
      E.map fun e ↦ ⟨if e.u == b then a else e.u, if e.v == b then a else e.v, e.weight⟩ :=
  rfl

/-- Contracting a vertex preserves the length of the edge list. -/
theorem length_contractEdgeList (E : List MaxCut.WeightedEdge) (a b : ℕ) :
    (contractEdgeList E a b).length = E.length :=
  List.length_map _

/-- Explicit `List.filter` form of `deleteEdgeList`. -/
theorem deleteEdgeList_eq_filter (E : List MaxCut.WeightedEdge) (w z : ℕ) :
    deleteEdgeList E w z =
      E.filter fun e ↦ !((e.u == w && e.v == z) || (e.u == z && e.v == w)) :=
  rfl

/-- Boolean expansion of `hasEdgeBool`. -/
theorem hasEdgeBool_eq_and (E : List MaxCut.WeightedEdge) (u v : ℕ) :
    hasEdgeBool E u v =
      (u != v && E.any fun e ↦ (e.u == u && e.v == v) || (e.u == v && e.v == u)) :=
  rfl

/-- Boolean expansion of `edgeConflictBool`. -/
theorem edgeConflictBool_eq_or (E : List MaxCut.WeightedEdge) (a b u v : ℕ) :
    edgeConflictBool E a b u v =
      ((u == b && v != a && hasEdgeBool E v a) || (v == b && u != a && hasEdgeBool E u a)) :=
  rfl

/-- Boolean expansion of `crossingSurvivesBool`. -/
theorem crossingSurvivesBool_eq_and (E : List MaxCut.WeightedEdge) (a b : ℕ) (χ : RawCrossing) :
    crossingSurvivesBool E a b χ =
      (!((χ.v == a || χ.y == a || χ.w == a || χ.z == a) &&
          (χ.v == b || χ.y == b || χ.w == b || χ.z == b)) &&
        !edgeConflictBool E a b χ.v χ.y && !edgeConflictBool E a b χ.w χ.z) :=
  rfl

/-- Constructor form of `relabelCrossing`. -/
theorem relabelCrossing_eq_mk (a b : ℕ) (χ : RawCrossing) :
    relabelCrossing a b χ =
      ⟨if χ.v == b then a else χ.v, if χ.y == b then a else χ.y,
       if χ.w == b then a else χ.w, if χ.z == b then a else χ.z⟩ :=
  rfl

/-- First endpoint of `relabelCrossing a b χ`. -/
theorem relabelCrossing_v (a b : ℕ) (χ : RawCrossing) :
    (relabelCrossing a b χ).v = if χ.v == b then a else χ.v := rfl

/-- Second endpoint of `relabelCrossing a b χ`. -/
theorem relabelCrossing_y (a b : ℕ) (χ : RawCrossing) :
    (relabelCrossing a b χ).y = if χ.y == b then a else χ.y := rfl

/-- Third endpoint of `relabelCrossing a b χ`. -/
theorem relabelCrossing_w (a b : ℕ) (χ : RawCrossing) :
    (relabelCrossing a b χ).w = if χ.w == b then a else χ.w := rfl

/-- Fourth endpoint of `relabelCrossing a b χ`. -/
theorem relabelCrossing_z (a b : ℕ) (χ : RawCrossing) :
    (relabelCrossing a b χ).z = if χ.z == b then a else χ.z := rfl

/-- Explicit filter-map form of `updateCrossingsList`. -/
theorem updateCrossingsList_eq_map_filter (E : List MaxCut.WeightedEdge) (X : List RawCrossing)
    (a b : ℕ) :
    updateCrossingsList E X a b =
      (X.filter (crossingSurvivesBool E a b)).map (relabelCrossing a b) :=
  rfl

/-- Updating crossings after a contraction never increases the list length. -/
theorem length_updateCrossingsList_le (E : List MaxCut.WeightedEdge) (X : List RawCrossing)
    (a b : ℕ) : (updateCrossingsList E X a b).length ≤ X.length := by
  rw [updateCrossingsList_eq_map_filter, List.length_map]
  exact List.length_filter_le _ _

/-- Boolean expansion of `sameUnorderedEdge`. -/
theorem sameUnorderedEdge_eq_or (u₁ v₁ u₂ v₂ : ℕ) :
    sameUnorderedEdge u₁ v₁ u₂ v₂ = ((u₁ == u₂ && v₁ == v₂) || (u₁ == v₂ && v₁ == u₂)) :=
  rfl

/-- Boolean expansion of `sameCrossingBool`. -/
theorem sameCrossingBool_eq_or (χ₁ χ₂ : RawCrossing) :
    sameCrossingBool χ₁ χ₂ =
      ((sameUnorderedEdge χ₁.v χ₁.y χ₂.v χ₂.y && sameUnorderedEdge χ₁.w χ₁.z χ₂.w χ₂.z) ||
        (sameUnorderedEdge χ₁.v χ₁.y χ₂.w χ₂.z && sameUnorderedEdge χ₁.w χ₁.z χ₂.v χ₂.y)) :=
  rfl

/-- Encoded length bound for `BranchState` in terms of its edge and crossing lists. -/
theorem length_encBranchState_le (st : BranchState) :
    (encBranchState st).length ≤
      2 * (encList MaxCut.encWeightedEdge st.2.1).length +
        (encList encRawCrossing st.2.2).length + 6 := by
  simp only [encBranchState, length_encPair, encBool_apply, List.length_singleton]
  omega

/-- `branchStep` leaves a state with no remaining crossings unchanged. -/
theorem branchStep_nil (ok : Bool) (E : List MaxCut.WeightedEdge) (c : Bool × Bool) :
    branchStep (ok, (E, [])) c = (ok, (E, [])) := rfl

/-- `branchStep` on a nonempty crossing list. -/
theorem branchStep_cons (ok : Bool) (E : List MaxCut.WeightedEdge) (χ : RawCrossing)
    (rest : List RawCrossing) (c : Bool × Bool) :
    branchStep (ok, (E, χ :: rest)) c =
      if !c.1 && !c.2 then
        (ok, (contractEdgeList E χ.w χ.y, updateCrossingsList E rest χ.w χ.y))
      else if !c.1 && c.2 then
        (ok, (contractEdgeList E χ.y χ.z, updateCrossingsList E rest χ.y χ.z))
      else if c.1 && !c.2 then
        (ok, (deleteEdgeList E χ.w χ.z, rest.filter fun c' ↦ !sameCrossingBool c' χ))
      else
        (false, (E, rest)) :=
  rfl

/-- Explicit `List.map` form of `branchChoices`. -/
theorem branchChoices_eq_map (k r : ℕ) :
    branchChoices k r = (List.range k).map fun j ↦ (r.testBit (2 * j), r.testBit (2 * j + 1)) :=
  rfl

/-! ### 2. Cut-Weight Equivalence for `branchLeaf` -/

private theorem cutWeight_contractEdgeList (E : List MaxCut.WeightedEdge) (a b : ℕ)
    (side : ℕ → Bool) :
    MaxCut.cutWeight (contractEdgeList E a b) side =
      MaxCut.cutWeight E (fun v ↦ if v == b then side a else side v) := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    unfold contractEdgeList MaxCut.cutWeight MaxCut.crosses at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    have hcr : (side (if e.u == b then a else e.u) != side (if e.v == b then a else e.v)) =
        ((if e.u == b then side a else side e.u) != (if e.v == b then side a else side e.v)) := by
      cases hu : (e.u == b) <;> cases hv : (e.v == b) <;> rfl
    rw [hcr]
    cases (if e.u == b then side a else side e.u) != (if e.v == b then side a else side e.v)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]

private theorem cutWeight_deleteEdgeList_le (E : List MaxCut.WeightedEdge) (w z : ℕ)
    (side : ℕ → Bool) :
    MaxCut.cutWeight (deleteEdgeList E w z) side ≤ MaxCut.cutWeight E side := by
  induction E with
  | nil => exact le_rfl
  | cons e es ih =>
    unfold deleteEdgeList MaxCut.cutWeight MaxCut.crosses at ih ⊢
    simp only [List.filter_cons]
    cases hkeep : (!((e.u == w && e.v == z) || (e.u == z && e.v == w)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases side e.u != side e.v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [↓reduceIte, List.filter_cons]
      cases side e.u != side e.v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

private theorem cutWeight_deleteEdgeList_eq_of_same (E : List MaxCut.WeightedEdge) {w z : ℕ}
    {side : ℕ → Bool} (h : side w = side z) :
    MaxCut.cutWeight (deleteEdgeList E w z) side = MaxCut.cutWeight E side := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    unfold deleteEdgeList MaxCut.cutWeight MaxCut.crosses at ih ⊢
    simp only [List.filter_cons]
    cases hkeep : (!((e.u == w && e.v == z) || (e.u == z && e.v == w)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsame : side e.u = side e.v := by
        simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkeep
        rcases hkeep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm
      simp only [hsame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [↓reduceIte, List.filter_cons]
      cases side e.u != side e.v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; rw [ih]

private theorem cutWeight_of_branchStep_valid {st : BranchState} {choice : Bool × Bool}
    {bound : ℕ} (hval : (branchStep st choice).1 = true)
    (hmem : (⟨(branchStep st choice).2.1, bound⟩ : MaxCutInstance) ∈ MaxCut) :
    st.1 = true ∧ (⟨st.2.1, bound⟩ : MaxCutInstance) ∈ MaxCut := by
  rcases st with ⟨ok, E, X⟩
  cases X with
  | nil => exact ⟨hval, hmem⟩
  | cons χ rest =>
    rcases choice with ⟨b0, b1⟩
    cases b0 <;> cases b1
    · simp only [branchStep, Bool.not_false, Bool.and_self, ↓reduceIte] at hval hmem
      refine ⟨hval, ?_⟩
      obtain ⟨S, hS⟩ := hmem
      refine ⟨if χ.w ∈ S then insert χ.y S else S.erase χ.y, ?_⟩
      rw [cutWeight_contractEdgeList] at hS
      refine hS.trans_eq (MaxCut.cutWeight_congr fun u _ ↦ ?_)
      by_cases hu : u = χ.y
      · subst hu; split_ifs <;> simp_all
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [hu]
    · simp only [branchStep, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte] at hval hmem
      refine ⟨hval, ?_⟩
      obtain ⟨S, hS⟩ := hmem
      refine ⟨if χ.y ∈ S then insert χ.z S else S.erase χ.z, ?_⟩
      rw [cutWeight_contractEdgeList] at hS
      refine hS.trans_eq (MaxCut.cutWeight_congr fun u _ ↦ ?_)
      by_cases hu : u = χ.z
      · subst hu; split_ifs <;> simp_all
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [hu]
    · simp only [branchStep, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte] at hval hmem
      refine ⟨hval, ?_⟩
      obtain ⟨S, hS⟩ := hmem
      exact ⟨S, hS.trans (cutWeight_deleteEdgeList_le E χ.w χ.z _)⟩
    · simp only [branchStep, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at hval

private theorem exists_branchStep_of_cut {ok : Bool} (hok : ok = true)
    (E : List MaxCut.WeightedEdge) (X : List RawCrossing) (S : Finset ℕ) :
    ∃ choice : Bool × Bool,
      (branchStep (ok, (E, X)) choice).1 = true ∧
      MaxCut.cutWeight E (fun v ↦ decide (v ∈ S)) ≤
        MaxCut.cutWeight (branchStep (ok, (E, X)) choice).2.1 (fun v ↦ decide (v ∈ S)) := by
  cases X with
  | nil => exact ⟨(false, false), hok, le_rfl⟩
  | cons χ rest =>
    by_cases hwy : χ.w ∈ S ↔ χ.y ∈ S
    · refine ⟨(false, false), ?_, ?_⟩
      · simp [branchStep, hok]
      · simp only [branchStep, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [cutWeight_contractEdgeList]
        exact le_of_eq (MaxCut.cutWeight_congr fun u _ ↦ by
          by_cases hu : u = χ.y
          · subst hu; simp [hwy]
          · simp [hu])
    · by_cases hyz : χ.y ∈ S ↔ χ.z ∈ S
      · refine ⟨(false, true), ?_, ?_⟩
        · simp [branchStep, hok]
        · simp only [branchStep, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte]
          rw [cutWeight_contractEdgeList]
          exact le_of_eq (MaxCut.cutWeight_congr fun u _ ↦ by
            by_cases hu : u = χ.z
            · subst hu; simp [hyz]
            · simp [hu])
      · have hwz : decide (χ.w ∈ S) = decide (χ.z ∈ S) := by
          have : χ.w ∈ S ↔ χ.z ∈ S := by tauto
          simp [this]
        refine ⟨(true, false), ?_, ?_⟩
        · simp [branchStep, hok]
        · simp only [branchStep, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte]
          rw [cutWeight_deleteEdgeList_eq_of_same E hwz]

private theorem exists_foldl_branchStep_of_cut (E : List MaxCut.WeightedEdge) (X : List RawCrossing)
    (S : Finset ℕ) (m : ℕ) :
    ∃ cs : List (Bool × Bool), cs.length = m ∧
      (cs.foldl branchStep (true, (E, X))).1 = true ∧
      MaxCut.cutWeight E (fun v ↦ decide (v ∈ S)) ≤
        MaxCut.cutWeight (cs.foldl branchStep (true, (E, X))).2.1 (fun v ↦ decide (v ∈ S)) := by
  induction m with
  | zero => exact ⟨[], rfl, rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨cs, hlen, hok, hwt⟩ := ih
    set st := cs.foldl branchStep (true, (E, X))
    obtain ⟨c, hok', hwt'⟩ := exists_branchStep_of_cut hok st.2.1 st.2.2 S
    refine ⟨cs ++ [c], by simp [hlen], ?_, ?_⟩
    · simpa [List.foldl_append, st] using hok'
    · simpa [List.foldl_append, st] using hwt.trans hwt'

private theorem encode_branchChoices_exists (cs : List (Bool × Bool)) :
    ∃ r < 2 ^ (2 * cs.length), branchChoices cs.length r = cs := by
  have hbits_get : ∀ (ds : List (Bool × Bool)) (j : ℕ) (hj : j < ds.length),
      (ds.flatMap fun p ↦ [p.1, p.2]).getD (2 * j) false = ds[j].1 ∧
      (ds.flatMap fun p ↦ [p.1, p.2]).getD (2 * j + 1) false = ds[j].2 := by
    intro ds
    induction ds with
    | nil => intro j hj; simp only [List.length_nil] at hj; omega
    | cons p ps ih =>
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have hlt : j < ps.length := Nat.lt_of_succ_lt_succ hj
        have h := ih j hlt
        simpa [Nat.mul_succ, Nat.add_assoc] using h
  let bits : List Bool := cs.flatMap fun p ↦ [p.1, p.2]
  have hbits_len : bits.length = 2 * cs.length := by
    induction cs with
    | nil => rfl
    | cons p ps ih =>
      simp only [bits, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        at ih ⊢
      omega
  let r : ℕ := (BitVec.ofBoolListLE bits).toNat
  refine ⟨r, (BitVec.isLt _).trans_eq (by simp [hbits_len]), ?_⟩
  apply List.ext_getElem (by simp [branchChoices])
  intro j hj₁ hj₂
  simp only [branchChoices, List.getElem_map, List.getElem_range]
  have h1 : r.testBit (2 * j) = bits.getD (2 * j) false := by
    simp only [r, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  have h2 : r.testBit (2 * j + 1) = bits.getD (2 * j + 1) false := by
    simp only [r, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [h1, h2]
  exact Prod.ext (hbits_get cs j hj₂).1 (hbits_get cs j hj₂).2

/-- **Unconditional cut-existence equivalence for `branchLeaf`**:
for every `x : OnePlanarMaxCutInstance`, `x.toMaxCutInstance ∈ MaxCut` if and only if some path
`r < 2 ^ (2 * x.crossings.length)` produces a valid leaf whose `MaxCutInstance` belongs to
`MaxCut`. -/
theorem mem_MaxCut_iff_exists_branchLeaf (x : OnePlanarMaxCutInstance) :
    x.toMaxCutInstance ∈ MaxCut ↔
      ∃ r < 2 ^ (2 * x.crossings.length),
        (branchLeaf x r).1 = true ∧ (branchLeaf x r).2 ∈ MaxCut := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨cs, hlen, hok, hwt⟩ :=
      exists_foldl_branchStep_of_cut x.edges x.crossings S x.crossings.length
    obtain ⟨r, hr, hcs⟩ := encode_branchChoices_exists cs
    rw [hlen] at hr hcs
    refine ⟨r, hr, ?_, ?_⟩
    · simpa [branchLeaf, hcs] using hok
    · refine ⟨S, ?_⟩
      dsimp only [OnePlanarMaxCutInstance.toMaxCutInstance] at hS
      simpa [branchLeaf, hcs] using hS.trans hwt
  · rintro ⟨r, _, hok, hmem⟩
    have hback : ∀ (cs : List (Bool × Bool)) (st : BranchState),
        (cs.foldl branchStep st).1 = true →
        (⟨(cs.foldl branchStep st).2.1, x.bound⟩ : MaxCutInstance) ∈ MaxCut →
        st.1 = true ∧ (⟨st.2.1, x.bound⟩ : MaxCutInstance) ∈ MaxCut := by
      intro cs
      induction cs with
      | nil => intro st h1 h2; exact ⟨h1, h2⟩
      | cons c cs ih =>
        intro st h1 h2
        obtain ⟨h1', h2'⟩ := ih (branchStep st c) h1 h2
        exact cutWeight_of_branchStep_valid h1' h2'
    exact (hback (branchChoices x.crossings.length r) (true, (x.edges, x.crossings)) hok hmem).2

/-! ### 3. Planarity of Every Valid Leaf via Lemma 1 -/

private theorem length_crossings_branchStep_le {ok : Bool} {E : List MaxCut.WeightedEdge}
    {χ : RawCrossing} {rest : List RawCrossing} (choice : Bool × Bool) :
    (branchStep (ok, (E, χ :: rest)) choice).2.2.length ≤ rest.length := by
  rcases choice with ⟨b0, b1⟩
  cases b0 <;> cases b1 <;>
    simp [branchStep, updateCrossingsList, List.length_filter_le]

private theorem crossings_nil_after_foldl (cs : List (Bool × Bool)) (st : BranchState)
    (hlen : st.2.2.length ≤ cs.length) :
    (cs.foldl branchStep st).2.2 = [] := by
  induction cs generalizing st with
  | nil => exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  | cons c cs ih =>
    apply ih (branchStep st c)
    rcases st with ⟨ok, E, X⟩
    cases X with
    | nil => simp [branchStep]
    | cons χ rest =>
      have h1 := length_crossings_branchStep_le (ok := ok) (E := E) (χ := χ) (rest := rest) c
      simp only [List.length_cons] at hlen
      omega

private theorem hasEdgeBool_iff {V : Finset ℕ} {E : List MaxCut.WeightedEdge}
    {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    hasEdgeBool E u v = true ↔ (edgeListFinGraph V E).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [hasEdgeBool, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, edgeListFinGraph, SimpleGraph.induce_adj, edgeListGraph, ne_eq]

private theorem edgeConflictBool_iff {V : Finset ℕ} {E : List MaxCut.WeightedEdge}
    {a b u v : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hu : u ∈ V) (hv : v ∈ V) :
    edgeConflictBool E a b u v = true ↔
      ∃ t : V, s((⟨u, hu⟩ : V), ⟨v, hv⟩) = s(t, ⟨b, hb⟩) ∧
        t ≠ ⟨a, ha⟩ ∧ (edgeListFinGraph V E).Adj t ⟨a, ha⟩ := by
  simp only [edgeConflictBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    hasEdgeBool_iff hv ha, hasEdgeBool_iff hu ha]
  constructor
  · rintro (⟨⟨rfl, hva⟩, hadj⟩ | ⟨⟨rfl, hua⟩, hadj⟩)
    · exact ⟨⟨v, hv⟩, Sym2.eq_swap, fun h ↦ hva (congrArg Subtype.val h), hadj⟩
    · exact ⟨⟨u, hu⟩, rfl, fun h ↦ hua (congrArg Subtype.val h), hadj⟩
  · rintro ⟨⟨t, ht⟩, heq, hta, hadj⟩
    rcases Sym2.eq_iff.mp heq with ⟨hut, hvb⟩ | ⟨hub, hvt⟩
    · have h1 : u = t := congrArg Subtype.val hut
      have h2 : v = b := congrArg Subtype.val hvb
      subst h1; subst h2
      exact Or.inr ⟨⟨rfl, fun h ↦ hta (Subtype.ext h)⟩, hadj⟩
    · have h1 : u = b := congrArg Subtype.val hub
      have h2 : v = t := congrArg Subtype.val hvt
      subst h1; subst h2
      exact Or.inl ⟨⟨rfl, fun h ↦ hta (Subtype.ext h)⟩, hadj⟩

private theorem sameCrossingBool_iff {V : Finset ℕ} {χ₁ χ₂ : RawCrossing}
    (hv₁ : χ₁.v ∈ V) (hy₁ : χ₁.y ∈ V) (hw₁ : χ₁.w ∈ V) (hz₁ : χ₁.z ∈ V)
    (hv₂ : χ₂.v ∈ V) (hy₂ : χ₂.y ∈ V) (hw₂ : χ₂.w ∈ V) (hz₂ : χ₂.z ∈ V) :
    sameCrossingBool χ₁ χ₂ = true ↔
      s(s((⟨χ₁.v, hv₁⟩ : V), ⟨χ₁.y, hy₁⟩), s(⟨χ₁.w, hw₁⟩, ⟨χ₁.z, hz₁⟩)) =
        s(s((⟨χ₂.v, hv₂⟩ : V), ⟨χ₂.y, hy₂⟩), s(⟨χ₂.w, hw₂⟩, ⟨χ₂.z, hz₂⟩)) := by
  simp only [sameCrossingBool, sameUnorderedEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Sym2.eq_iff, Subtype.mk.injEq]

private theorem isValidOnePlanarInstance_contract {E : List MaxCut.WeightedEdge}
    {χ₀ : RawCrossing} {rest : List RawCrossing} {b : ℕ}
    (hvalid : IsValidOnePlanarInstance ⟨E, χ₀ :: rest, b⟩)
    {a a' c c' : ℕ}
    (hpair : s(s(a, a'), s(c, c')) = s(s(χ₀.v, χ₀.y), s(χ₀.w, χ₀.z))) :
    IsValidOnePlanarInstance ⟨contractEdgeList E a c, updateCrossingsList E rest a c, b⟩ := by
  classical
  obtain ⟨V, Eemb, hEV, hto, hfrom⟩ := hvalid
  obtain ⟨hv₀, hy₀, hw₀, hz₀, hχ₀_mem⟩ := hto χ₀ (by simp)
  have hmem_ac : a ∈ V ∧ a' ∈ V ∧ c ∈ V ∧ c' ∈ V := by
    rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨ha, ha', hc, hc'⟩ := hmem_ac
  have heq_χ₀ : s(s((⟨a, ha⟩ : V), ⟨a', ha'⟩), s(⟨c, hc⟩, ⟨c', hc'⟩)) =
      s(s(⟨χ₀.v, hv₀⟩, ⟨χ₀.y, hy₀⟩), s(⟨χ₀.w, hw₀⟩, ⟨χ₀.z, hz₀⟩)) := by
    rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Sym2.eq_swap]
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Sym2.eq_swap]
  have hχ₀_ac : s(s((⟨a, ha⟩ : V), ⟨a', ha'⟩), s(⟨c, hc⟩, ⟨c', hc'⟩)) ∈ Eemb.crossings :=
    heq_χ₀ ▸ hχ₀_mem
  let ce := contractEmbedding Eemb hχ₀_ac
  have hac_ne : a ≠ c := fun h ↦ ce.1 (Subtype.ext h)
  obtain ⟨E₁, hE₁⟩ := ce.2
  let V' : Finset ℕ := V.erase c
  have haV' : a ∈ V' := Finset.mem_erase.mpr ⟨hac_ne, ha⟩
  let eqv : ContractVert V ⟨c, hc⟩ ≃ V' :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
        fun h ↦ (Finset.ne_of_mem_erase y.2) (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmap_val : ∀ u : V, (eqv (contractMap ⟨a, ha⟩ ⟨c, hc⟩ ce.1 u)).1 =
      if u.1 == c then a else u.1 := by
    intro ⟨u, hu⟩
    by_cases huc : u = c
    · subst huc
      rw [contractMap_right]
      simp [eqv, contractedNode_val]
    · have hne : (⟨u, hu⟩ : V) ≠ ⟨c, hc⟩ := fun h ↦ huc (congrArg Subtype.val h)
      rw [contractMap_of_ne ce.1 hne]
      simp [eqv, huc]
  let hiso : contractSimpleGraph (edgeListFinGraph V E) ⟨a, ha⟩ ⟨c, hc⟩ ce.1 ≃g
      edgeListFinGraph V' (contractEdgeList E a c) :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro x y
        rw [contractSimpleGraph_adj_iff]
        simp only [edgeListFinGraph, SimpleGraph.induce_adj, edgeListGraph, ne_eq,
          contractEdgeList, List.mem_map]
        constructor
        · rintro ⟨hne, e', ⟨e, he, rfl⟩, hpair_e⟩
          have hxy : x ≠ y := fun h ↦ hne (congrArg (fun t ↦ (eqv t).1) h)
          obtain ⟨huV, hvV⟩ := hEV e he
          have hene : e.u ≠ e.v := by
            intro heq; rw [heq] at hpair_e
            rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne (h1.symm.trans h2)
            · exact hne (h2.symm.trans h1)
          have h1 : (eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨e.u, huV⟩)).1 =
              if e.u == c then a else e.u := hmap_val ⟨e.u, huV⟩
          have h2 : (eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨e.v, hvV⟩)).1 =
              if e.v == c then a else e.v := hmap_val ⟨e.v, hvV⟩
          rcases hpair_e with ⟨hu_x, hv_y⟩ | ⟨hu_y, hv_x⟩
          · refine ⟨hxy, ⟨e.u, huV⟩, ⟨e.v, hvV⟩, ⟨hene, e, he, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
            · exact eqv.injective (Subtype.ext (h1.trans hu_x))
            · exact eqv.injective (Subtype.ext (h2.trans hv_y))
          · refine ⟨hxy, ⟨e.v, hvV⟩, ⟨e.u, huV⟩, ⟨hene.symm, e, he, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
            · exact eqv.injective (Subtype.ext (h2.trans hv_x))
            · exact eqv.injective (Subtype.ext (h1.trans hu_y))
        · rintro ⟨hxy, u, v, ⟨_, e, he, huv⟩, rfl, rfl⟩
          refine ⟨fun h ↦ hxy (eqv.injective (Subtype.ext h)), ?_⟩
          refine ⟨⟨if e.u == c then a else e.u, if e.v == c then a else e.v, e.weight⟩,
            ⟨e, he, rfl⟩, ?_⟩
          rcases huv with ⟨hu_e, hv_e⟩ | ⟨hu_e, hv_e⟩
          · left
            rw [hmap_val u, hmap_val v, hu_e, hv_e]
            exact ⟨rfl, rfl⟩
          · right
            rw [hmap_val u, hmap_val v, hu_e, hv_e]
            exact ⟨rfl, rfl⟩ }
  let X' : Finset (Sym2 (Sym2 V')) := E₁.crossings.image (Sym2.map (Sym2.map eqv))
  have hinj_eqv : Function.Injective (Sym2.map (Sym2.map eqv)) :=
    Sym2.map.injective (Sym2.map.injective eqv.injective)
  have hiso_adj : ∀ x y : ContractVert V ⟨c, hc⟩,
      (edgeListFinGraph V' (contractEdgeList E a c)).Adj (eqv x) (eqv y) ↔
        (contractSimpleGraph (edgeListFinGraph V E) ⟨a, ha⟩ ⟨c, hc⟩ ce.1).Adj x y :=
    fun x y ↦ hiso.map_rel_iff'
  have hvalid' : IsOnePlanarCrossingSet (edgeListFinGraph V' (contractEdgeList E a c)) X' := by
    rw [isOnePlanarCrossingSet_iff]
    refine ⟨fun χ hχ ↦ ?_, fun χ₁ h₁ χ₂ h₂ e he₁ he₂ ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hχ
      obtain ⟨e₁, e₂, rfl, he₁, he₂, hdisj⟩ := isCrossingPair_iff.mp (E₁.valid.isCrossingPair hp)
      refine isCrossingPair_iff.mpr ⟨e₁.map eqv, e₂.map eqv, rfl, ?_, ?_, ?_⟩
      · induction e₁ using Sym2.ind with | _ x y =>
        change s(eqv x, eqv y) ∈ (edgeListFinGraph V' (contractEdgeList E a c)).edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact (hiso_adj x y).mpr he₁
      · induction e₂ using Sym2.ind with | _ x y =>
        change s(eqv x, eqv y) ∈ (edgeListFinGraph V' (contractEdgeList E a c)).edgeSet
        rw [SimpleGraph.mem_edgeSet]
        exact (hiso_adj x y).mpr he₂
      · rintro u ⟨hu₁, hu₂⟩
        obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hu₁
        obtain ⟨x₂, hx₂, hxEq⟩ := Sym2.mem_map.mp hu₂
        exact hdisj x₁ ⟨hx₁, eqv.injective hxEq ▸ hx₂⟩
    · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨e₁, hm₁, rfl⟩ := Sym2.mem_map.mp he₁
      obtain ⟨e₂, hm₂, heq⟩ := Sym2.mem_map.mp he₂
      have he12 : e₁ = e₂ := (Sym2.map.injective eqv.injective) heq.symm
      rw [E₁.valid.eq_of_mem hp₁ hp₂ hm₁ (he12 ▸ hm₂)]
  have hplan_iso : planarization (contractSimpleGraph (edgeListFinGraph V E) ⟨a, ha⟩ ⟨c, hc⟩ ce.1)
      E₁.crossings ≃g planarization (edgeListFinGraph V' (contractEdgeList E a c)) X' :=
    { toEquiv := Equiv.sumCongr eqv
        { toFun := fun p ↦ ⟨p.1.map (Sym2.map eqv), Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
          invFun := fun q ↦
            let h := Finset.mem_image.mp q.2
            ⟨h.choose, h.choose_spec.1⟩
          left_inv := fun p ↦ by
            dsimp only
            have h := (Finset.mem_image (s := E₁.crossings)
              (f := Sym2.map (Sym2.map eqv))).mp (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)
            exact Subtype.ext (hinj_eqv h.choose_spec.2)
          right_inv := fun q ↦ by
            dsimp only
            have h := Finset.mem_image.mp q.2
            exact Subtype.ext h.choose_spec.2 }
      map_rel_iff' := by
        intro x y
        cases x with
        | inl u₁ =>
          cases y with
          | inl u₂ =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl, planarization_adj_inl_inl]
            constructor
            · rintro ⟨hadj, hnot⟩
              refine ⟨(hiso_adj u₁ u₂).mp hadj, fun p hp hm ↦ ?_⟩
              exact hnot _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
                (Sym2.mem_map.mpr ⟨s(u₁, u₂), hm, rfl⟩)
            · rintro ⟨hadj, hnot⟩
              refine ⟨(hiso_adj u₁ u₂).mpr hadj, fun q hq hm ↦ ?_⟩
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              obtain ⟨e, hep, heq⟩ := Sym2.mem_map.mp hm
              have he : e = s(u₁, u₂) := (Sym2.map.injective eqv.injective) heq
              exact hnot p hp (he ▸ hep)
          | inr p₂ =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, planarization_adj_inl_inr]
            constructor
            · rintro ⟨e', he', hu'⟩
              obtain ⟨e, he, rfl⟩ := Sym2.mem_map.mp he'
              obtain ⟨x, hx, hxEq⟩ := Sym2.mem_map.mp hu'
              exact ⟨e, he, eqv.injective hxEq ▸ hx⟩
            · rintro ⟨e, he, hu⟩
              exact ⟨e.map eqv, Sym2.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨u₁, hu, rfl⟩⟩
        | inr p₁ =>
          cases y with
          | inl u₂ =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, planarization_adj_inr_inl]
            constructor
            · rintro ⟨e', he', hu'⟩
              obtain ⟨e, he, rfl⟩ := Sym2.mem_map.mp he'
              obtain ⟨x, hx, hxEq⟩ := Sym2.mem_map.mp hu'
              exact ⟨e, he, eqv.injective hxEq ▸ hx⟩
            · rintro ⟨e, he, hu⟩
              exact ⟨e.map eqv, Sym2.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨u₂, hu, rfl⟩⟩
          | inr _ => simp [planarization_adj_inr_inr] }
  let E' : OnePlanarEmbedding (edgeListFinGraph V' (contractEdgeList E a c)) :=
    ⟨X', hvalid', (SimpleGraph.Iso.isTopologicallyPlanar_iff hplan_iso).mp E₁.planar_planarization⟩
  have hsurv_iff : ∀ (χ : RawCrossing) (hv : χ.v ∈ V) (hy : χ.y ∈ V) (hw : χ.w ∈ V) (hz : χ.z ∈ V),
      let p : Sym2 (Sym2 V) := s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩))
      p ∈ Eemb.crossings →
      (crossingSurvivesBool E a c χ = true ↔
        p ∈ survivingCrossings (edgeListFinGraph V E) Eemb.crossings ⟨a, ha⟩ ⟨c, hc⟩) := by
    intro χ hv hy hw hz p hpE
    rw [mem_survivingCrossings_iff, hasParallelConflict_iff]
    have hmemV : ∀ t : V, t ∈ crossingVertices p ↔
        t.1 = χ.v ∨ t.1 = χ.y ∨ t.1 = χ.w ∨ t.1 = χ.z := fun ⟨t, ht⟩ ↦ by
      simp [p, mem_crossingVertices_iff, or_assoc]
    have hhasA : (χ.v == a || χ.y == a || χ.w == a || χ.z == a) = true ↔
        (⟨a, ha⟩ : V) ∈ crossingVertices p := by
      rw [hmemV ⟨a, ha⟩]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (((rfl | rfl) | rfl) | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hhasC : (χ.v == c || χ.y == c || χ.w == c || χ.z == c) = true ↔
        (⟨c, hc⟩ : V) ∈ crossingVertices p := by
      rw [hmemV ⟨c, hc⟩]
      simp only [Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (((rfl | rfl) | rfl) | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hconf : (edgeConflictBool E a c χ.v χ.y = true ∨ edgeConflictBool E a c χ.w χ.z = true) ↔
        ∃ t : V, s(t, ⟨c, hc⟩) ∈ p ∧ t ≠ ⟨a, ha⟩ ∧
          (edgeListFinGraph V E).Adj t ⟨a, ha⟩ := by
      rw [edgeConflictBool_iff ha hc hv hy, edgeConflictBool_iff ha hc hw hz]
      constructor
      · rintro (⟨t, heq, hta, hadj⟩ | ⟨t, heq, hta, hadj⟩)
        · exact ⟨t, heq ▸ Sym2.mem_mk_left _ _, hta, hadj⟩
        · exact ⟨t, heq ▸ Sym2.mem_mk_right _ _, hta, hadj⟩
      · rintro ⟨t, hmem, hta, hadj⟩
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · exact Or.inl ⟨t, h1.symm, hta, hadj⟩
        · exact Or.inr ⟨t, h2.symm, hta, hadj⟩
    simp only [crossingSurvivesBool, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Bool.and_eq_true, not_and, hpE, true_and]
    constructor
    · rintro ⟨⟨hnotac, hnc1⟩, hnc2⟩
      refine ⟨fun ha' hc' ↦ hnotac ((Bool.and_eq_true _ _).mpr ⟨hhasA.mpr ha', hhasC.mpr hc'⟩),
        fun hpar ↦ ?_⟩
      rcases hconf.mpr hpar with h1 | h2
      · exact hnc1 h1
      · exact hnc2 h2
    · rintro ⟨hnotac, hnopar⟩
      refine ⟨⟨fun hac ↦ ?_, fun h1 ↦ hnopar (hconf.mp (Or.inl h1))⟩,
        fun h2 ↦ hnopar (hconf.mp (Or.inr h2))⟩
      obtain ⟨ha', hc'⟩ := (Bool.and_eq_true _ _).mp hac
      exact hnotac (hhasA.mp ha') (hhasC.mp hc')
  have hE'_cross : E'.crossings = X' := rfl
  refine ⟨V', E', ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨hu, hv⟩ := hEV e₀ he₀
    constructor
    · dsimp only
      split_ifs with h
      · exact haV'
      · exact Finset.mem_erase.mpr ⟨by simpa using h, hu⟩
    · dsimp only
      split_ifs with h
      · exact haV'
      · exact Finset.mem_erase.mpr ⟨by simpa using h, hv⟩
  · intro χ' hχ'
    obtain ⟨χ, hχf, rfl⟩ := List.mem_map.mp hχ'
    obtain ⟨hχrest, hsurv⟩ := List.mem_filter.mp hχf
    obtain ⟨hv, hy, hw, hz, hpE⟩ := hto χ (List.mem_cons_of_mem χ₀ hχrest)
    have hpsurv := (hsurv_iff χ hv hy hw hz hpE).mp hsurv
    have hrel_mem : ∀ u (hu : u ∈ V), (if u == c then a else u) ∈ V' := fun u hu ↦ by
      split_ifs with h
      · exact haV'
      · exact Finset.mem_erase.mpr ⟨by simpa using h, hu⟩
    rw [hE'_cross]
    dsimp only [relabelCrossing]
    let p₀ : Sym2 (Sym2 V) := s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩))
    refine ⟨hrel_mem χ.v hv, hrel_mem χ.y hy, hrel_mem χ.w hw, hrel_mem χ.z hz, ?_⟩
    refine Finset.mem_image.mpr
      ⟨p₀.map (Sym2.map (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1)), ?_, ?_⟩
    · rw [hE₁]
      exact Finset.mem_image.mpr ⟨p₀, hpsurv, rfl⟩
    · change s(s(eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.v, hv⟩),
          eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.y, hy⟩)),
        s(eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.w, hw⟩),
          eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.z, hz⟩))) = _
      congr 1 <;> congr 1 <;> exact Subtype.ext (hmap_val _)
  · intro q hq
    rw [hE'_cross] at hq
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq
    rw [hE₁] at hp₁
    obtain ⟨p, hpsurv, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨hpE, hnotac, _⟩ := (mem_survivingCrossings_iff _ _ _ _).mp hpsurv
    obtain ⟨χ, hχlist, hv, hy, hw, hz, rfl⟩ := hfrom p hpE
    have hsurv := (hsurv_iff χ hv hy hw hz hpE).mpr hpsurv
    have hχrest : χ ∈ rest := by
      rcases List.mem_cons.mp hχlist with rfl | hrest
      · exfalso
        have hpa : (⟨a, ha⟩ : V) ∈ crossingVertices
            s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩)) := by
          rw [← heq_χ₀]
          exact mem_crossingVertices_iff.mpr ⟨s(⟨a, ha⟩, ⟨a', ha'⟩), Sym2.mem_mk_left _ _,
            Sym2.mem_mk_left _ _⟩
        have hpc : (⟨c, hc⟩ : V) ∈ crossingVertices
            s(s(⟨χ.v, hv⟩, ⟨χ.y, hy⟩), s(⟨χ.w, hw⟩, ⟨χ.z, hz⟩)) := by
          rw [← heq_χ₀]
          exact mem_crossingVertices_iff.mpr ⟨s(⟨c, hc⟩, ⟨c', hc'⟩), Sym2.mem_mk_right _ _,
            Sym2.mem_mk_left _ _⟩
        exact hnotac ⟨hpa, hpc⟩
      · exact hrest
    have hrel_mem : ∀ u (hu : u ∈ V), (if u == c then a else u) ∈ V' := fun u hu ↦ by
      split_ifs with h
      · exact haV'
      · exact Finset.mem_erase.mpr ⟨by simpa using h, hu⟩
    refine ⟨relabelCrossing a c χ, List.mem_map.mpr ⟨χ, List.mem_filter.mpr ⟨hχrest, hsurv⟩, rfl⟩,
      hrel_mem χ.v hv, hrel_mem χ.y hy, hrel_mem χ.w hw, hrel_mem χ.z hz, ?_⟩
    dsimp only [relabelCrossing]
    change s(s(eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.v, hv⟩),
        eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.y, hy⟩)),
      s(eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.w, hw⟩),
        eqv (contractMap (⟨a, ha⟩ : V) ⟨c, hc⟩ ce.1 ⟨χ.z, hz⟩))) = _
    congr 1 <;> congr 1 <;> exact Subtype.ext (hmap_val _)

private theorem isValidOnePlanarInstance_delete {E : List MaxCut.WeightedEdge}
    {χ₀ : RawCrossing} {rest : List RawCrossing} {b : ℕ}
    (hvalid : IsValidOnePlanarInstance ⟨E, χ₀ :: rest, b⟩) :
    IsValidOnePlanarInstance
      ⟨deleteEdgeList E χ₀.w χ₀.z, rest.filter fun c ↦ !sameCrossingBool c χ₀, b⟩ := by
  classical
  obtain ⟨V, Eemb, hEV, hto, hfrom⟩ := hvalid
  obtain ⟨hv₀, hy₀, hw₀, hz₀, hχ₀_mem⟩ := hto χ₀ (by simp)
  let Edel := deleteEdgeEmbedding Eemb hχ₀_mem
  have hgraph_eq : (edgeListFinGraph V E).deleteEdges {s(⟨χ₀.w, hw₀⟩, ⟨χ₀.z, hz₀⟩)} =
      edgeListFinGraph V (deleteEdgeList E χ₀.w χ₀.z) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.deleteEdges_adj, edgeListFinGraph, SimpleGraph.induce_adj,
      edgeListGraph, Set.mem_singleton_iff, deleteEdgeList, List.mem_filter,
      Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      ne_eq, Sym2.eq_iff, Subtype.mk.injEq]
    constructor
    · rintro ⟨⟨hne, e, he, hpair⟩, hnot⟩
      refine ⟨hne, e, ⟨he, ?_⟩, hpair⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by by_contra h; push Not at h; exact hnot (Or.inl h),
          by by_contra h; push Not at h; exact hnot (Or.inr h)⟩
      · exact ⟨by by_contra h; push Not at h; exact hnot (Or.inr ⟨h.2, h.1⟩),
          by by_contra h; push Not at h; exact hnot (Or.inl ⟨h.2, h.1⟩)⟩
    · rintro ⟨hne, e, ⟨he, h1, h2⟩, hpair⟩
      refine ⟨⟨hne, e, he, hpair⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases hpair with ⟨huw, hvz⟩ | ⟨huz, hvw⟩
        · exact h1.elim (fun h ↦ h huw) (fun h ↦ h hvz)
        · exact h2.elim (fun h ↦ h huz) (fun h ↦ h hvw)
      · rcases hpair with ⟨huz, hvw⟩ | ⟨huw, hvz⟩
        · exact h2.elim (fun h ↦ h huz) (fun h ↦ h hvw)
        · exact h1.elim (fun h ↦ h huw) (fun h ↦ h hvz)
  have hrec_cross : ∀ {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (E₀ : OnePlanarEmbedding G₁),
      (h ▸ E₀).crossings = E₀.crossings := fun h E₀ ↦ by subst h; rfl
  let E' : OnePlanarEmbedding (edgeListFinGraph V (deleteEdgeList E χ₀.w χ₀.z)) :=
    hgraph_eq ▸ Edel
  have hE'_cross : E'.crossings =
      Eemb.crossings.erase s(s(⟨χ₀.v, hv₀⟩, ⟨χ₀.y, hy₀⟩), s(⟨χ₀.w, hw₀⟩, ⟨χ₀.z, hz₀⟩)) := by
    rw [hrec_cross hgraph_eq Edel]
    exact deleteEdgeEmbedding_crossings Eemb hχ₀_mem
  refine ⟨V, E', ?_, ?_, ?_⟩
  · intro e he; exact hEV e (List.mem_filter.mp he).1
  · intro χ hχ
    obtain ⟨hχr, hneq⟩ := List.mem_filter.mp hχ
    obtain ⟨hv, hy, hw, hz, hpE⟩ := hto χ (List.mem_cons_of_mem χ₀ hχr)
    refine ⟨hv, hy, hw, hz, ?_⟩
    rw [hE'_cross]
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hpE⟩
    have htrue := (sameCrossingBool_iff hv hy hw hz hv₀ hy₀ hw₀ hz₀).mpr heq
    simp [htrue] at hneq
  · intro p hp
    rw [hE'_cross] at hp
    obtain ⟨hpne, hpE⟩ := Finset.mem_erase.mp hp
    obtain ⟨χ, hχlist, hv, hy, hw, hz, rfl⟩ := hfrom p hpE
    have hneq_bool : (!sameCrossingBool χ χ₀) = true := by
      simp only [Bool.not_eq_true', Bool.eq_false_iff]
      intro htrue
      exact hpne ((sameCrossingBool_iff hv hy hw hz hv₀ hy₀ hw₀ hz₀).mp htrue)
    have hχrest : χ ∈ rest := by
      rcases List.mem_cons.mp hχlist with rfl | hrest
      · exfalso; exact hpne rfl
      · exact hrest
    exact ⟨χ, List.mem_filter.mpr ⟨hχrest, hneq_bool⟩, hv, hy, hw, hz, rfl⟩

private theorem isValidOnePlanarInstance_branchStep {st : BranchState} {b : ℕ}
    {choice : Bool × Bool}
    (hvalid : IsValidOnePlanarInstance ⟨st.2.1, st.2.2, b⟩)
    (hok : (branchStep st choice).1 = true) :
    IsValidOnePlanarInstance ⟨(branchStep st choice).2.1, (branchStep st choice).2.2, b⟩ := by
  rcases st with ⟨ok, E, X⟩
  cases X with
  | nil => exact hvalid
  | cons χ₀ rest =>
    rcases choice with ⟨b0, b1⟩
    cases b0 <;> cases b1
    · simp only [branchStep, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact isValidOnePlanarInstance_contract (a := χ₀.w) (a' := χ₀.z) (c := χ₀.y) (c' := χ₀.v)
        hvalid (by rw [Sym2.eq_swap (a := χ₀.y), Sym2.eq_swap])
    · simp only [branchStep, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte]
      exact isValidOnePlanarInstance_contract (a := χ₀.y) (a' := χ₀.v) (c := χ₀.z) (c' := χ₀.w)
        hvalid (by rw [Sym2.eq_swap (a := χ₀.y), Sym2.eq_swap (a := χ₀.z)])
    · simp only [branchStep, Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      exact isValidOnePlanarInstance_delete hvalid
    · simp only [branchStep, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at hok

private theorem isPlanarMaxCutInstance_of_valid_nil {E : List MaxCut.WeightedEdge} {b : ℕ}
    (hvalid : IsValidOnePlanarInstance ⟨E, [], b⟩) :
    IsPlanarMaxCutInstance ⟨E, b⟩ := by
  classical
  obtain ⟨V, Eemb, hEV, _, hfrom⟩ := hvalid
  have hE0 : Eemb.crossings = ∅ := by
    ext p; simp only [Finset.notMem_empty, iff_false]
    intro hp; obtain ⟨_, hmem, _⟩ := hfrom p hp; exact List.not_mem_nil hmem
  have hplanV : (edgeListFinGraph V E).IsTopologicallyPlanar :=
    Eemb.isTopologicallyPlanar_of_empty hE0
  have hsub : (MaxCut.endpoints E).toFinset ⊆ V := by
    intro u hu
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hu)
    obtain ⟨huV, hvV⟩ := hEV e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> assumption
  have hminor : SimpleGraph.IsMinor (edgeListFinGraph (MaxCut.endpoints E).toFinset E)
      (edgeListFinGraph V E) := by
    refine (SimpleGraph.isMinor_iff _ _).mpr
      ⟨fun x : (MaxCut.endpoints E).toFinset ↦ ({⟨x.1, hsub x.2⟩} : Set V),
      fun x ↦ ⟨⟨x.1, hsub x.2⟩, Set.mem_singleton _⟩,
      fun x ↦ @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _)
        ⟨⟨⟨x.1, hsub x.2⟩, Set.mem_singleton _⟩⟩,
      fun x y hxy ↦ Set.disjoint_singleton.mpr (fun h ↦
        hxy (Subtype.ext (congrArg (Subtype.val : V → ℕ) h))),
      fun x y hadj ↦ ⟨⟨x.1, hsub x.2⟩, Set.mem_singleton _,
        ⟨y.1, hsub y.2⟩, Set.mem_singleton _, hadj⟩⟩
  rw [isPlanarMaxCutInstance_iff, SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar]
  exact ((SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar _).mp hplanV).of_isMinor hminor

/-- **Planarity of every valid leaf** (via Lemma 1): if `x` is a valid embedded `1`-planar Max-Cut
instance, then every valid leaf `(branchLeaf x r).2` is a planar `MaxCutInstance`. -/
theorem isPlanarMaxCutInstance_branchLeaf {x : OnePlanarMaxCutInstance}
    (hvalid : IsValidOnePlanarInstance x) (r : ℕ) (hok : (branchLeaf x r).1 = true) :
    IsPlanarMaxCutInstance (branchLeaf x r).2 := by
  have hstep_fold : ∀ (cs : List (Bool × Bool)) (st : BranchState),
      IsValidOnePlanarInstance ⟨st.2.1, st.2.2, x.bound⟩ →
      (cs.foldl branchStep st).1 = true →
      IsValidOnePlanarInstance
        ⟨(cs.foldl branchStep st).2.1, (cs.foldl branchStep st).2.2, x.bound⟩ := by
    intro cs
    induction cs with
    | nil => intro st hv _; exact hv
    | cons c cs ih =>
      intro st hv hok_f
      have hok_c : (branchStep st c).1 = true := by
        have hkeep : ∀ (ds : List (Bool × Bool)) (s : BranchState),
            s.1 = false → (ds.foldl branchStep s).1 = false := by
          intro ds
          induction ds with
          | nil => intro s hs; exact hs
          | cons d ds ihd =>
            intro s hs
            apply ihd
            rcases s with ⟨ok, E, X⟩
            subst hs
            cases X with
            | nil => rfl
            | cons χ rest =>
              rcases d with ⟨b0, b1⟩
              cases b0 <;> cases b1 <;> simp [branchStep]
        by_contra hne
        have hfalse : (branchStep st c).1 = false := Bool.eq_false_iff.mpr hne
        exact Bool.false_ne_true ((hkeep cs _ hfalse).symm.trans hok_f)
      exact ih (branchStep st c) (isValidOnePlanarInstance_branchStep hv hok_c) hok_f
  have hfin_valid := hstep_fold (branchChoices x.crossings.length r) (true, (x.edges, x.crossings))
    hvalid hok
  have hnil : ((branchChoices x.crossings.length r).foldl branchStep
      (true, (x.edges, x.crossings))).2.2 = [] :=
    crossings_nil_after_foldl _ _ (by simp [branchChoices])
  rw [hnil] at hfin_valid
  exact isPlanarMaxCutInstance_of_valid_nil hfin_valid

end Papers.arxiv_1803_10983
