module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Electrical Circuits and Kirchhoff's Laws via Spanning Trees (Section 7, Part 1)

This module formalizes the electrical-circuit formula and its direct verification via Kirchhoff's
laws from Section 7 (*Заключительные замечания*) of Anton Petrunin, *Counting trees in a graph*
(`arXiv:1803.03749v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_03749.posSpanningTreeSets`,
  `Papers.arxiv_1803_03749.negSpanningTreeSets`,
  `Papers.arxiv_1803_03749.zeroSpanningTreeSets`,
  `Papers.arxiv_1803_03749.tauPos`, `Papers.arxiv_1803_03749.tauNeg`,
  `Papers.arxiv_1803_03749.tauZero`:
  three-way partition of `G.spanningTreeSets` according to whether an oriented edge `ρ` (`u → v`)
  is traversed positively, negatively, or avoided on the unique `a`-to-`b` path, together with
  their cardinalities `τ_+`, `τ_-`, `τ_0`.
* `Papers.arxiv_1803_03749.spanningTreeCount_eq_pos_add_neg_add_zero`:
  Petrunin's identity `τ(G) = τ_+ + τ_- + τ_0`.
* `Papers.arxiv_1803_03749.treeCurrent`:
  Petrunin's current formula `I_ρ = ((τ_+ - τ_-) / τ(G)) * I`, with orientation antisymmetry and
  vanishing on loops and coincident terminals.
* `Papers.arxiv_1803_03749.twoForestSets`,
  `Papers.arxiv_1803_03749.posSpanningTreeSetsEquivTwoForest`,
  `Papers.arxiv_1803_03749.treePotential`,
  `Papers.arxiv_1803_03749.kirchhoff_voltage_law_walk`:
  bijection with `(a, b)`-separating spanning 2-forests, discrete spanning-forest potential, and
  Kirchhoff's Voltage Law around arbitrary closed walks.
* `Papers.arxiv_1803_03749.totalTreeCurrent`,
  `Papers.arxiv_1803_03749.kirchhoff_current_law`,
  `Papers.arxiv_1803_03749.totalTreeCurrent_one_isUnitFlow`,
  `Papers.arxiv_1803_03749.treePotential_one_isUnitPotential`,
  `Papers.arxiv_1803_03749.totalTreeCurrent_eq_ohmCurrent`:
  total vertex-to-vertex flow, direct proof of Kirchhoff's Current Law via unique tree paths, and
  exact agreement with `ElectricalNetwork.ResistorNetwork.ohmCurrent` on the unit-resistor
  network `G.resistorNetwork (fun _ ↦ 1) _`.
-/

public section

open Set
open scoped Graph

universe u v

namespace Papers.arxiv_1803_03749

/-! ### 1. Three-Way Partition of Spanning Trees -/

section TreePartition

variable {α : Type u} {β : Type v} {G : Graph α β} {a b u v : α} {ρ : β} {T : Set β}

/-- Spanning-tree edge sets `T ∈ G.spanningTreeSets` containing `ρ` such that after deleting `ρ`
from `G.restrict T`, terminal `a` lies in `u`'s component and `b` lies in `v`'s component (so the
unique `a`-to-`b` path traverses `ρ` in the positive orientation `u → v`). -/
def posSpanningTreeSets (G : Graph α β) (a b : α) (ρ : β) (u v : α) : Set (Set β) :=
  {T ∈ G.spanningTreeSets |
    ρ ∈ T ∧ ((G.restrict T).deleteEdges {ρ}).Reachable u a ∧
      ((G.restrict T).deleteEdges {ρ}).Reachable v b}

@[simp, grind =]
theorem mem_posSpanningTreeSets_iff :
    T ∈ posSpanningTreeSets G a b ρ u v ↔
      T ∈ G.spanningTreeSets ∧ ρ ∈ T ∧
        ((G.restrict T).deleteEdges {ρ}).Reachable u a ∧
          ((G.restrict T).deleteEdges {ρ}).Reachable v b :=
  Iff.rfl

/-- Spanning-tree edge sets `T ∈ G.spanningTreeSets` containing `ρ` such that after deleting `ρ`
from `G.restrict T`, terminal `a` lies in `v`'s component and `b` lies in `u`'s component (so the
unique `a`-to-`b` path traverses `ρ` in the negative orientation `v → u`). -/
def negSpanningTreeSets (G : Graph α β) (a b : α) (ρ : β) (u v : α) : Set (Set β) :=
  {T ∈ G.spanningTreeSets |
    ρ ∈ T ∧ ((G.restrict T).deleteEdges {ρ}).Reachable v a ∧
      ((G.restrict T).deleteEdges {ρ}).Reachable u b}

@[simp, grind =]
theorem mem_negSpanningTreeSets_iff :
    T ∈ negSpanningTreeSets G a b ρ u v ↔
      T ∈ G.spanningTreeSets ∧ ρ ∈ T ∧
        ((G.restrict T).deleteEdges {ρ}).Reachable v a ∧
          ((G.restrict T).deleteEdges {ρ}).Reachable u b :=
  Iff.rfl

/-- Spanning-tree edge sets `T ∈ G.spanningTreeSets` in which `ρ` does not appear on the unique
`a`-to-`b` path. -/
def zeroSpanningTreeSets (G : Graph α β) (a b : α) (ρ : β) (u v : α) : Set (Set β) :=
  G.spanningTreeSets \ (posSpanningTreeSets G a b ρ u v ∪ negSpanningTreeSets G a b ρ u v)

@[simp, grind =]
theorem mem_zeroSpanningTreeSets_iff :
    T ∈ zeroSpanningTreeSets G a b ρ u v ↔
      T ∈ G.spanningTreeSets ∧
        T ∉ posSpanningTreeSets G a b ρ u v ∧ T ∉ negSpanningTreeSets G a b ρ u v := by
  simp [zeroSpanningTreeSets, not_or]

theorem posSpanningTreeSets_subset_spanningTreeSets (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    posSpanningTreeSets G a b ρ u v ⊆ G.spanningTreeSets :=
  fun _ h ↦ h.1

theorem negSpanningTreeSets_subset_spanningTreeSets (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    negSpanningTreeSets G a b ρ u v ⊆ G.spanningTreeSets :=
  fun _ h ↦ h.1

theorem zeroSpanningTreeSets_subset_spanningTreeSets (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    zeroSpanningTreeSets G a b ρ u v ⊆ G.spanningTreeSets :=
  sdiff_subset

/-- Reversing the orientation `u → v` to `v → u` swaps `posSpanningTreeSets` into
`negSpanningTreeSets`. -/
theorem posSpanningTreeSets_swap_endpoints (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    posSpanningTreeSets G a b ρ v u = negSpanningTreeSets G a b ρ u v := by
  ext T
  simp only [mem_posSpanningTreeSets_iff, mem_negSpanningTreeSets_iff]

/-- Reversing the orientation `u → v` to `v → u` swaps `negSpanningTreeSets` into
`posSpanningTreeSets`. -/
theorem negSpanningTreeSets_swap_endpoints (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    negSpanningTreeSets G a b ρ v u = posSpanningTreeSets G a b ρ u v :=
  posSpanningTreeSets_swap_endpoints G a b ρ v u

/-- Reversing the orientation `u → v` to `v → u` leaves `zeroSpanningTreeSets` invariant. -/
theorem zeroSpanningTreeSets_swap_endpoints (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    zeroSpanningTreeSets G a b ρ v u = zeroSpanningTreeSets G a b ρ u v := by
  calc zeroSpanningTreeSets G a b ρ v u
      = G.spanningTreeSets \
          (posSpanningTreeSets G a b ρ v u ∪ negSpanningTreeSets G a b ρ v u) := by
        rw [zeroSpanningTreeSets]
    _ = G.spanningTreeSets \
          (negSpanningTreeSets G a b ρ u v ∪ posSpanningTreeSets G a b ρ u v) := by
        rw [posSpanningTreeSets_swap_endpoints G a b ρ u v,
          negSpanningTreeSets_swap_endpoints G a b ρ u v]
    _ = zeroSpanningTreeSets G a b ρ u v := by
        rw [union_comm, ← zeroSpanningTreeSets]

/-- When terminals `a` and `b` coincide, the positive and negative spanning-tree sets are equal. -/
theorem posSpanningTreeSets_same_terminal (G : Graph α β) (a : α) (ρ : β) (u v : α) :
    posSpanningTreeSets G a a ρ u v = negSpanningTreeSets G a a ρ u v := by
  ext T
  simp only [mem_posSpanningTreeSets_iff, mem_negSpanningTreeSets_iff]
  tauto

/-- For any edge `ρ` linking `u` and `v`, `posSpanningTreeSets` and `negSpanningTreeSets` are
disjoint because deleting the bridge `ρ` from a spanning tree disconnects `u` and `v`. -/
theorem posSpanningTreeSets_disjoint_negSpanningTreeSets (hρ : G.IsLink ρ u v) :
    Disjoint (posSpanningTreeSets G a b ρ u v) (negSpanningTreeSets G a b ρ u v) := by
  rw [Set.disjoint_left]
  rintro T ⟨hT, hρT, hua, -⟩ ⟨-, -, hva, -⟩
  have hlink : (G.restrict T).IsLink ρ u v := by simp [hρT, hρ]
  have hbridge : (G.restrict T).IsBridge ρ := hT.2.isTree.isForest.isBridge hlink.edge_mem
  exact hbridge.not_reachable_deleteEdges hlink (hua.trans hva.symm)

/-- When `G.IsLink ρ u v` and `a = b`, no spanning tree traverses `ρ` from `a` to `a`. -/
theorem posSpanningTreeSets_eq_empty_of_isLink_same (hρ : G.IsLink ρ u v) (a : α) :
    posSpanningTreeSets G a a ρ u v = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro T hT
  have hT' : T ∈ negSpanningTreeSets G a a ρ u v := by
    rwa [← posSpanningTreeSets_same_terminal]
  exact Set.disjoint_left.mp (posSpanningTreeSets_disjoint_negSpanningTreeSets hρ) hT hT'

/-- No spanning tree contains a loop edge `ρ`, so `posSpanningTreeSets` is empty on loops. -/
theorem posSpanningTreeSets_eq_empty_of_isLoopAt (hloop : G.IsLoopAt ρ u) :
    posSpanningTreeSets G a b ρ u u = ∅ :=
  eq_empty_of_forall_notMem fun _ hT ↦
    G.notMem_of_isLoopAt_of_mem_spanningTreeSets hloop hT.1 hT.2.1

/-- No spanning tree contains a loop edge `ρ`, so `negSpanningTreeSets` is empty on loops. -/
theorem negSpanningTreeSets_eq_empty_of_isLoopAt (hloop : G.IsLoopAt ρ u) :
    negSpanningTreeSets G a b ρ u u = ∅ :=
  posSpanningTreeSets_eq_empty_of_isLoopAt hloop

/-- Three-way set decomposition of `G.spanningTreeSets`. -/
theorem spanningTreeSets_eq_pos_union_neg_union_zero (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    G.spanningTreeSets =
      posSpanningTreeSets G a b ρ u v ∪ negSpanningTreeSets G a b ρ u v ∪
        zeroSpanningTreeSets G a b ρ u v := by
  rw [zeroSpanningTreeSets, Set.union_sdiff_cancel]
  exact union_subset (posSpanningTreeSets_subset_spanningTreeSets G a b ρ u v)
    (negSpanningTreeSets_subset_spanningTreeSets G a b ρ u v)

/-- `τ_+`: number of spanning trees in which `ρ` (`u → v`) appears positively on the `a`-to-`b`
path. -/
noncomputable def tauPos (G : Graph α β) (a b : α) (ρ : β) (u v : α) : ℕ :=
  (posSpanningTreeSets G a b ρ u v).ncard

theorem tauPos_def (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    tauPos G a b ρ u v = (posSpanningTreeSets G a b ρ u v).ncard := by
  rw [tauPos]

/-- `τ_-`: number of spanning trees in which `ρ` (`u → v`) appears negatively on the `a`-to-`b`
path. -/
noncomputable def tauNeg (G : Graph α β) (a b : α) (ρ : β) (u v : α) : ℕ :=
  (negSpanningTreeSets G a b ρ u v).ncard

theorem tauNeg_def (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    tauNeg G a b ρ u v = (negSpanningTreeSets G a b ρ u v).ncard := by
  rw [tauNeg]

/-- `τ_0`: number of spanning trees in which `ρ` does not appear on the `a`-to-`b` path. -/
noncomputable def tauZero (G : Graph α β) (a b : α) (ρ : β) (u v : α) : ℕ :=
  (zeroSpanningTreeSets G a b ρ u v).ncard

theorem tauZero_def (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    tauZero G a b ρ u v = (zeroSpanningTreeSets G a b ρ u v).ncard := by
  rw [tauZero]

theorem tauPos_swap_endpoints (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    tauPos G a b ρ v u = tauNeg G a b ρ u v := by
  rw [tauPos_def, tauNeg_def, posSpanningTreeSets_swap_endpoints]

theorem tauNeg_swap_endpoints (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    tauNeg G a b ρ v u = tauPos G a b ρ u v := by
  rw [tauNeg_def, tauPos_def, negSpanningTreeSets_swap_endpoints]

theorem tauZero_swap_endpoints (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    tauZero G a b ρ v u = tauZero G a b ρ u v := by
  rw [tauZero_def, tauZero_def, zeroSpanningTreeSets_swap_endpoints]

theorem tauPos_of_isLoopAt (hloop : G.IsLoopAt ρ u) : tauPos G a b ρ u u = 0 := by
  rw [tauPos_def, posSpanningTreeSets_eq_empty_of_isLoopAt hloop, ncard_empty]

theorem tauNeg_of_isLoopAt (hloop : G.IsLoopAt ρ u) : tauNeg G a b ρ u u = 0 := by
  rw [tauNeg_def, negSpanningTreeSets_eq_empty_of_isLoopAt hloop, ncard_empty]

theorem tauZero_of_isLoopAt (hloop : G.IsLoopAt ρ u) :
    tauZero G a b ρ u u = G.spanningTreeCount := by
  rw [tauZero_def, zeroSpanningTreeSets, posSpanningTreeSets_eq_empty_of_isLoopAt hloop,
    negSpanningTreeSets_eq_empty_of_isLoopAt hloop, union_empty, sdiff_empty,
    Graph.spanningTreeCount_def]

theorem tauPos_same_terminal (G : Graph α β) (a : α) (ρ : β) (u v : α) :
    tauPos G a a ρ u v = tauNeg G a a ρ u v := by
  rw [tauPos_def, tauNeg_def, posSpanningTreeSets_same_terminal]

theorem tauPos_eq_zero_of_isLink_same (hρ : G.IsLink ρ u v) (a : α) :
    tauPos G a a ρ u v = 0 := by
  rw [tauPos_def, posSpanningTreeSets_eq_empty_of_isLink_same hρ, ncard_empty]

theorem tauNeg_eq_zero_of_isLink_same (hρ : G.IsLink ρ u v) (a : α) :
    tauNeg G a a ρ u v = 0 := by
  rw [← tauPos_same_terminal, tauPos_eq_zero_of_isLink_same hρ]

/-- **Three-way counting identity (`trees.tex` line 752)**: `τ(G) = τ_+ + τ_- + τ_0`. -/
theorem spanningTreeCount_eq_pos_add_neg_add_zero [Finite E(G)] (hρ : G.IsLink ρ u v) :
    G.spanningTreeCount =
      tauPos G a b ρ u v + tauNeg G a b ρ u v + tauZero G a b ρ u v := by
  have hfin := G.finite_spanningTreeSets
  have hposFin : (posSpanningTreeSets G a b ρ u v).Finite :=
    hfin.subset (posSpanningTreeSets_subset_spanningTreeSets G a b ρ u v)
  have hnegFin : (negSpanningTreeSets G a b ρ u v).Finite :=
    hfin.subset (negSpanningTreeSets_subset_spanningTreeSets G a b ρ u v)
  have hzeroFin : (zeroSpanningTreeSets G a b ρ u v).Finite :=
    hfin.subset (zeroSpanningTreeSets_subset_spanningTreeSets G a b ρ u v)
  have hdisj1 : Disjoint (posSpanningTreeSets G a b ρ u v) (negSpanningTreeSets G a b ρ u v) :=
    posSpanningTreeSets_disjoint_negSpanningTreeSets hρ
  have hdisj2 :
      Disjoint (posSpanningTreeSets G a b ρ u v ∪ negSpanningTreeSets G a b ρ u v)
        (zeroSpanningTreeSets G a b ρ u v) :=
    disjoint_sdiff_self_right
  rw [Graph.spanningTreeCount_def, spanningTreeSets_eq_pos_union_neg_union_zero G a b ρ u v,
    Set.ncard_union_eq hdisj2 (hposFin.union hnegFin) hzeroFin,
    Set.ncard_union_eq hdisj1 hposFin hnegFin]
  rfl

/-- Weighted sum of a step function `f e x y` along the directed steps of a walk `p`. -/
noncomputable def walkStepSum {H : Graph α β} {w₁ w₂ : α} (p : H.Walk w₁ w₂)
    (f : β → α → α → ℝ) : ℝ :=
  match p with
  | .nil => 0
  | @Graph.Walk.cons _ _ _ x y _ e _ q => f e x y + walkStepSum q f

/-- Signed incidence (`+1` for `e' = ρ` oriented `u → v`, `-1` for `v → u`, `0` otherwise) of a
directed step `(e', x, y)` against the oriented edge `ρ` (`u → v`). -/
noncomputable def stepSign (e' : β) (x y : α) (ρ : β) (u v : α) : ℝ :=
  @ite ℝ (e' = ρ ∧ x = u ∧ y = v) (Classical.propDecidable _) 1 0 -
    @ite ℝ (e' = ρ ∧ x = v ∧ y = u) (Classical.propDecidable _) 1 0

private noncomputable def treeEdgeSign (G : Graph α β) (a b : α) (T : Set β) (ρ : β) (u v : α) :
    ℝ :=
  @ite ℝ (T ∈ posSpanningTreeSets G a b ρ u v) (Classical.propDecidable _) 1 0 -
    @ite ℝ (T ∈ negSpanningTreeSets G a b ρ u v) (Classical.propDecidable _) 1 0

private lemma walkStepSum_eq_zero_of_notMem_edges {H : Graph α β} {w₁ w₂ : α}
    (p : H.Walk w₁ w₂) {ρ : β} (hρ : ρ ∉ p.edges) (u v : α) :
    walkStepSum p (fun e' x y ↦ stepSign e' x y ρ u v) = 0 := by
  classical
  induction p with
  | nil => rfl
  | @cons x y z e' _ q ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at hρ
    rw [walkStepSum, ih hρ.2]
    simp [stepSign, Ne.symm hρ.1]

private lemma walkStepSum_isPath_eq_treeEdgeSign (hT : T ∈ G.spanningTreeSets) {w₁ w₂ : α}
    (p : (G.restrict T).Walk w₁ w₂) (hp : p.IsPath) {ρ : β} {u v : α}
    (hρ : (G.restrict T).IsLink ρ u v) :
    walkStepSum p (fun e' x y ↦ stepSign e' x y ρ u v) = treeEdgeSign G w₁ w₂ T ρ u v := by
  classical
  have hGρ : G.IsLink ρ u v := ((Graph.restrict_isLink G T ρ u v).mp hρ).2
  have hρT : ρ ∈ T := ((Graph.restrict_isLink G T ρ u v).mp hρ).1
  induction p with
  | @nil w =>
    have hpos0 : T ∉ posSpanningTreeSets G w w ρ u v := by
      rw [posSpanningTreeSets_eq_empty_of_isLink_same hGρ w]; exact notMem_empty T
    have hneg0 : T ∉ negSpanningTreeSets G w w ρ u v := by
      rw [← posSpanningTreeSets_swap_endpoints,
        posSpanningTreeSets_eq_empty_of_isLink_same hGρ.symm w]
      exact notMem_empty T
    simp [walkStepSum, treeEdgeSign, hpos0, hneg0]
  | @cons x y z e' he' q ih =>
    obtain ⟨hq, hxnot⟩ := (Graph.Walk.isPath_cons e' he' q).mp hp
    by_cases he'ρ : e' = ρ
    · subst he'ρ
      have hxy : x ≠ y := fun h ↦ hT.2.isTree.loopless.not_isLoopAt e' x (h ▸ he')
      have hnotq : e' ∉ q.edges := fun hmem ↦ hxnot (q.mem_support_of_isLink_of_mem_edges he' hmem)
      have hreach_yz : ((G.restrict T).deleteEdges {e'}).Reachable y z :=
        Graph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨he'.right_mem, q, fun f hf hfe ↦ hnotq (hfe ▸ hf)⟩
      rcases he'.eq_and_eq_or_eq_and_eq hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hpos : T ∈ posSpanningTreeSets G x z e' x y :=
          ⟨hT, hρT, Graph.Reachable.refl (by simpa using he'.left_mem), hreach_yz⟩
        have hneg : T ∉ negSpanningTreeSets G x z e' x y := fun hn ↦
          Set.disjoint_left.mp
            (posSpanningTreeSets_disjoint_negSpanningTreeSets
              ((Graph.restrict_isLink G T e' x y).mp he').2)
            hpos hn
        rw [walkStepSum, walkStepSum_eq_zero_of_notMem_edges q hnotq x y]
        simp [stepSign, hxy, hxy.symm, treeEdgeSign, hpos, hneg]
      · have hneg : T ∈ negSpanningTreeSets G x z e' y x :=
          ⟨hT, hρT, Graph.Reachable.refl (by simpa using he'.left_mem), hreach_yz⟩
        have hpos : T ∉ posSpanningTreeSets G x z e' y x := fun hp' ↦
          Set.disjoint_left.mp
            (posSpanningTreeSets_disjoint_negSpanningTreeSets
              ((Graph.restrict_isLink G T e' y x).mp hρ).2)
            hp' hneg
        rw [walkStepSum, walkStepSum_eq_zero_of_notMem_edges q hnotq y x]
        simp [stepSign, hxy, hxy.symm, treeEdgeSign, hpos, hneg]
    · have hreach_xy : ((G.restrict T).deleteEdges {ρ}).Reachable x y :=
        Graph.IsLink.reachable (e := e') ((Graph.deleteEdges_isLink ..).mpr ⟨he', he'ρ⟩)
      have hpos_iff :
          T ∈ posSpanningTreeSets G x z ρ u v ↔ T ∈ posSpanningTreeSets G y z ρ u v := by
        simp only [mem_posSpanningTreeSets_iff]
        exact ⟨fun ⟨h1, h2, hux, hvz⟩ ↦ ⟨h1, h2, hux.trans hreach_xy, hvz⟩,
          fun ⟨h1, h2, huy, hvz⟩ ↦ ⟨h1, h2, huy.trans hreach_xy.symm, hvz⟩⟩
      have hneg_iff :
          T ∈ negSpanningTreeSets G x z ρ u v ↔ T ∈ negSpanningTreeSets G y z ρ u v := by
        simp only [mem_negSpanningTreeSets_iff]
        exact ⟨fun ⟨h1, h2, hvx, huz⟩ ↦ ⟨h1, h2, hvx.trans hreach_xy, huz⟩,
          fun ⟨h1, h2, hvy, huz⟩ ↦ ⟨h1, h2, hvy.trans hreach_xy.symm, huz⟩⟩
      rw [walkStepSum, ih hq]
      simp [stepSign, he'ρ, treeEdgeSign, hpos_iff, hneg_iff]

/-- Characterization of `posSpanningTreeSets` via the unique `a`-to-`b` path in `G.restrict T`
(`trees.tex` line 748). -/
theorem mem_posSpanningTreeSets_iff_exists_isPath (ha : a ∈ V(G)) (hb : b ∈ V(G))
    (hρ : G.IsLink ρ u v) :
    T ∈ posSpanningTreeSets G a b ρ u v ↔
      T ∈ G.spanningTreeSets ∧
        ∃ p : (G.restrict T).Walk a b, p.IsPath ∧
          walkStepSum p (fun e' x y ↦ stepSign e' x y ρ u v) = 1 := by
  classical
  refine ⟨fun hpos ↦ ?_, fun ⟨hT, p, hp, hsum⟩ ↦ ?_⟩
  · have hT := hpos.1
    have ha' : a ∈ V(G.restrict T) := by simpa using ha
    have hb' : b ∈ V(G.restrict T) := by simpa using hb
    obtain ⟨p, hp, -⟩ := hT.2.isTree.existsUnique_isPath ha' hb'
    refine ⟨hT, p, hp, ?_⟩
    rw [walkStepSum_isPath_eq_treeEdgeSign hT p hp
      ((Graph.restrict_isLink G T ρ u v).mpr ⟨hpos.2.1, hρ⟩)]
    have hneg : T ∉ negSpanningTreeSets G a b ρ u v :=
      Set.disjoint_left.mp (posSpanningTreeSets_disjoint_negSpanningTreeSets hρ) hpos
    simp [treeEdgeSign, hpos, hneg]
  · by_cases hρT : ρ ∈ T
    · rw [walkStepSum_isPath_eq_treeEdgeSign hT p hp
        ((Graph.restrict_isLink G T ρ u v).mpr ⟨hρT, hρ⟩)] at hsum
      by_cases hpos : T ∈ posSpanningTreeSets G a b ρ u v
      · exact hpos
      · by_cases hneg : T ∈ negSpanningTreeSets G a b ρ u v
        · simp [treeEdgeSign, hpos, hneg] at hsum
          norm_num at hsum
        · simp [treeEdgeSign, hpos, hneg] at hsum
    · have hnotp : ρ ∉ p.edges := fun hmem ↦ hρT (p.edges_subset_edgeSet hmem).2
      rw [walkStepSum_eq_zero_of_notMem_edges p hnotp] at hsum
      norm_num at hsum

/-- Characterization of `negSpanningTreeSets` via the unique `a`-to-`b` path in `G.restrict T`
(`trees.tex` line 749). -/
theorem mem_negSpanningTreeSets_iff_exists_isPath (ha : a ∈ V(G)) (hb : b ∈ V(G))
    (hρ : G.IsLink ρ u v) :
    T ∈ negSpanningTreeSets G a b ρ u v ↔
      T ∈ G.spanningTreeSets ∧
        ∃ p : (G.restrict T).Walk a b, p.IsPath ∧
          walkStepSum p (fun e' x y ↦ stepSign e' x y ρ u v) = -1 := by
  classical
  rw [← posSpanningTreeSets_swap_endpoints,
    mem_posSpanningTreeSets_iff_exists_isPath ha hb hρ.symm]
  refine and_congr_right fun _ ↦ exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  clear ha hb
  have hneg : walkStepSum p (fun e' x y ↦ stepSign e' x y ρ v u) =
      -walkStepSum p (fun e' x y ↦ stepSign e' x y ρ u v) := by
    induction p with
    | nil => simp [walkStepSum]
    | @cons x y z e' he' q ih =>
      rw [walkStepSum, walkStepSum, ih ((Graph.Walk.isPath_cons e' he' q).mp hp).1]
      simp only [stepSign]
      split_ifs <;> ring
  rw [hneg, neg_eq_iff_eq_neg]

end TreePartition

/-! ### 2. Petrunin's Current Formula -/

section TreeCurrent

variable {α : Type u} {β : Type v} {G : Graph α β} {a b u v : α} {ρ : β} {I : ℝ}

/-- Petrunin's spanning-tree electrical current formula (`trees.tex` line 755):
`I_ρ = ((τ_+ - τ_-) / τ(G)) * I` for edge `ρ` oriented from `u` to `v` with total current `I`
entering at `a` and leaving at `b`. -/
noncomputable def treeCurrent (G : Graph α β) (a b : α) (I : ℝ) (ρ : β) (u v : α) : ℝ :=
  ((tauPos G a b ρ u v : ℝ) - (tauNeg G a b ρ u v : ℝ)) / (G.spanningTreeCount : ℝ) * I

theorem treeCurrent_def (G : Graph α β) (a b : α) (I : ℝ) (ρ : β) (u v : α) :
    treeCurrent G a b I ρ u v =
      ((tauPos G a b ρ u v : ℝ) - (tauNeg G a b ρ u v : ℝ)) / (G.spanningTreeCount : ℝ) * I := by
  rw [treeCurrent]

/-- Reversing the orientation `u → v` to `v → u` negates `treeCurrent`. -/
theorem treeCurrent_swap_endpoints (G : Graph α β) (a b : α) (I : ℝ) (ρ : β) (u v : α) :
    treeCurrent G a b I ρ v u = -treeCurrent G a b I ρ u v := by
  rw [treeCurrent_def G a b I ρ v u, treeCurrent_def G a b I ρ u v,
    tauPos_swap_endpoints G a b ρ u v, tauNeg_swap_endpoints G a b ρ u v]
  ring

/-- The current along any loop edge vanishes. -/
theorem treeCurrent_of_isLoopAt (hloop : G.IsLoopAt ρ u) :
    treeCurrent G a b I ρ u u = 0 := by
  simp [treeCurrent_def, tauPos_of_isLoopAt hloop, tauNeg_of_isLoopAt hloop]

/-- When the two terminals `a` and `b` coincide, the current across every edge vanishes. -/
theorem treeCurrent_same_terminal (G : Graph α β) (a : α) (I : ℝ) (ρ : β) (u v : α) :
    treeCurrent G a a I ρ u v = 0 := by
  simp [treeCurrent_def, tauPos_same_terminal]

/-- Zero external current induces zero branch current. -/
theorem treeCurrent_zero_current (G : Graph α β) (a b : α) (ρ : β) (u v : α) :
    treeCurrent G a b 0 ρ u v = 0 := by
  simp [treeCurrent_def]

/-- `treeCurrent` scales linearly in the total current `I`. -/
theorem treeCurrent_eq_mul_one (G : Graph α β) (a b : α) (I : ℝ) (ρ : β) (u v : α) :
    treeCurrent G a b I ρ u v = I * treeCurrent G a b 1 ρ u v := by
  simp only [treeCurrent_def]; ring

end TreeCurrent

/-! ### 3. Spanning 2-Forests, Discrete Potential, and Kirchhoff's Voltage Law -/

section SpanningTwoForestsAndKVL

variable {α : Type u} {β : Type v} {G : Graph α β} {a b u v : α} {e : β} {I : ℝ}

/-- The set of `(a, b)`-separating spanning 2-forest edge subsets `S ⊆ E(G)` whose two
connected components are the `a`-component and the `b`-component of `G.restrict S`. -/
def twoForestSets (G : Graph α β) (a b : α) : Set (Set β) :=
  {S : Set β |
    S ⊆ E(G) ∧ (G.restrict S).IsForest ∧
      ¬ (G.restrict S).Reachable a b ∧
      ∀ z ∈ V(G), (G.restrict S).Reachable a z ∨ (G.restrict S).Reachable b z}

@[simp, grind =]
theorem mem_twoForestSets_iff {S : Set β} :
    S ∈ twoForestSets G a b ↔
      S ⊆ E(G) ∧ (G.restrict S).IsForest ∧
        ¬ (G.restrict S).Reachable a b ∧
        ∀ z ∈ V(G), (G.restrict S).Reachable a z ∨ (G.restrict S).Reachable b z :=
  Iff.rfl

private lemma restrict_deleteEdges_singleton_eq {T : Set β} (e : β) :
    (G.restrict T).deleteEdges {e} = G.restrict (T \ {e}) := by
  refine Graph.ext (by simp) fun f x y ↦ ?_
  simp only [Graph.deleteEdges_isLink, Graph.restrict_isLink, Set.mem_sdiff, mem_singleton_iff]
  tauto

/-- Deleting `e` from a spanning tree `T ∈ posSpanningTreeSets G a b e u v` yields an
`(a, b)`-separating spanning 2-forest with `u` in `a`'s component and `v` in `b`'s component, and
re-inserting `e` is the exact inverse. -/
def posSpanningTreeSetsEquivTwoForest (he : G.IsLink e u v) :
    posSpanningTreeSets G a b e u v ≃
      {S ∈ twoForestSets G a b |
        (G.restrict S).Reachable a u ∧ (G.restrict S).Reachable b v} where
  toFun T := by
    refine ⟨T.1 \ {e}, ⟨⟨sdiff_subset.trans T.2.1.1, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · rw [← restrict_deleteEdges_singleton_eq]
      exact T.2.1.2.isTree.isForest.anti Graph.deleteEdges_le
    · rw [← restrict_deleteEdges_singleton_eq]
      intro hab
      have hlink : (G.restrict T.1).IsLink e u v := by simp [T.2.2.1, he]
      have hbridge : (G.restrict T.1).IsBridge e :=
        T.2.1.2.isTree.isForest.isBridge hlink.edge_mem
      exact hbridge.not_reachable_deleteEdges hlink
        (T.2.2.2.1.trans (hab.trans T.2.2.2.2.symm))
    · intro z hz
      rw [← restrict_deleteEdges_singleton_eq]
      have hlink : (G.restrict T.1).IsLink e u v := by simp [T.2.2.1, he]
      have huz : (G.restrict T.1).Reachable u z :=
        T.2.1.2.isTree.connected.reachable (by simpa using he.left_mem) (by simpa using hz)
      rcases hlink.reachable_iff_reachable_deleteEdges_or.mp huz with hu | hv
      · exact Or.inl (T.2.2.2.1.symm.trans hu)
      · exact Or.inr (T.2.2.2.2.symm.trans hv)
    · rw [← restrict_deleteEdges_singleton_eq]
      exact T.2.2.2.1.symm
    · rw [← restrict_deleteEdges_singleton_eq]
      exact T.2.2.2.2.symm
  invFun S := by
    have heS : e ∉ S.1 := fun hmem ↦
      S.2.1.2.2.1 (S.2.2.1.trans
        ((Graph.IsLink.reachable (e := e) (by simp [hmem, he])).trans S.2.2.2.symm))
    have hdiff : insert e S.1 \ {e} = S.1 := Set.insert_sdiff_self_of_notMem heS
    have hdel : (G.restrict (insert e S.1)).deleteEdges {e} = G.restrict S.1 := by
      rw [restrict_deleteEdges_singleton_eq, hdiff]
    have hnotF : (G.restrict (insert e S.1)).IsForest := by
      by_contra hcyc
      have huv : (G.restrict S.1).Reachable u v :=
        S.2.1.2.1.reachable_restrict_of_not_isForest_insert he heS hcyc
      exact S.2.1.2.2.1 (S.2.2.1.trans (huv.trans S.2.2.2.symm))
    have hsub_le := G.restrict_mono_right (subset_insert e S.1)
    have hconn : (G.restrict (insert e S.1)).Connected := by
      have haV : a ∈ V(G.restrict (insert e S.1)) := by
        simpa using S.2.2.1.left_mem
      have hab : (G.restrict (insert e S.1)).Reachable a b := by
        have h1 : (G.restrict (insert e S.1)).Reachable a u := S.2.2.1.mono hsub_le
        have h2 : (G.restrict (insert e S.1)).Reachable u v :=
          Graph.IsLink.reachable (e := e) (by simp [he])
        have h3 : (G.restrict (insert e S.1)).Reachable v b := S.2.2.2.symm.mono hsub_le
        exact h1.trans (h2.trans h3)
      refine Graph.connected_iff_forall_reachable.mpr ⟨⟨a, haV⟩, fun x y hx hy ↦ ?_⟩
      have hfromA : ∀ z ∈ V(G.restrict (insert e S.1)),
          (G.restrict (insert e S.1)).Reachable a z := fun z hz ↦ by
        rcases S.2.1.2.2.2 z (by simpa using hz) with haz | hbz
        · exact haz.mono hsub_le
        · exact hab.trans (hbz.mono hsub_le)
      exact (hfromA x hx).symm.trans (hfromA y hy)
    refine ⟨insert e S.1, ⟨insert_subset he.edge_mem S.2.1.1,
      (Graph.isSpanningTree_def _ _).mpr
        ⟨G.restrict_isSpanningSubgraph _, (Graph.isTree_def _).mpr ⟨hconn, hnotF⟩⟩⟩,
      mem_insert e S.1, ?_, ?_⟩
    · rw [hdel]; exact S.2.2.1.symm
    · rw [hdel]; exact S.2.2.2.symm
  left_inv T := Subtype.ext <| by
    simp [T.2.2.1]
  right_inv S := Subtype.ext <| by
    have heS : e ∉ S.1 := fun hmem ↦
      S.2.1.2.2.1 (S.2.2.1.trans
        ((Graph.IsLink.reachable (e := e) (by simp [hmem, he])).trans S.2.2.2.symm))
    exact Set.insert_sdiff_self_of_notMem heS

/-- Bijection between `negSpanningTreeSets G a b e u v` and `(a, b)`-separating spanning
2-forests with `u` in `b`'s component and `v` in `a`'s component. -/
def negSpanningTreeSetsEquivTwoForest (he : G.IsLink e u v) :
    negSpanningTreeSets G a b e u v ≃
      {S ∈ twoForestSets G a b |
        (G.restrict S).Reachable b u ∧ (G.restrict S).Reachable a v} :=
  (posSpanningTreeSetsEquivTwoForest he.symm).trans
    (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ and_comm)

/-- Parallel unit-resistance edges linking the same endpoints carry identical currents. -/
theorem treeCurrent_eq_of_isLink {e₁ e₂ : β} (he₁ : G.IsLink e₁ u v) (he₂ : G.IsLink e₂ u v) :
    treeCurrent G a b I e₁ u v = treeCurrent G a b I e₂ u v := by
  have hpos : tauPos G a b e₁ u v = tauPos G a b e₂ u v := by
    rw [tauPos_def, tauPos_def]
    exact Set.ncard_congr'
      ((posSpanningTreeSetsEquivTwoForest he₁).trans (posSpanningTreeSetsEquivTwoForest he₂).symm)
  have hneg : tauNeg G a b e₁ u v = tauNeg G a b e₂ u v := by
    rw [tauNeg_def, tauNeg_def]
    exact Set.ncard_congr'
      ((negSpanningTreeSetsEquivTwoForest he₁).trans (negSpanningTreeSetsEquivTwoForest he₂).symm)
  simp [treeCurrent_def, hpos, hneg]

/-- The spanning 2-forest electric potential at a vertex `z`, proportional to the number of
`(a, b)`-separating spanning 2-forests placing `z` in `a`'s connected component. -/
noncomputable def treePotential (G : Graph α β) (a b : α) (I : ℝ) (z : α) : ℝ :=
  (I / (G.spanningTreeCount : ℝ)) *
    ({S ∈ twoForestSets G a b | (G.restrict S).Reachable a z}.ncard : ℝ)

theorem treePotential_def (G : Graph α β) (a b : α) (I : ℝ) (z : α) :
    treePotential G a b I z =
      (I / (G.spanningTreeCount : ℝ)) *
        ({S ∈ twoForestSets G a b | (G.restrict S).Reachable a z}.ncard : ℝ) := by
  rw [treePotential]

/-- **Discrete Ohm's law for `treeCurrent`**: for any edge `e` linking `u` and `v`,
`treeCurrent G a b I e u v = treePotential G a b I u - treePotential G a b I v`. -/
theorem treeCurrent_eq_treePotential_sub [Finite E(G)] (he : G.IsLink e u v) :
    treeCurrent G a b I e u v = treePotential G a b I u - treePotential G a b I v := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have h2Ffin : (twoForestSets G a b).Finite := hEfin.powerset.subset fun _ hS ↦ hS.1
  let FFin := h2Ffin.toFinset
  have hcard_eq : ∀ P : Set β → Prop,
      ({S ∈ twoForestSets G a b | P S}.ncard : ℝ) =
        ∑ S ∈ FFin, @ite ℝ (P S) (Classical.propDecidable _) 1 0 := fun P ↦ by
    have hsub : {S ∈ twoForestSets G a b | P S} ⊆ twoForestSets G a b := fun _ h ↦ h.1
    have hPfin : {S ∈ twoForestSets G a b | P S}.Finite := h2Ffin.subset hsub
    rw [Set.ncard_eq_toFinset_card _ hPfin, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_subset (fun S hS ↦ h2Ffin.mem_toFinset.mpr
        (hPfin.mem_toFinset.mp hS).1)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hP : P S := (hPfin.mem_toFinset.mp hS).2
      simp [hP]
    · intro S hS hnot
      have hnotP : ¬ P S := fun hP ↦
        hnot (hPfin.mem_toFinset.mpr ⟨h2Ffin.mem_toFinset.mp hS, hP⟩)
      simp [hnotP]
  have hpos_card : (tauPos G a b e u v : ℝ) =
      ∑ S ∈ FFin,
        @ite ℝ ((G.restrict S).Reachable a u ∧ (G.restrict S).Reachable b v)
          (Classical.propDecidable _) 1 0 := by
    rw [tauPos_def, Set.ncard_congr' (posSpanningTreeSetsEquivTwoForest he), hcard_eq]
  have hneg_card : (tauNeg G a b e u v : ℝ) =
      ∑ S ∈ FFin,
        @ite ℝ ((G.restrict S).Reachable b u ∧ (G.restrict S).Reachable a v)
          (Classical.propDecidable _) 1 0 := by
    rw [tauNeg_def, Set.ncard_congr' (negSpanningTreeSetsEquivTwoForest he), hcard_eq]
  rw [treeCurrent_def, treePotential_def, treePotential_def, hpos_card, hneg_card,
    hcard_eq (fun S ↦ (G.restrict S).Reachable a u),
    hcard_eq (fun S ↦ (G.restrict S).Reachable a v), ← mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ S ∈ FFin,
          (@ite ℝ ((G.restrict S).Reachable a u ∧ (G.restrict S).Reachable b v)
              (Classical.propDecidable _) 1 0 -
            @ite ℝ ((G.restrict S).Reachable b u ∧ (G.restrict S).Reachable a v)
              (Classical.propDecidable _) 1 0) =
        ∑ S ∈ FFin,
          (@ite ℝ ((G.restrict S).Reachable a u) (Classical.propDecidable _) 1 0 -
            @ite ℝ ((G.restrict S).Reachable a v) (Classical.propDecidable _) 1 0) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS2 : S ∈ twoForestSets G a b := h2Ffin.mem_toFinset.mp hS
    have hu_split := hS2.2.2.2 u he.left_mem
    have hv_split := hS2.2.2.2 v he.right_mem
    by_cases hau : (G.restrict S).Reachable a u <;> by_cases hav : (G.restrict S).Reachable a v
    · have hnbu : ¬ (G.restrict S).Reachable b u := fun hbu ↦
        hS2.2.2.1 (hau.trans hbu.symm)
      have hnbv : ¬ (G.restrict S).Reachable b v := fun hbv ↦
        hS2.2.2.1 (hav.trans hbv.symm)
      simp [hau, hav, hnbu, hnbv]
    · have hbv : (G.restrict S).Reachable b v := hv_split.resolve_left hav
      have hnbu : ¬ (G.restrict S).Reachable b u := fun hbu ↦
        hS2.2.2.1 (hau.trans hbu.symm)
      simp [hau, hav, hbv, hnbu]
    · have hbu : (G.restrict S).Reachable b u := hu_split.resolve_left hau
      have hnbv : ¬ (G.restrict S).Reachable b v := fun hbv ↦
        hS2.2.2.1 (hav.trans hbv.symm)
      simp [hau, hav, hbu, hnbv]
    · have hbu : (G.restrict S).Reachable b u := hu_split.resolve_left hau
      have hbv : (G.restrict S).Reachable b v := hv_split.resolve_left hav
      simp [hau, hav, hbu, hbv]
  rw [hsum_eq]
  ring

/-- Signed sum of `treeCurrent` along the directed steps of a walk `p : G.Walk w₁ w₂`. -/
noncomputable def walkTreeCurrentSum (G : Graph α β) (a b : α) (I : ℝ) {w₁ w₂ : α} :
    G.Walk w₁ w₂ → ℝ
  | .nil => 0
  | @Graph.Walk.cons _ _ _ x y _ e _ q =>
      treeCurrent G a b I e x y + walkTreeCurrentSum G a b I q

@[simp]
theorem walkTreeCurrentSum_nil (G : Graph α β) (a b : α) (I : ℝ) (w : α) :
    walkTreeCurrentSum G a b I (.nil : G.Walk w w) = 0 := by
  rw [walkTreeCurrentSum]

@[simp]
theorem walkTreeCurrentSum_cons (G : Graph α β) (a b : α) (I : ℝ) {x y z : α} (e : β)
    (h : G.IsLink e x y) (q : G.Walk y z) :
    walkTreeCurrentSum G a b I (.cons e h q) =
      treeCurrent G a b I e x y + walkTreeCurrentSum G a b I q := by
  rw [walkTreeCurrentSum]

/-- Along any walk `p : G.Walk w₁ w₂`, the signed sum of `treeCurrent` telescopes to
`treePotential G a b I w₁ - treePotential G a b I w₂`. -/
theorem walkTreeCurrentSum_eq_treePotential_sub [Finite E(G)] {w₁ w₂ : α} (p : G.Walk w₁ w₂) :
    walkTreeCurrentSum G a b I p = treePotential G a b I w₁ - treePotential G a b I w₂ := by
  induction p with
  | nil => simp
  | @cons x y z e h q ih =>
    rw [walkTreeCurrentSum_cons, treeCurrent_eq_treePotential_sub h, ih]
    ring

/-- **Kirchhoff's Voltage Law (KVL, `trees.tex` line 756)**: around any closed walk
`p : G.Walk w w`, the signed sum of `treeCurrent` vanishes. -/
theorem kirchhoff_voltage_law_walk [Finite E(G)] {w : α} (p : G.Walk w w) :
    walkTreeCurrentSum G a b I p = 0 := by
  rw [walkTreeCurrentSum_eq_treePotential_sub, sub_self]

end SpanningTwoForestsAndKVL

/-! ### 4. Total Vertex-to-Vertex Current, Kirchhoff's Current Law, and Ohm's Law -/

section TotalCurrentAndKCL

variable {α : Type u} {β : Type v} {G : Graph α β} {a b : α} {I : ℝ}

/-- Total spanning-tree electrical current flowing from `x : V(G)` to `y : V(G)`, summed over all
edges linking `x` and `y`. -/
noncomputable def totalTreeCurrent (G : Graph α β) [Fintype E(G)] (a b : α) (I : ℝ)
    (x y : V(G)) : ℝ :=
  ∑ e : E(G), @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
    (treeCurrent G a b I e.1 x.1 y.1) 0

theorem totalTreeCurrent_def (G : Graph α β) [Fintype E(G)] (a b : α) (I : ℝ) (x y : V(G)) :
    totalTreeCurrent G a b I x y =
      ∑ e : E(G), @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
        (treeCurrent G a b I e.1 x.1 y.1) 0 := by
  rw [totalTreeCurrent]

/-- `totalTreeCurrent` is antisymmetric in `x` and `y`. -/
theorem totalTreeCurrent_skew (G : Graph α β) [Fintype E(G)] (a b : α) (I : ℝ) (x y : V(G)) :
    totalTreeCurrent G a b I x y = -totalTreeCurrent G a b I y x := by
  rw [totalTreeCurrent_def, totalTreeCurrent_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with hxy hyx hyx
  · exact treeCurrent_swap_endpoints G a b I e.1 y.1 x.1
  · exact (hyx hxy.symm).elim
  · exact (hxy hyx.symm).elim
  · simp

/-- `totalTreeCurrent` vanishes on the diagonal `x = y`. -/
@[simp]
theorem totalTreeCurrent_self (G : Graph α β) [Fintype E(G)] (a b : α) (I : ℝ) (x : V(G)) :
    totalTreeCurrent G a b I x x = 0 := by
  rw [totalTreeCurrent_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with hxx
  · exact treeCurrent_of_isLoopAt hxx
  · rfl

/-- On the canonical unit-resistor network `N := G.resistorNetwork (fun _ ↦ 1) _`,
`totalTreeCurrent G a b I` equals `N.ohmCurrent (fun x ↦ treePotential G a b I x.1)`. -/
theorem totalTreeCurrent_eq_ohmCurrent_treePotential (G : Graph α β) [Fintype E(G)] (a b : α)
    (I : ℝ) (x y : V(G)) :
    totalTreeCurrent G a b I x y =
      (G.resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).ohmCurrent
        (fun z ↦ treePotential G a b I z.1) x y := by
  classical
  let c1 : β → ℝ := fun _ ↦ 1
  have hc1 : ∀ e ∈ E(G), 0 ≤ c1 e := fun _ _ ↦ zero_le_one
  rw [ElectricalNetwork.ResistorNetwork.ohmCurrent_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Graph.resistorNetwork_conductance_self]
  · rw [totalTreeCurrent_def, Graph.resistorNetwork_conductance_of_ne G c1 hc1 hxy,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)), Finset.sum_mul]
    refine Finset.sum_nbij (s := (Finset.univ : Finset E(G)))
      (t := (Set.toFinite E(G)).toFinset) (fun e : E(G) ↦ e.1)
      (fun e _ ↦ (Set.toFinite E(G)).mem_toFinset.mpr e.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Set.toFinite E(G)).mem_toFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ ↦ ?_)
    split_ifs with hlk
    · simpa [c1] using treeCurrent_eq_treePotential_sub hlk
    · simp

/-- `totalTreeCurrent G a b I` is an oriented flow on the unit-resistor network of `G`. -/
theorem totalTreeCurrent_isFlow (G : Graph α β) [Fintype E(G)] (a b : α) (I : ℝ) :
    (G.resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).IsFlow
      (totalTreeCurrent G a b I) := by
  refine ⟨totalTreeCurrent_skew G a b I, fun x y h0 ↦ ?_⟩
  rw [totalTreeCurrent_eq_ohmCurrent_treePotential,
    ElectricalNetwork.ResistorNetwork.ohmCurrent_apply, h0, zero_mul]

private lemma stepSign_double_sum [Fintype V(G)] [Fintype E(G)] {T : Set β} (hTE : T ⊆ E(G))
    {u m : α} {e' : β} (he' : (G.restrict T).IsLink e' u m) (x : V(G)) :
    (∑ e : E(G), ∑ y : V(G),
      @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
        (stepSign e' u m e.1 x.1 y.1) 0) =
      @ite ℝ (x.1 = u) (Classical.propDecidable _) 1 0 -
        @ite ℝ (x.1 = m) (Classical.propDecidable _) 1 0 := by
  classical
  have he'mem : e' ∈ T ∧ G.IsLink e' u m := by simpa using he'
  have he'G : e' ∈ E(G) := hTE he'mem.1
  have he'link : G.IsLink e' u m := he'mem.2
  have huV : u ∈ V(G) := he'link.left_mem
  have hmV : m ∈ V(G) := he'link.right_mem
  rw [Finset.sum_eq_single ⟨e', he'G⟩
    (fun e _ hne ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hne' : e' ≠ e.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [stepSign, hne'])
    (by simp)]
  by_cases hxu : x.1 = u
  · by_cases hxm : x.1 = m
    · have hum : u = m := hxu.symm.trans hxm
      subst hum
      have h0 : ∀ y : V(G),
          @ite ℝ (G.IsLink e' x.1 y.1) (Classical.propDecidable _)
            (stepSign e' u u e' x.1 y.1) 0 = 0 := fun y ↦ by
        have hpq : (u = x.1 ∧ u = y.1) ↔ (u = y.1 ∧ u = x.1) := by tauto
        have hs : stepSign e' u u e' x.1 y.1 = 0 := by
          simp only [stepSign, true_and, eq_iff_iff.mpr hpq, sub_self]
        simp [hs]
      have hsum0 : (∑ y : V(G),
          @ite ℝ (G.IsLink e' x.1 y.1) (Classical.propDecidable _)
            (stepSign e' u u e' x.1 y.1) 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ h0 y
      rw [hsum0]
      simp [hxu]
    · have huv : u ≠ m := fun h ↦ hxm (hxu.trans h)
      rw [Finset.sum_eq_single ⟨m, hmV⟩
        (fun y _ hny ↦ by
          have hnym : m ≠ y.1 := fun h ↦ hny (Subtype.ext h.symm)
          simp [stepSign, hnym, Ne.symm hxm])
        (by simp)]
      simp [stepSign, hxu, huv, he'link]
  · by_cases hxm : x.1 = m
    · have huv : u ≠ m := fun h ↦ hxu (hxm.trans h.symm)
      rw [Finset.sum_eq_single ⟨u, huV⟩
        (fun y _ hny ↦ by
          have hnyu : u ≠ y.1 := fun h ↦ hny (Subtype.ext h.symm)
          simp [stepSign, Ne.symm hxu, hnyu])
        (by simp)]
      have he'link' : G.IsLink e' m u := he'link.symm
      simp [stepSign, hxm, huv.symm, he'link']
    · refine (Finset.sum_eq_zero fun y _ ↦ ?_).trans (by simp [hxu, hxm])
      simp [stepSign, Ne.symm hxu, Ne.symm hxm]

private lemma walkStepSum_double_sum_eq [Fintype V(G)] [Fintype E(G)] {T : Set β} (hTE : T ⊆ E(G))
    {w₁ w₂ : α} (p : (G.restrict T).Walk w₁ w₂) (x : V(G)) :
    (∑ e : E(G), ∑ y : V(G),
      @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
        (walkStepSum p (fun e' u m ↦ stepSign e' u m e.1 x.1 y.1)) 0) =
      @ite ℝ (x.1 = w₁) (Classical.propDecidable _) 1 0 -
        @ite ℝ (x.1 = w₂) (Classical.propDecidable _) 1 0 := by
  classical
  induction p with
  | nil => simp [walkStepSum]
  | @cons u m z e' he' q ih =>
    have hsplit :
        (∑ e : E(G), ∑ y : V(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            (stepSign e' u m e.1 x.1 y.1 +
              walkStepSum q (fun f a' b' ↦ stepSign f a' b' e.1 x.1 y.1)) 0) =
        (∑ e : E(G), ∑ y : V(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            (stepSign e' u m e.1 x.1 y.1) 0) +
        (∑ e : E(G), ∑ y : V(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            (walkStepSum q (fun f a' b' ↦ stepSign f a' b' e.1 x.1 y.1)) 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    simp only [walkStepSum]
    rw [hsplit, stepSign_double_sum hTE he' x, ih]
    ring

/-- **Kirchhoff's Current Law (KCL, `trees.tex` line 756)**: in a finite connected multigraph `G`,
the net outflow of `totalTreeCurrent G a b I` at vertex `x` equals `I` at `a`, `-I` at `b`, and `0`
at every intermediate vertex. -/
theorem kirchhoff_current_law (G : Graph α β) [Fintype V(G)] [Fintype E(G)] (hG : G.Connected)
    (ha : a ∈ V(G)) (hb : b ∈ V(G)) (I : ℝ) (x : V(G)) :
    ElectricalNetwork.flowDivergence (totalTreeCurrent G a b I) x =
      ElectricalNetwork.unitDemand ⟨a, ha⟩ ⟨b, hb⟩ x * I := by
  classical
  have hTfin : G.spanningTreeSets.Finite := G.finite_spanningTreeSets
  let TFin := hTfin.toFinset
  have hcard_eq : ∀ P : Set β → Prop,
      ({T ∈ G.spanningTreeSets | P T}.ncard : ℝ) =
        ∑ T ∈ TFin, @ite ℝ (P T) (Classical.propDecidable _) 1 0 := fun P ↦ by
    have hsub : {T ∈ G.spanningTreeSets | P T} ⊆ G.spanningTreeSets := fun _ h ↦ h.1
    have hPfin : {T ∈ G.spanningTreeSets | P T}.Finite := hTfin.subset hsub
    rw [Set.ncard_eq_toFinset_card _ hPfin, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_subset (fun T hT ↦ hTfin.mem_toFinset.mpr
        (hPfin.mem_toFinset.mp hT).1)]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hP : P T := (hPfin.mem_toFinset.mp hT).2
      simp [hP]
    · intro T hT hnot
      have hnotP : ¬ P T := fun hP ↦
        hnot (hPfin.mem_toFinset.mpr ⟨hTfin.mem_toFinset.mp hT, hP⟩)
      simp [hnotP]
  have htc_eq : ∀ (e : β) (u v : α),
      treeCurrent G a b I e u v =
        (I / (G.spanningTreeCount : ℝ)) * ∑ T ∈ TFin, treeEdgeSign G a b T e u v := fun e u v ↦ by
    have hpos_def : posSpanningTreeSets G a b e u v =
        {T ∈ G.spanningTreeSets | e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable u a ∧
          ((G.restrict T).deleteEdges {e}).Reachable v b} := rfl
    have hneg_def : negSpanningTreeSets G a b e u v =
        {T ∈ G.spanningTreeSets | e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable v a ∧
          ((G.restrict T).deleteEdges {e}).Reachable u b} := rfl
    rw [treeCurrent_def, tauPos_def, tauNeg_def, hpos_def, hneg_def,
      hcard_eq (fun T ↦ e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable u a ∧
        ((G.restrict T).deleteEdges {e}).Reachable v b),
      hcard_eq (fun T ↦ e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable v a ∧
        ((G.restrict T).deleteEdges {e}).Reachable u b),
      ← Finset.sum_sub_distrib]
    have hsum : ∑ T ∈ TFin,
        (@ite ℝ (e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable u a ∧
            ((G.restrict T).deleteEdges {e}).Reachable v b) (Classical.propDecidable _) 1 0 -
          @ite ℝ (e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable v a ∧
            ((G.restrict T).deleteEdges {e}).Reachable u b) (Classical.propDecidable _) 1 0) =
        ∑ T ∈ TFin, treeEdgeSign G a b T e u v := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hT2 : T ∈ G.spanningTreeSets := hTfin.mem_toFinset.mp hT
      have hiff1 : (e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable u a ∧
          ((G.restrict T).deleteEdges {e}).Reachable v b) ↔
          T ∈ posSpanningTreeSets G a b e u v :=
        ⟨fun h ↦ mem_posSpanningTreeSets_iff.mpr ⟨hT2, h⟩,
          fun h ↦ (mem_posSpanningTreeSets_iff.mp h).2⟩
      have hiff2 : (e ∈ T ∧ ((G.restrict T).deleteEdges {e}).Reachable v a ∧
          ((G.restrict T).deleteEdges {e}).Reachable u b) ↔
          T ∈ negSpanningTreeSets G a b e u v :=
        ⟨fun h ↦ mem_negSpanningTreeSets_iff.mpr ⟨hT2, h⟩,
          fun h ↦ (mem_negSpanningTreeSets_iff.mp h).2⟩
      simp only [treeEdgeSign]
      split_ifs <;> simp_all
    rw [hsum]
    ring
  rw [ElectricalNetwork.flowDivergence_apply]
  simp_rw [totalTreeCurrent_def, htc_eq]
  have hrearrange :
      (∑ y : V(G), ∑ e : E(G),
        @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
          ((I / (G.spanningTreeCount : ℝ)) * ∑ T ∈ TFin, treeEdgeSign G a b T e.1 x.1 y.1) 0) =
      (I / (G.spanningTreeCount : ℝ)) *
        ∑ T ∈ TFin, ∑ e : E(G), ∑ y : V(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            (treeEdgeSign G a b T e.1 x.1 y.1) 0 := by
    calc (∑ y : V(G), ∑ e : E(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            ((I / (G.spanningTreeCount : ℝ)) * ∑ T ∈ TFin, treeEdgeSign G a b T e.1 x.1 y.1) 0)
        = ∑ y : V(G), ∑ e : E(G), ∑ T ∈ TFin,
            (I / (G.spanningTreeCount : ℝ)) *
              @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
                (treeEdgeSign G a b T e.1 x.1 y.1) 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hlk : G.IsLink e.1 x.1 y.1 <;> simp [hlk, Finset.mul_sum]
      _ = ∑ y : V(G), ∑ T ∈ TFin, ∑ e : E(G),
            (I / (G.spanningTreeCount : ℝ)) *
              @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
                (treeEdgeSign G a b T e.1 x.1 y.1) 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      _ = ∑ T ∈ TFin, ∑ y : V(G), ∑ e : E(G),
            (I / (G.spanningTreeCount : ℝ)) *
              @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
                (treeEdgeSign G a b T e.1 x.1 y.1) 0 := Finset.sum_comm
      _ = (I / (G.spanningTreeCount : ℝ)) *
            ∑ T ∈ TFin, ∑ e : E(G), ∑ y : V(G),
              @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
                (treeEdgeSign G a b T e.1 x.1 y.1) 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_comm
  have htree_term : ∀ T ∈ TFin,
      (∑ e : E(G), ∑ y : V(G),
        @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
          (treeEdgeSign G a b T e.1 x.1 y.1) 0) =
        ElectricalNetwork.unitDemand ⟨a, ha⟩ ⟨b, hb⟩ x := by
    intro T hT
    have hT2 : T ∈ G.spanningTreeSets := hTfin.mem_toFinset.mp hT
    obtain ⟨p, hp, -⟩ := hT2.2.isTree.existsUnique_isPath (by simpa using ha) (by simpa using hb)
    have hmatch :
        (∑ e : E(G), ∑ y : V(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            (treeEdgeSign G a b T e.1 x.1 y.1) 0) =
        (∑ e : E(G), ∑ y : V(G),
          @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
            (walkStepSum p (fun e' u m ↦ stepSign e' u m e.1 x.1 y.1)) 0) := by
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hlk
      · by_cases heT : e.1 ∈ T
        · exact (walkStepSum_isPath_eq_treeEdgeSign hT2 p hp (by simp [heT, hlk])).symm
        · have hnotp : e.1 ∉ p.edges := fun hmem ↦ heT (p.edges_subset_edgeSet hmem).2
          have hnpos : T ∉ posSpanningTreeSets G a b e.1 x.1 y.1 := fun h ↦ heT h.2.1
          have hnneg : T ∉ negSpanningTreeSets G a b e.1 x.1 y.1 := fun h ↦ heT h.2.1
          rw [walkStepSum_eq_zero_of_notMem_edges p hnotp]
          simp only [treeEdgeSign, hnpos, hnneg, ↓reduceIte, sub_self]
      · rfl
    rw [hmatch, walkStepSum_double_sum_eq hT2.1 p x, ElectricalNetwork.unitDemand_def]
    simp [Subtype.ext_iff]
  have hsum_T : ∑ T ∈ TFin, ∑ e : E(G), ∑ y : V(G),
      @ite ℝ (G.IsLink e.1 x.1 y.1) (Classical.propDecidable _)
        (treeEdgeSign G a b T e.1 x.1 y.1) 0 =
      ∑ _T ∈ TFin, ElectricalNetwork.unitDemand ⟨a, ha⟩ ⟨b, hb⟩ x :=
    Finset.sum_congr rfl htree_term
  simp only [hrearrange, hsum_T, Finset.sum_const, nsmul_eq_mul]
  have hTcard : (TFin.card : ℝ) = (G.spanningTreeCount : ℝ) := by
    rw [Graph.spanningTreeCount_def, Set.ncard_eq_toFinset_card _ hTfin]
  have hpos : (G.spanningTreeCount : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr hG.spanningTreeCount_pos)
  rw [hTcard]
  field_simp

/-- Net outflow at the source terminal `a` equals `I` when `a ≠ b`. -/
theorem kirchhoff_current_law_source (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (hab : a ≠ b) (ha : a ∈ V(G)) (hb : b ∈ V(G)) (I : ℝ) :
    ElectricalNetwork.flowDivergence (totalTreeCurrent G a b I) ⟨a, ha⟩ = I := by
  have hab' : (⟨a, ha⟩ : V(G)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  rw [kirchhoff_current_law G hG ha hb I ⟨a, ha⟩,
    ElectricalNetwork.unitDemand_apply_left hab', one_mul]

/-- Net outflow at the sink terminal `b` equals `-I` when `a ≠ b`. -/
theorem kirchhoff_current_law_sink (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (hab : a ≠ b) (ha : a ∈ V(G)) (hb : b ∈ V(G)) (I : ℝ) :
    ElectricalNetwork.flowDivergence (totalTreeCurrent G a b I) ⟨b, hb⟩ = -I := by
  have hab' : (⟨a, ha⟩ : V(G)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  rw [kirchhoff_current_law G hG ha hb I ⟨b, hb⟩,
    ElectricalNetwork.unitDemand_apply_right hab', neg_one_mul]

/-- Net outflow at any non-terminal vertex `x` (`x.1 ≠ a`, `x.1 ≠ b`) equals `0`. -/
theorem kirchhoff_current_law_interior (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (ha : a ∈ V(G)) (hb : b ∈ V(G)) (I : ℝ) {x : V(G)}
    (hxa : x.1 ≠ a) (hxb : x.1 ≠ b) :
    ElectricalNetwork.flowDivergence (totalTreeCurrent G a b I) x = 0 := by
  have hxa' : x ≠ ⟨a, ha⟩ := fun h ↦ hxa (congrArg Subtype.val h)
  have hxb' : x ≠ ⟨b, hb⟩ := fun h ↦ hxb (congrArg Subtype.val h)
  rw [kirchhoff_current_law G hG ha hb I x,
    ElectricalNetwork.unitDemand_apply_of_ne hxa' hxb', zero_mul]

/-- For unit total current `I = 1`, `totalTreeCurrent G a b 1` is a unit `a`-to-`b` flow on the
canonical unit-resistor network of `G`. -/
theorem totalTreeCurrent_one_isUnitFlow (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (ha : a ∈ V(G)) (hb : b ∈ V(G)) :
    (G.resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).IsUnitFlow ⟨a, ha⟩ ⟨b, hb⟩
      (totalTreeCurrent G a b 1) := by
  rw [ElectricalNetwork.ResistorNetwork.isUnitFlow_def]
  refine ⟨totalTreeCurrent_isFlow G a b 1, fun x ↦ ?_⟩
  rw [kirchhoff_current_law G hG ha hb 1 x, mul_one]

/-- The spanning 2-forest potential `z ↦ treePotential G a b 1 z.1` is a unit `a`-to-`b` potential
on the canonical unit-resistor network of `G`. -/
theorem treePotential_one_isUnitPotential (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) (ha : a ∈ V(G)) (hb : b ∈ V(G)) :
    (G.resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).IsUnitPotential ⟨a, ha⟩ ⟨b, hb⟩
      (fun z ↦ treePotential G a b 1 z.1) := by
  have := Fintype.ofFinite E(G)
  rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_def]
  intro x
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
  have hflow := (totalTreeCurrent_one_isUnitFlow G hG ha hb).2 x
  rw [ElectricalNetwork.flowDivergence_apply] at hflow
  simpa only [totalTreeCurrent_eq_ohmCurrent_treePotential,
    ElectricalNetwork.ResistorNetwork.ohmCurrent_apply] using hflow

/-- **Equivalence with `ResistorNetwork.ohmCurrent` (`trees.tex` lines 741–756)**: for any unit
potential `φ` on the unit-resistor network `N := G.resistorNetwork (fun _ ↦ 1) _`, the
spanning-tree current `totalTreeCurrent G a b 1` coincides identically with `N.ohmCurrent φ`. -/
theorem totalTreeCurrent_eq_ohmCurrent (G : Graph α β) [Fintype V(G)] [Fintype E(G)]
    (hG : G.Connected) (ha : a ∈ V(G)) (hb : b ∈ V(G)) {φ : V(G) → ℝ}
    (hφ : (G.resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).IsUnitPotential
      ⟨a, ha⟩ ⟨b, hb⟩ φ) (x y : V(G)) :
    totalTreeCurrent G a b 1 x y =
      (G.resistorNetwork (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)).ohmCurrent φ x y := by
  rw [totalTreeCurrent_eq_ohmCurrent_treePotential]
  exact congrFun₂ ((treePotential_one_isUnitPotential G hG ha hb).ohmCurrent_eq hφ) x y

/-- **Effective resistance via spanning-tree current**: when a unit current source `I = 1` is
connected directly across the distinct endpoints `u, v` of an edge `ρ`, the current through `ρ`
equals `ℙ_G(ρ ∈ T) = R_eff(u, v)`. -/
theorem treeCurrent_eq_effectiveResistance_of_isLink (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) {ρ : β} {u v : α} (hρ : G.IsLink ρ u v) (huv : u ≠ v) :
    treeCurrent G u v 1 ρ u v =
      G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
        ⟨u, hρ.left_mem⟩ ⟨v, hρ.right_mem⟩ := by
  have hneg : tauNeg G u v ρ u v = 0 := by
    rw [tauNeg_def]
    have hemp : negSpanningTreeSets G u v ρ u v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro T ⟨hT, hρT, -, huv_del⟩
      have hlink : (G.restrict T).IsLink ρ u v := by simp [hρT, hρ]
      have hbridge : (G.restrict T).IsBridge ρ := hT.2.isTree.isForest.isBridge hlink.edge_mem
      exact hbridge.not_reachable_deleteEdges hlink huv_del
    rw [hemp, ncard_empty]
  have hpos_set : posSpanningTreeSets G u v ρ u v = {T ∈ G.spanningTreeSets | ρ ∈ T} := by
    ext T
    simp only [mem_posSpanningTreeSets_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hT, hρT, _, _⟩ ↦ ⟨hT, hρT⟩, fun ⟨hT, hρT⟩ ↦ ⟨hT, hρT, ?_, ?_⟩⟩
    · exact Graph.Reachable.refl (by simpa using hρ.left_mem)
    · exact Graph.Reachable.refl (by simpa using hρ.right_mem)
  rw [G.effectiveResistance_eq_spanningTreeProb hG hρ huv, Graph.spanningTreeProb_def,
    treeCurrent_def, tauPos_def, hpos_set, hneg]
  simp

end TotalCurrentAndKCL

end Papers.arxiv_1803_03749
