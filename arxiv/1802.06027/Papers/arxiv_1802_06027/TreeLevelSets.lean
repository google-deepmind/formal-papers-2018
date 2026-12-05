module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Rooted-Tree Level Sets and Tree Reconstruction

This module formalizes the rooted-tree combinatorics underlying topology identifiability for
radial power distribution networks (`arXiv:1802.06027v3`, Section II-A and Appendix): rooted leaves,
depth-indexed ancestors, level sets and their lowest-common-ancestor properties,
singleton-intersection characterizations of ancestors from leaf level sets, and uniqueness of
finite rooted trees given leaf level sets.

Rooted-tree depth is modeled by the graph distance `G.vertexLength o m` (`= G.dist o m =
(hG.ancestorFinset o m).card - 1`), so that the root `o` has depth `0` and the depth-`k` ancestor
`ancestorAt hG o m k` is indexed over `0 ≤ k ≤ G.vertexLength o m`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1802_06027`:

- Rooted leaves: `IsRootedLeaf`, `isRootedLeaf_def`, `isRootedLeaf_iff_children_eq_empty`,
  `isRootedLeaf_iff_sector_eq_singleton`, `isRootedLeaf_iff_isTerminalVertex_of_ne`,
  `not_isRootedLeaf_root_of_nontrivial`, `exists_rootedLeaf_descendant`, `rootedLeaves`,
  `rootedLeavesFinset`.
- Depth-`k` ancestors: `ancestorAt`, `ancestorAt_def`, `ancestorAt_zero`,
  `ancestorAt_vertexLength`, `isAncestor_ancestorAt`, `vertexLength_ancestorAt`,
  `ancestorAt_eq_of_isAncestor_of_vertexLength`, `ancestorAt_eq_iff`,
  `isChild_ancestorAt_succ`, `treeParent_ancestorAt_succ`, `adj_ancestorAt_succ`,
  `ancestorAt_of_isAncestor`, `ancestorAt_ancestorAt`, `ancestorAt_ne_root_of_pos`,
  `ancestorFinset_eq_image_ancestorAt`.
- Level sets and common-ancestor intersection: `levelSet`, `levelSet_def`, `levelSet_of_lt`,
  `levelSet_self`, `levelSet_of_gt`, `mem_levelSet_iff_of_lt`, `mem_levelSet_self_iff`,
  `mem_levelSet_imp_le`, `disjoint_levelSet`, `existsUnique_mem_levelSet`,
  `iUnion_levelSet_eq_univ`, `root_mem_levelSet_zero`, `isAncestor_inter_eq_of_mem_levelSet`,
  `ancestorFinset_inter_eq_of_mem_levelSet`, `ancestorSet_inter_levelSet_eq_singleton`.
- Level-set structural properties: `ancestorAt_mem_levelSet`, `vertexLength_gt_of_mem_levelSet_ne`,
  `mem_levelSet_and_vertexLength_eq_iff`, `ancestorAt_eq_of_mem_levelSet`,
  `levelSet_self_of_isRootedLeaf`.
- Leaf-level-set intersections and tree uniqueness:
  `iInter_levelSet_sector_inter_rootedLeaves_eq_singleton`,
  `eq_ancestorAt_iff_exists_iInter_levelSet_eq_singleton`,
  `eq_of_rootedLeaves_eq_of_levelSet_eq`, `rootedLeaves_eq_of_subset_levelSet_eq`,
  `eq_of_rootedLeaves_levelSet_eq`.
- Depth-indexing witness: `isTree_pathGraph_two`, `exists_no_vertex_card_ancestorFinset_eq_zero`.

## Source correspondence

Corresponds to `arXiv:1802.06027v3` (`Final_main.tex`):
- Section II-A: rooted leaves (`IsRootedLeaf`, `rootedLeaves`, `rootedLeavesFinset`) and
  depth-`k` ancestors (`ancestorAt`).
- Eq. (1): level sets (`levelSet`).
- Lemma 1: `ancestorAt_mem_levelSet`, `vertexLength_gt_of_mem_levelSet_ne`,
  `mem_levelSet_and_vertexLength_eq_iff`, `ancestorAt_eq_of_mem_levelSet`,
  `levelSet_self_of_isRootedLeaf`.
- Corollary 1: `iInter_levelSet_sector_inter_rootedLeaves_eq_singleton`.
- Lemma 3: `eq_ancestorAt_iff_exists_iInter_levelSet_eq_singleton`.
- Lemma 4: `eq_of_rootedLeaves_eq_of_levelSet_eq` (together with leaf-set recovery
  `rootedLeaves_eq_of_subset_levelSet_eq` and `eq_of_rootedLeaves_levelSet_eq`).

## Formalization notes

In `arXiv:1802.06027v3` (`Final_main.tex`, Section II-A), node depth is written as
`d_m := |A_m|` (with `m ∈ A_m`), while depth-indexed ancestors and level sets are simultaneously
indexed by `k = 0, ..., d_m`. Because `|A_u| = G.dist o u + 1 ≥ 1` for every vertex `u`, no vertex
has ancestor-set cardinality `0` (witnessed on `pathGraph 2` in
`exists_no_vertex_card_ancestorFinset_eq_zero`). Using the standard root-distance depth
`G.vertexLength o m = |A_m| - 1` makes the `0 ≤ k ≤ d_m` indexing consistent for all results.
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open SimpleGraph

/-! ### Rooted Leaves -/

section RootedLeaves

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex `m` of a rooted tree `(G, o)` is a *rooted leaf* if it has no children. -/
def IsRootedLeaf (hG : G.IsTree) (o m : V) : Prop :=
  hG.children o m = ∅

theorem isRootedLeaf_def (hG : G.IsTree) (o m : V) :
    IsRootedLeaf hG o m ↔ hG.children o m = ∅ := Iff.rfl

theorem isRootedLeaf_iff_children_eq_empty (hG : G.IsTree) {o m : V} :
    IsRootedLeaf hG o m ↔ hG.children o m = ∅ := Iff.rfl

/-- A vertex `m` is a rooted leaf in `(G, o)` iff its sector consists solely of `m`. -/
theorem isRootedLeaf_iff_sector_eq_singleton (hG : G.IsTree) {o m : V} :
    IsRootedLeaf hG o m ↔ hG.sector o m = {m} := by
  constructor
  · intro hm
    rw [hG.sector_eq_insert_biUnion_children o m, (isRootedLeaf_iff_children_eq_empty hG).mp hm]
    simp
  · intro hsec
    rw [isRootedLeaf_iff_children_eq_empty hG, Set.eq_empty_iff_forall_notMem]
    intro c hc
    have hc_mem : c ∈ hG.sector o m := hc.isAncestor
    rw [hsec, Set.mem_singleton_iff] at hc_mem
    exact hc.ne hc_mem.symm

/-- For any non-root vertex `m`, being a rooted leaf in `(G, o)` is equivalent to being a
terminal (unique-neighbor) vertex of `G`. -/
theorem isRootedLeaf_iff_isTerminalVertex_of_ne (hG : G.IsTree) {o m : V} (hm : m ≠ o) :
    IsRootedLeaf hG o m ↔ G.IsTerminalVertex m := by
  rw [isRootedLeaf_iff_children_eq_empty hG, isTerminalVertex_def]
  constructor
  · intro hch
    refine ⟨hG.treeParent o m, (hG.adj_treeParent hm).symm, fun u hu ↦ ?_⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hu with hchild | hpar
    · have : u ∈ hG.children o m := hchild
      rw [hch] at this
      exact this.elim
    · exact (hG.isAncestor_treeParent_of_isChild hpar).symm
  · rintro ⟨u, _, huniq⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro c hc
    have hcu : c = u := huniq c hc.adj
    have hpu : hG.treeParent o m = u := huniq (hG.treeParent o m) (hG.adj_treeParent hm).symm
    have hlen_c : G.vertexLength o c = G.vertexLength o m + 1 := hc.vertexLength_eq
    have hlen_p : G.vertexLength o (hG.treeParent o m) + 1 = G.vertexLength o m :=
      hG.vertexLength_treeParent_add_one hm
    rw [hcu, ← hpu] at hlen_c
    omega

/-- In a nontrivial rooted tree `(G, o)`, the root `o` is never a rooted leaf. -/
theorem not_isRootedLeaf_root_of_nontrivial [Nontrivial V] (hG : G.IsTree) (o : V) :
    ¬ IsRootedLeaf hG o o := by
  intro hleaf
  obtain ⟨v, hv⟩ := exists_ne o
  obtain ⟨c, ⟨hoc, _⟩, -⟩ :=
    (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := o) (v := v)).mp
      ⟨hG.isAncestor_root o v, hv⟩
  have hc : c ∈ hG.children o o := hoc
  rw [(isRootedLeaf_iff_children_eq_empty hG).mp hleaf] at hc
  exact hc

/-- In a finite rooted tree `(G, o)`, every vertex `u` has a rooted leaf in its sector. -/
theorem exists_rootedLeaf_descendant [Finite V] (hG : G.IsTree) (o u : V) :
    ∃ w ∈ hG.sector o u, IsRootedLeaf hG o w := by
  have hfin : (hG.sector o u).Finite := Set.toFinite _
  have hne : hfin.toFinset.Nonempty := ⟨u, hfin.mem_toFinset.mpr (hG.self_mem_sector o u)⟩
  obtain ⟨w, hw, hmax⟩ := hfin.toFinset.exists_max_image (G.vertexLength o) hne
  have hw_sec : w ∈ hG.sector o u := hfin.mem_toFinset.mp hw
  refine ⟨w, hw_sec, ?_⟩
  rw [isRootedLeaf_iff_children_eq_empty hG, Set.eq_empty_iff_forall_notMem]
  intro c hc
  have hc_mem : c ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (hG.isAncestor_trans hw_sec hc.isAncestor)
  have hlen : G.vertexLength o c = G.vertexLength o w + 1 := hc.vertexLength_eq
  have hle : G.vertexLength o c ≤ G.vertexLength o w := hmax c hc_mem
  omega

/-- The set of rooted leaves of `(G, o)`. -/
def rootedLeaves (hG : G.IsTree) (o : V) : Set V :=
  {m | IsRootedLeaf hG o m}

theorem rootedLeaves_def (hG : G.IsTree) (o : V) :
    rootedLeaves hG o = {m | IsRootedLeaf hG o m} := rfl

@[simp, grind =]
theorem mem_rootedLeaves_iff (hG : G.IsTree) {o m : V} :
    m ∈ rootedLeaves hG o ↔ IsRootedLeaf hG o m := Iff.rfl

/-- The finite set of rooted leaves of `(G, o)` when the vertex type is finite (`Fintype V`). -/
noncomputable def rootedLeavesFinset (hG : G.IsTree) [Fintype V] (o : V) : Finset V :=
  (Set.toFinite (rootedLeaves hG o)).toFinset

theorem rootedLeavesFinset_def (hG : G.IsTree) [Fintype V] (o : V) :
    rootedLeavesFinset hG o = (Set.toFinite (rootedLeaves hG o)).toFinset := rfl

@[simp, grind =]
theorem mem_rootedLeavesFinset_iff (hG : G.IsTree) [Fintype V] {o m : V} :
    m ∈ rootedLeavesFinset hG o ↔ IsRootedLeaf hG o m :=
  Set.Finite.mem_toFinset _

@[simp, norm_cast]
theorem coe_rootedLeavesFinset (hG : G.IsTree) [Fintype V] (o : V) :
    (rootedLeavesFinset hG o : Set V) = rootedLeaves hG o :=
  Set.Finite.coe_toFinset _

end RootedLeaves

/-! ### Depth-Indexed Ancestors -/

section AncestorAt

variable {V : Type*} {G : SimpleGraph V}

/-- The `k`-th vertex along the unique path from the root `o` to `m` in `(G, o)`. For
`k ≤ G.vertexLength o m`, this is the unique ancestor of `m` at depth `k`; for
`G.vertexLength o m ≤ k`, it equals `m`. -/
noncomputable def ancestorAt (hG : G.IsTree) (o m : V) (k : ℕ) : V :=
  (hG.uniquePath o m).getVert k

theorem ancestorAt_def (hG : G.IsTree) (o m : V) (k : ℕ) :
    ancestorAt hG o m k = (hG.uniquePath o m).getVert k := rfl

@[simp]
theorem ancestorAt_zero (hG : G.IsTree) (o m : V) :
    ancestorAt hG o m 0 = o :=
  (hG.uniquePath o m).getVert_zero

theorem ancestorAt_of_vertexLength_le (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : G.vertexLength o m ≤ k) : ancestorAt hG o m k = m := by
  rw [ancestorAt_def]
  exact (hG.uniquePath o m).getVert_of_length_le
    (by rw [hG.uniquePath_length_eq_dist, ← vertexLength_def]; exact hk)

@[simp]
theorem ancestorAt_vertexLength (hG : G.IsTree) (o m : V) :
    ancestorAt hG o m (G.vertexLength o m) = m :=
  ancestorAt_of_vertexLength_le hG le_rfl

/-- Every depth-indexed vertex `hG.ancestorAt o m k` is an ancestor of `m`. -/
theorem isAncestor_ancestorAt (hG : G.IsTree) (o m : V) (k : ℕ) :
    hG.IsAncestor o (ancestorAt hG o m k) m := by
  rw [IsTree.isAncestor_def, ancestorAt_def]
  exact (hG.uniquePath o m).getVert_mem_support k

/-- Any ancestor `u` of `m` at depth `k` coincides with `hG.ancestorAt o m k`. -/
theorem ancestorAt_eq_of_isAncestor_of_vertexLength (hG : G.IsTree) {o u m : V} {k : ℕ}
    (hu : hG.IsAncestor o u m) (hk : G.vertexLength o u = k) :
    ancestorAt hG o m k = u := by
  classical
  have hu' : u ∈ (hG.uniquePath o m).support := (hG.isAncestor_def o u m).mp hu
  have htake : (hG.uniquePath o m).takeUntil u hu' = hG.uniquePath o u :=
    hG.uniquePath_eq_of_isPath ((hG.uniquePath_isPath o m).takeUntil hu')
  have hlen : ((hG.uniquePath o m).takeUntil u hu').length = k := by
    rw [htake, hG.uniquePath_length_eq_dist, ← vertexLength_def, hk]
  rw [ancestorAt_def, ← hlen]
  exact (hG.uniquePath o m).getVert_length_takeUntil hu'

/-- For `k ≤ G.vertexLength o m`, the depth of `hG.ancestorAt o m k` is `k`. -/
theorem vertexLength_ancestorAt (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : k ≤ G.vertexLength o m) : G.vertexLength o (ancestorAt hG o m k) = k := by
  have hu : hG.IsAncestor o (ancestorAt hG o m k) m := isAncestor_ancestorAt hG o m k
  have hlen_le : G.vertexLength o (ancestorAt hG o m k) ≤ (hG.uniquePath o m).length := by
    rw [hG.uniquePath_length_eq_dist, ← vertexLength_def]
    exact hG.vertexLength_le_of_isAncestor hu
  have hk_le : k ≤ (hG.uniquePath o m).length := by
    rw [hG.uniquePath_length_eq_dist, ← vertexLength_def]
    exact hk
  have heq : (hG.uniquePath o m).getVert (G.vertexLength o (ancestorAt hG o m k)) =
      (hG.uniquePath o m).getVert k :=
    ancestorAt_eq_of_isAncestor_of_vertexLength hG hu rfl
  exact (hG.uniquePath_isPath o m).getVert_injOn hlen_le hk_le heq

/-- Characterization of `hG.ancestorAt o m k` for `k ≤ G.vertexLength o m`: it is the unique
ancestor of `m` at depth `k`. -/
theorem ancestorAt_eq_iff (hG : G.IsTree) {o u m : V} {k : ℕ}
    (hk : k ≤ G.vertexLength o m) :
    ancestorAt hG o m k = u ↔ hG.IsAncestor o u m ∧ G.vertexLength o u = k := by
  constructor
  · rintro rfl
    exact ⟨isAncestor_ancestorAt hG o m k, vertexLength_ancestorAt hG hk⟩
  · rintro ⟨hu, hlen⟩
    exact ancestorAt_eq_of_isAncestor_of_vertexLength hG hu hlen

/-- Consecutive ancestors along the unique path from `o` to `m` are adjacent in `G`. -/
theorem adj_ancestorAt_succ (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : k < G.vertexLength o m) :
    G.Adj (ancestorAt hG o m k) (ancestorAt hG o m (k + 1)) := by
  rw [ancestorAt_def, ancestorAt_def]
  exact (hG.uniquePath o m).adj_getVert_succ
    (by rw [hG.uniquePath_length_eq_dist, ← vertexLength_def]; exact hk)

/-- Along the unique path from `o` to `m`, `hG.ancestorAt o m (k + 1)` is a child of
`hG.ancestorAt o m k` whenever `k < G.vertexLength o m`. -/
theorem isChild_ancestorAt_succ (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : k < G.vertexLength o m) :
    hG.IsChild o (ancestorAt hG o m k) (ancestorAt hG o m (k + 1)) := by
  rw [hG.isChild_iff_adj_and_dist_eq]
  refine ⟨adj_ancestorAt_succ hG hk, ?_⟩
  rw [← vertexLength_def, ← vertexLength_def,
    vertexLength_ancestorAt hG hk, vertexLength_ancestorAt hG hk.le]

/-- Along the unique path from `o` to `m`, the parent of `hG.ancestorAt o m (k + 1)` is
`hG.ancestorAt o m k` whenever `k < G.vertexLength o m`. -/
theorem treeParent_ancestorAt_succ (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : k < G.vertexLength o m) :
    hG.treeParent o (ancestorAt hG o m (k + 1)) = ancestorAt hG o m k :=
  hG.isAncestor_treeParent_of_isChild (isChild_ancestorAt_succ hG hk)

/-- If `u` is an ancestor of `m` and `k ≤ G.vertexLength o u`, then `u` and `m` share the same
depth-`k` ancestor. -/
theorem ancestorAt_of_isAncestor (hG : G.IsTree) {o u m : V} {k : ℕ}
    (hu : hG.IsAncestor o u m) (hk : k ≤ G.vertexLength o u) :
    ancestorAt hG o u k = ancestorAt hG o m k :=
  (ancestorAt_eq_of_isAncestor_of_vertexLength hG
    (hG.isAncestor_trans (isAncestor_ancestorAt hG o u k) hu)
    (vertexLength_ancestorAt hG hk)).symm

/-- Taking the depth-`j` ancestor of the depth-`k` ancestor of `m` yields the depth-`j` ancestor
of `m` whenever `j ≤ k`. -/
theorem ancestorAt_ancestorAt (hG : G.IsTree) {o m : V} {j k : ℕ} (hjk : j ≤ k) :
    ancestorAt hG o (ancestorAt hG o m k) j = ancestorAt hG o m j := by
  by_cases hk : k ≤ G.vertexLength o m
  · exact ancestorAt_of_isAncestor hG (isAncestor_ancestorAt hG o m k)
      (by rwa [vertexLength_ancestorAt hG hk])
  · have hm : ancestorAt hG o m k = m := ancestorAt_of_vertexLength_le hG (Nat.le_of_not_le hk)
    rw [hm]

/-- For `j ≤ k`, `hG.ancestorAt o m j` is an ancestor of `hG.ancestorAt o m k`. -/
theorem isAncestor_ancestorAt_of_le (hG : G.IsTree) {o m : V} {j k : ℕ} (hjk : j ≤ k) :
    hG.IsAncestor o (ancestorAt hG o m j) (ancestorAt hG o m k) := by
  rw [← ancestorAt_ancestorAt hG hjk]
  exact isAncestor_ancestorAt hG o (ancestorAt hG o m k) j

/-- Every positive-depth ancestor `hG.ancestorAt o m k` with `0 < k ≤ G.vertexLength o m` is
distinct from the root `o`. -/
theorem ancestorAt_ne_root_of_pos (hG : G.IsTree) {o m : V} {k : ℕ}
    (hpos : 0 < k) (hk : k ≤ G.vertexLength o m) : ancestorAt hG o m k ≠ o := by
  intro heq
  have hlen := vertexLength_ancestorAt hG hk
  rw [heq, vertexLength_self] at hlen
  omega

/-- The ancestor finset of `m` is the image of `{0, ..., G.vertexLength o m}` under
`hG.ancestorAt o m`. -/
theorem ancestorFinset_eq_image_ancestorAt (hG : G.IsTree) [DecidableEq V] (o m : V) :
    hG.ancestorFinset o m = (Finset.range (G.vertexLength o m + 1)).image (ancestorAt hG o m) := by
  ext u
  simp only [IsTree.mem_ancestorFinset_iff, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · intro hu
    exact ⟨G.vertexLength o u, hG.vertexLength_le_of_isAncestor hu,
      ancestorAt_eq_of_isAncestor_of_vertexLength hG hu rfl⟩
  · rintro ⟨k, _, rfl⟩
    exact isAncestor_ancestorAt hG o m k

end AncestorAt

/-! ### Level Sets and Common-Ancestor Intersection -/

section LevelSets

variable {V : Type*} {G : SimpleGraph V}

/-- The `k`-th level set of vertex `m` in the rooted tree `(G, o)`: for `k < G.vertexLength o m`,
the sector of `hG.ancestorAt o m k` minus the sector of `hG.ancestorAt o m (k + 1)`; for
`k = G.vertexLength o m`, the sector of `m`; and `∅` for `G.vertexLength o m < k`. -/
noncomputable def levelSet (hG : G.IsTree) (o m : V) (k : ℕ) : Set V :=
  if k < G.vertexLength o m then
    hG.sector o (ancestorAt hG o m k) \ hG.sector o (ancestorAt hG o m (k + 1))
  else if k = G.vertexLength o m then
    hG.sector o m
  else
    ∅

theorem levelSet_def (hG : G.IsTree) (o m : V) (k : ℕ) :
    levelSet hG o m k =
      if k < G.vertexLength o m then
        hG.sector o (ancestorAt hG o m k) \ hG.sector o (ancestorAt hG o m (k + 1))
      else if k = G.vertexLength o m then
        hG.sector o m
      else
        ∅ := rfl

theorem levelSet_of_lt (hG : G.IsTree) {o m : V} {k : ℕ} (hk : k < G.vertexLength o m) :
    levelSet hG o m k =
      hG.sector o (ancestorAt hG o m k) \ hG.sector o (ancestorAt hG o m (k + 1)) := by
  simp only [levelSet_def, hk, ↓reduceIte]

@[simp]
theorem levelSet_self (hG : G.IsTree) (o m : V) :
    levelSet hG o m (G.vertexLength o m) = hG.sector o m := by
  simp only [levelSet_def, lt_irrefl, ↓reduceIte]

theorem levelSet_of_gt (hG : G.IsTree) {o m : V} {k : ℕ} (hk : G.vertexLength o m < k) :
    levelSet hG o m k = ∅ := by
  simp only [levelSet_def, not_lt.mpr hk.le, ne_of_gt hk, ↓reduceIte]

theorem mem_levelSet_iff_of_lt (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hk : k < G.vertexLength o m) :
    n ∈ levelSet hG o m k ↔
      hG.IsAncestor o (ancestorAt hG o m k) n ∧
        ¬ hG.IsAncestor o (ancestorAt hG o m (k + 1)) n := by
  rw [levelSet_of_lt hG hk, Set.mem_sdiff, IsTree.mem_sector_iff, IsTree.mem_sector_iff]

theorem mem_levelSet_self_iff (hG : G.IsTree) {o m n : V} :
    n ∈ levelSet hG o m (G.vertexLength o m) ↔ hG.IsAncestor o m n := by
  rw [levelSet_self hG, IsTree.mem_sector_iff]

/-- Membership in `hG.levelSet o m k` implies `k ≤ G.vertexLength o m`. -/
theorem mem_levelSet_imp_le (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hn : n ∈ levelSet hG o m k) : k ≤ G.vertexLength o m := by
  by_contra hlt
  rw [levelSet_of_gt hG (not_le.mp hlt)] at hn
  exact hn

/-- Every vertex in `hG.levelSet o m k` is a descendant of `hG.ancestorAt o m k`. -/
theorem mem_levelSet_imp_isAncestor (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hn : n ∈ levelSet hG o m k) : hG.IsAncestor o (ancestorAt hG o m k) n := by
  rcases (mem_levelSet_imp_le hG hn).lt_or_eq with hlt | rfl
  · exact ((mem_levelSet_iff_of_lt hG hlt).mp hn).1
  · rw [ancestorAt_vertexLength hG]
    exact (mem_levelSet_self_iff hG).mp hn

/-- Distinct level sets of the same vertex `m` are pairwise disjoint. -/
theorem disjoint_levelSet (hG : G.IsTree) (o m : V) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (levelSet hG o m j) (levelSet hG o m k) := by
  have hlt_disj : ∀ {a b : ℕ}, a < b → Disjoint (levelSet hG o m a) (levelSet hG o m b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro n hna hnb
    have hb_le : b ≤ G.vertexLength o m := mem_levelSet_imp_le hG hnb
    have ha_lt : a < G.vertexLength o m := lt_of_lt_of_le hab hb_le
    have hnot : ¬ hG.IsAncestor o (ancestorAt hG o m (a + 1)) n :=
      ((mem_levelSet_iff_of_lt hG ha_lt).mp hna).2
    exact hnot (hG.isAncestor_trans (isAncestor_ancestorAt_of_le hG hab)
      (mem_levelSet_imp_isAncestor hG hnb))
  rcases hjk.lt_or_gt with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- Every vertex `n` belongs to `hG.levelSet o m k` for a unique level `k`. -/
theorem existsUnique_mem_levelSet (hG : G.IsTree) (o m n : V) :
    ∃! k : ℕ, n ∈ levelSet hG o m k := by
  classical
  let S : Finset ℕ := (Finset.range (G.vertexLength o m + 1)).filter
    fun k ↦ hG.IsAncestor o (ancestorAt hG o m k) n
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
      ancestorAt_zero]
    exact hG.isAncestor_root o n
  let k : ℕ := S.max' ⟨0, h0⟩
  have hk_mem : k ∈ S := Finset.max'_mem S ⟨0, h0⟩
  simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hk_mem
  have hnk : n ∈ levelSet hG o m k := by
    rcases hk_mem.1.lt_or_eq with hlt | heq
    · rw [mem_levelSet_iff_of_lt hG hlt]
      refine ⟨hk_mem.2, fun hsucc ↦ ?_⟩
      have hsucc_mem : k + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨hlt, hsucc⟩
      have hle : k + 1 ≤ k := Finset.le_max' S (k + 1) hsucc_mem
      omega
    · rw [heq, mem_levelSet_self_iff hG]
      simpa [heq] using hk_mem.2
  refine ⟨k, hnk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_levelSet hG o m hne) hj hnk

/-- The level sets of `m` cover the entire vertex set. -/
theorem iUnion_levelSet_eq_univ (hG : G.IsTree) (o m : V) :
    (⋃ k : ℕ, levelSet hG o m k) = Set.univ := by
  ext n
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact (existsUnique_mem_levelSet hG o m n).exists

/-- The root `o` always belongs to the `0`-th level set of any vertex `m`. -/
theorem root_mem_levelSet_zero (hG : G.IsTree) (o m : V) :
    o ∈ levelSet hG o m 0 := by
  by_cases hpos : 0 < G.vertexLength o m
  · rw [mem_levelSet_iff_of_lt hG hpos, ancestorAt_zero hG]
    refine ⟨hG.isAncestor_refl o o, fun hanc ↦ ?_⟩
    exact ancestorAt_ne_root_of_pos hG Nat.zero_lt_one hpos
      (hG.isAncestor_root_iff.mp hanc)
  · have hzero : G.vertexLength o m = 0 := Nat.eq_zero_of_not_pos hpos
    have hmo : m = o := hG.vertexLength_eq_zero_iff.mp hzero
    rw [← hzero, mem_levelSet_self_iff hG, hmo]
    exact hG.isAncestor_refl o o

/-- Lowest-common-ancestor characterization of level sets: if `n ∈ hG.levelSet o m k`, then the
common ancestors of `m` and `n` are precisely the ancestors of `hG.ancestorAt o m k`. -/
theorem isAncestor_inter_eq_of_mem_levelSet (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hn : n ∈ levelSet hG o m k) (u : V) :
    (hG.IsAncestor o u m ∧ hG.IsAncestor o u n) ↔ hG.IsAncestor o u (ancestorAt hG o m k) := by
  constructor
  · rintro ⟨hum, hun⟩
    have hu_eq : ancestorAt hG o m (G.vertexLength o u) = u :=
      ancestorAt_eq_of_isAncestor_of_vertexLength hG hum rfl
    have hle : G.vertexLength o u ≤ k := by
      by_contra hgt
      have hkj : k < G.vertexLength o u := not_le.mp hgt
      have hkm : k < G.vertexLength o m :=
        lt_of_lt_of_le hkj (hG.vertexLength_le_of_isAncestor hum)
      have hnot : ¬ hG.IsAncestor o (ancestorAt hG o m (k + 1)) n :=
        ((mem_levelSet_iff_of_lt hG hkm).mp hn).2
      have hanc_u : hG.IsAncestor o (ancestorAt hG o m (k + 1)) u := by
        rw [← hu_eq]
        exact isAncestor_ancestorAt_of_le hG hkj
      exact hnot (hG.isAncestor_trans hanc_u hun)
    rw [← hu_eq]
    exact isAncestor_ancestorAt_of_le hG hle
  · intro hu
    exact ⟨hG.isAncestor_trans hu (isAncestor_ancestorAt hG o m k),
      hG.isAncestor_trans hu (mem_levelSet_imp_isAncestor hG hn)⟩

/-- Finite-set form of the common-ancestor identity for level sets: if `n ∈ hG.levelSet o m k`,
then `hG.ancestorFinset o m ∩ hG.ancestorFinset o n = hG.ancestorFinset o (hG.ancestorAt o m k)`. -/
theorem ancestorFinset_inter_eq_of_mem_levelSet (hG : G.IsTree) [DecidableEq V]
    {o m n : V} {k : ℕ} (hn : n ∈ levelSet hG o m k) :
    hG.ancestorFinset o m ∩ hG.ancestorFinset o n = hG.ancestorFinset o (ancestorAt hG o m k) := by
  ext u
  simp only [Finset.mem_inter, IsTree.mem_ancestorFinset_iff]
  exact isAncestor_inter_eq_of_mem_levelSet hG hn u

/-! ### Level-Set Structural Properties -/

/-- For `k ≤ G.vertexLength o m`, the depth-`k` ancestor `hG.ancestorAt o m k` lies in
`hG.levelSet o m k`. -/
theorem ancestorAt_mem_levelSet (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : k ≤ G.vertexLength o m) : ancestorAt hG o m k ∈ levelSet hG o m k := by
  rcases hk.lt_or_eq with hlt | rfl
  · rw [mem_levelSet_iff_of_lt hG hlt]
    refine ⟨hG.isAncestor_refl o _, fun hanc ↦ ?_⟩
    have hle := hG.vertexLength_le_of_isAncestor hanc
    rw [vertexLength_ancestorAt hG hlt, vertexLength_ancestorAt hG hlt.le] at hle
    omega
  · rw [mem_levelSet_self_iff hG, ancestorAt_vertexLength hG]
    exact hG.isAncestor_refl o m

/-- For `k ≤ G.vertexLength o m`, the unique ancestor of `m` lying in `hG.levelSet o m k` is
`hG.ancestorAt o m k`. -/
theorem ancestorSet_inter_levelSet_eq_singleton (hG : G.IsTree) {o m : V} {k : ℕ}
    (hk : k ≤ G.vertexLength o m) :
    {u | hG.IsAncestor o u m} ∩ levelSet hG o m k = {ancestorAt hG o m k} := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hum, hul⟩
    have h1 : hG.IsAncestor o u (ancestorAt hG o m k) :=
      (isAncestor_inter_eq_of_mem_levelSet hG hul u).mp ⟨hum, hG.isAncestor_refl o u⟩
    have h2 : hG.IsAncestor o (ancestorAt hG o m k) u := mem_levelSet_imp_isAncestor hG hul
    exact hG.isAncestor_antisymm h1 h2
  · rintro rfl
    exact ⟨isAncestor_ancestorAt hG o m k, ancestorAt_mem_levelSet hG hk⟩

/-- Every vertex in `hG.levelSet o m k` other than `hG.ancestorAt o m k` has depth strictly
greater than `k`. -/
theorem vertexLength_gt_of_mem_levelSet_ne (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hn : n ∈ levelSet hG o m k) (hne : n ≠ ancestorAt hG o m k) :
    k < G.vertexLength o n := by
  have hk : k ≤ G.vertexLength o m := mem_levelSet_imp_le hG hn
  have hlt := hG.vertexLength_lt_of_isAncestor_ne (mem_levelSet_imp_isAncestor hG hn) hne.symm
  rwa [vertexLength_ancestorAt hG hk] at hlt

/-- For `k ≤ G.vertexLength o m`, `hG.ancestorAt o m k` is the unique vertex in `hG.levelSet o m k`
at depth `k`. -/
theorem mem_levelSet_and_vertexLength_eq_iff (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hk : k ≤ G.vertexLength o m) :
    n ∈ levelSet hG o m k ∧ G.vertexLength o n = k ↔ n = ancestorAt hG o m k := by
  constructor
  · rintro ⟨hn, hlen⟩
    by_contra hne
    have hgt := vertexLength_gt_of_mem_levelSet_ne hG hn hne
    omega
  · rintro rfl
    exact ⟨ancestorAt_mem_levelSet hG hk, vertexLength_ancestorAt hG hk⟩

/-- Every vertex `n ∈ hG.levelSet o m k` has depth at least `k`, shares the depth-`k` ancestor
`hG.ancestorAt o n k = hG.ancestorAt o m k`, and this common ancestor lies in
`hG.levelSet o m k`. -/
theorem ancestorAt_eq_of_mem_levelSet (hG : G.IsTree) {o m n : V} {k : ℕ}
    (hn : n ∈ levelSet hG o m k) :
    k ≤ G.vertexLength o n ∧ ancestorAt hG o n k = ancestorAt hG o m k ∧
      ancestorAt hG o n k ∈ levelSet hG o m k := by
  have hk : k ≤ G.vertexLength o m := mem_levelSet_imp_le hG hn
  have hanc : hG.IsAncestor o (ancestorAt hG o m k) n := mem_levelSet_imp_isAncestor hG hn
  have hlen : G.vertexLength o (ancestorAt hG o m k) = k := vertexLength_ancestorAt hG hk
  have hkn : k ≤ G.vertexLength o n := hlen ▸ hG.vertexLength_le_of_isAncestor hanc
  have heq : ancestorAt hG o n k = ancestorAt hG o m k :=
    ancestorAt_eq_of_isAncestor_of_vertexLength hG hanc hlen
  exact ⟨hkn, heq, heq ▸ ancestorAt_mem_levelSet hG hk⟩

/-- For a rooted leaf `m`, its deepest level set `hG.levelSet o m (G.vertexLength o m)` is the
singleton `{m}`. -/
theorem levelSet_self_of_isRootedLeaf (hG : G.IsTree) {o m : V} (hm : IsRootedLeaf hG o m) :
    levelSet hG o m (G.vertexLength o m) = {m} := by
  rw [levelSet_self hG]
  exact (isRootedLeaf_iff_sector_eq_singleton hG).mp hm

end LevelSets

/-! ### Leaf-Level-Set Intersections and Tree Uniqueness -/

section TreeReconstruction

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite rooted tree `(G, o)`, any vertex `n` is the unique element in the intersection of
the depth-`(G.vertexLength o n)` level sets of all rooted leaves in its sector. -/
theorem iInter_levelSet_sector_inter_rootedLeaves_eq_singleton [Finite V]
    (hG : G.IsTree) (o n : V) :
    ({n} : Set V) =
      ⋂ w ∈ hG.sector o n ∩ rootedLeaves hG o, levelSet hG o w (G.vertexLength o n) := by
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff, IsTree.mem_sector_iff,
    mem_rootedLeaves_iff]
  constructor
  · rintro rfl w ⟨hxw, _⟩
    have hanc : ancestorAt hG o w (G.vertexLength o x) = x :=
      ancestorAt_eq_of_isAncestor_of_vertexLength hG hxw rfl
    have hmem := ancestorAt_mem_levelSet hG (hG.vertexLength_le_of_isAncestor hxw)
    rwa [hanc] at hmem
  · intro hx
    obtain ⟨w₀, hw₀_sec, hw₀_leaf⟩ := exists_rootedLeaf_descendant hG o n
    have hw₀_anc : ancestorAt hG o w₀ (G.vertexLength o n) = n :=
      ancestorAt_eq_of_isAncestor_of_vertexLength hG hw₀_sec rfl
    have hnx : hG.IsAncestor o n x := by
      rw [← hw₀_anc]
      exact mem_levelSet_imp_isAncestor hG (hx w₀ ⟨hw₀_sec, hw₀_leaf⟩)
    by_contra hne
    have hlt_x : G.vertexLength o n < G.vertexLength o x :=
      hG.vertexLength_lt_of_isAncestor_ne hnx (Ne.symm hne)
    obtain ⟨w₁, hw₁_sec, hw₁_leaf⟩ := exists_rootedLeaf_descendant hG o x
    have hnw₁ : hG.IsAncestor o n w₁ := hG.isAncestor_trans hnx hw₁_sec
    have hlt_w₁ : G.vertexLength o n < G.vertexLength o w₁ :=
      lt_of_lt_of_le hlt_x (hG.vertexLength_le_of_isAncestor hw₁_sec)
    have hnot : ¬ hG.IsAncestor o (ancestorAt hG o w₁ (G.vertexLength o n + 1)) x :=
      ((mem_levelSet_iff_of_lt hG hlt_w₁).mp (hx w₁ ⟨hnw₁, hw₁_leaf⟩)).2
    have heq_anc : ancestorAt hG o x (G.vertexLength o n + 1) =
        ancestorAt hG o w₁ (G.vertexLength o n + 1) :=
      ancestorAt_of_isAncestor hG hw₁_sec hlt_x
    exact hnot (heq_anc ▸ isAncestor_ancestorAt hG o x (G.vertexLength o n + 1))

/-- In a finite rooted tree `(G, o)`, a vertex `n` is the depth-`k` ancestor of a rooted leaf `m`
(with `k ≤ G.vertexLength o m`) iff there exists a set of rooted leaves `W` containing `m` whose
`k`-th level sets intersect in the singleton `{n}`. -/
theorem eq_ancestorAt_iff_exists_iInter_levelSet_eq_singleton [Finite V]
    (hG : G.IsTree) {o m n : V} {k : ℕ} (hm : m ∈ rootedLeaves hG o) (hk : k ≤ G.vertexLength o m) :
    n = ancestorAt hG o m k ↔
      ∃ W : Set V, W ⊆ rootedLeaves hG o ∧ m ∈ W ∧
        ({n} : Set V) = ⋂ w ∈ W, levelSet hG o w k := by
  constructor
  · rintro rfl
    refine ⟨hG.sector o (ancestorAt hG o m k) ∩ rootedLeaves hG o, Set.inter_subset_right,
      ⟨isAncestor_ancestorAt hG o m k, hm⟩, ?_⟩
    have hlen : G.vertexLength o (ancestorAt hG o m k) = k := vertexLength_ancestorAt hG hk
    simpa only [hlen] using
      iInter_levelSet_sector_inter_rootedLeaves_eq_singleton hG o (ancestorAt hG o m k)
  · rintro ⟨W, _, hmW, hEq⟩
    by_contra hne
    have hmem : ∀ w ∈ W, n ∈ levelSet hG o w k := by
      have hn_in : n ∈ ⋂ w ∈ W, levelSet hG o w k := by
        rw [← hEq]
        exact Set.mem_singleton n
      simpa only [Set.mem_iInter] using hn_in
    have hgt : k < G.vertexLength o n := vertexLength_gt_of_mem_levelSet_ne hG (hmem m hmW) hne
    have ha_in : ancestorAt hG o n k ∈ ⋂ w ∈ W, levelSet hG o w k := by
      simp only [Set.mem_iInter]
      intro w hw
      exact (ancestorAt_eq_of_mem_levelSet hG (hmem w hw)).2.2
    rw [← hEq, Set.mem_singleton_iff] at ha_in
    have hlen : G.vertexLength o (ancestorAt hG o n k) = k := vertexLength_ancestorAt hG hgt.le
    rw [ha_in] at hlen
    omega

private theorem eq_of_rootedLeaves_subset_levelSet_eq [Finite V]
    {G G' : SimpleGraph V} (hG : G.IsTree) (hG' : G'.IsTree) (o : V)
    (hF_sub : rootedLeaves hG o ⊆ rootedLeaves hG' o)
    (hL : ∀ w ∈ rootedLeaves hG o,
      G.vertexLength o w = G'.vertexLength o w ∧
        ∀ k ≤ G.vertexLength o w, levelSet hG o w k = levelSet hG' o w k) :
    G = G' := by
  have hanc : ∀ w ∈ rootedLeaves hG o, ∀ k ≤ G.vertexLength o w,
      ancestorAt hG o w k = ancestorAt hG' o w k := by
    intro w hw k hk
    obtain ⟨W, hW_sub, hwW, hW⟩ :=
      (eq_ancestorAt_iff_exists_iInter_levelSet_eq_singleton hG hw hk).mp rfl
    have hW' : ({ancestorAt hG o w k} : Set V) = ⋂ u ∈ W, levelSet hG' o u k := by
      rw [hW]
      refine Set.iInter₂_congr fun u huW ↦ ?_
      have hu : u ∈ rootedLeaves hG o := hW_sub huW
      have ha_mem : ancestorAt hG o w k ∈ levelSet hG o u k := by
        have hself : ancestorAt hG o w k ∈ ⋂ v ∈ W, levelSet hG o v k := by
          rw [← hW]
          exact Set.mem_singleton _
        exact (Set.mem_iInter₂.mp hself) u huW
      exact (hL u hu).2 k (mem_levelSet_imp_le hG ha_mem)
    have hk' : k ≤ G'.vertexLength o w := (hL w hw).1 ▸ hk
    exact (eq_ancestorAt_iff_exists_iInter_levelSet_eq_singleton hG' (hF_sub hw) hk').mpr
      ⟨W, hW_sub.trans hF_sub, hwW, hW'⟩
  have hchild_adj : ∀ {a b : V}, hG.IsChild o a b → G'.Adj a b := by
    intro a b hab
    obtain ⟨w, hbw, hw⟩ := exists_rootedLeaf_descendant hG o b
    have hw_leaf : w ∈ rootedLeaves hG o := hw
    let k : ℕ := G.vertexLength o a
    have hkb : G.vertexLength o b = k + 1 := hab.vertexLength_eq
    have hbw_le : k + 1 ≤ G.vertexLength o w := hkb ▸ hG.vertexLength_le_of_isAncestor hbw
    have ha : ancestorAt hG o w k = a :=
      ancestorAt_eq_of_isAncestor_of_vertexLength hG (hG.isAncestor_trans hab.isAncestor hbw) rfl
    have hb : ancestorAt hG o w (k + 1) = b :=
      ancestorAt_eq_of_isAncestor_of_vertexLength hG hbw hkb
    have ha' : ancestorAt hG' o w k = a := (hanc w hw_leaf k (by omega)).symm.trans ha
    have hb' : ancestorAt hG' o w (k + 1) = b := (hanc w hw_leaf (k + 1) hbw_le).symm.trans hb
    have hlt' : k < G'.vertexLength o w := by
      rw [← (hL w hw_leaf).1]
      omega
    have hadj' := adj_ancestorAt_succ hG' hlt'
    rwa [ha', hb'] at hadj'
  have hle : G ≤ G' := by
    intro u v huv
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp huv with h | h
    · exact hchild_adj h
    · exact (hchild_adj h).symm
  have hmax : Maximal IsAcyclic G := (isTree_iff_maximal_isAcyclic.mp hG).2
  exact le_antisymm hle (hmax.2 hG'.isAcyclic hle)

/-- A finite rooted tree `(G, o)` is uniquely determined by its set of rooted leaves together with
the depth and level sets of every rooted leaf. -/
theorem eq_of_rootedLeaves_eq_of_levelSet_eq [Finite V]
    {G G' : SimpleGraph V} (hG : G.IsTree) (hG' : G'.IsTree) (o : V)
    (hF : rootedLeaves hG o = rootedLeaves hG' o)
    (hL : ∀ w ∈ rootedLeaves hG o,
      G.vertexLength o w = G'.vertexLength o w ∧
        ∀ k ≤ G.vertexLength o w, levelSet hG o w k = levelSet hG' o w k) :
    G = G' :=
  eq_of_rootedLeaves_subset_levelSet_eq hG hG' o hF.subset hL

/-- A finite rooted tree `(G, o)` is uniquely determined by the depth and level sets of every leaf
of `(G, o)` alone, without assuming a priori equality of leaf sets. -/
theorem eq_of_rootedLeaves_levelSet_eq [Finite V]
    {G G' : SimpleGraph V} (hG : G.IsTree) (hG' : G'.IsTree) (o : V)
    (hL : ∀ w ∈ rootedLeaves hG o,
      G.vertexLength o w = G'.vertexLength o w ∧
        ∀ k ≤ G.vertexLength o w, levelSet hG o w k = levelSet hG' o w k) :
    G = G' := by
  have hF_sub : rootedLeaves hG o ⊆ rootedLeaves hG' o := by
    intro w hw
    have ⟨hd, hlev⟩ := hL w hw
    have hself := hlev (G.vertexLength o w) le_rfl
    rw [levelSet_self_of_isRootedLeaf hG hw, hd, levelSet_self hG'] at hself
    exact (isRootedLeaf_iff_sector_eq_singleton hG').mpr hself.symm
  exact eq_of_rootedLeaves_subset_levelSet_eq hG hG' o hF_sub hL

/-- If another finite rooted tree `(G', o)` agrees with `(G, o)` on the depth and level sets of
every rooted leaf of `(G, o)`, then `(G, o)` and `(G', o)` have the same set of rooted leaves. -/
theorem rootedLeaves_eq_of_subset_levelSet_eq [Finite V]
    {G G' : SimpleGraph V} (hG : G.IsTree) (hG' : G'.IsTree) (o : V)
    (hL : ∀ w ∈ rootedLeaves hG o,
      G.vertexLength o w = G'.vertexLength o w ∧
        ∀ k ≤ G.vertexLength o w, levelSet hG o w k = levelSet hG' o w k) :
    rootedLeaves hG o = rootedLeaves hG' o := by
  obtain rfl := eq_of_rootedLeaves_levelSet_eq hG hG' o hL
  rfl

end TreeReconstruction

/-! ### Depth-Indexing Witness -/

section DepthIndexingWitness

/-- The 2-vertex path graph `pathGraph 2` is a tree. -/
theorem isTree_pathGraph_two : (pathGraph 2).IsTree :=
  isTree_pathGraph_add_one 1

/-- Witness for the root-distance depth convention: on the 2-vertex rooted tree `(pathGraph 2, 0)`,
no vertex has ancestor-set cardinality `0`, whereas `vertexLength` takes the values `0` at the
root `0` and `1` at vertex `1`. -/
theorem exists_no_vertex_card_ancestorFinset_eq_zero :
    (¬ ∃ u : Fin 2, (isTree_pathGraph_two.ancestorFinset 0 u).card = 0) ∧
      (pathGraph 2).vertexLength 0 0 = 0 ∧ (pathGraph 2).vertexLength 0 1 = 1 := by
  refine ⟨?_, vertexLength_self _ _, ?_⟩
  · rintro ⟨u, hu⟩
    have hcard := isTree_pathGraph_two.card_ancestorFinset 0 u
    omega
  · rw [vertexLength_def, dist_eq_one_iff_adj]
    simp [pathGraph_adj]

end DepthIndexingWitness

end Papers.arxiv_1802_06027
