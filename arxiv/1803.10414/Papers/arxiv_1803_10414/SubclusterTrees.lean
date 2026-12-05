module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng,
   "Two kinds of generalized connectivity of dual cubes", arXiv:1803.10414,
   https://arxiv.org/abs/1803.10414v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DualCube.Basic

import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Basic
import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import Papers.arxiv_1803_10414.Prelims
import Papers.arxiv_1803_10414.SupportAvoidance

/-!
# Three-Terminal Subcluster Steiner Trees in Dual Cubes

Constructs the `n - 2` pairwise edge-disjoint connected subgraphs `H i` inside a single
class-0 cluster `dualCubeCluster n false tag` (`4 ≤ n`) spanning `{x, y, z}` and intersecting
pairwise exclusively in `{x, y, z}`, each carrying a distinct exit vertex
`Y i ∈ (H i).verts \ {x, y, z}`:

* `exists_subcluster_trees_three`: shared `{x, y, z}` subcluster tree family used in Cases 1
  and 2 of .

## Source correspondence

Shared three-terminal subcluster construction of  Cases 1 and 2 in
`dualcubes.tex` (`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1803_10414

open SimpleGraph

section SubclusterTrees

private lemma walk_isPath_map_of_injective' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath := by
  rw [Walk.isPath_def, Walk.support_map]
  exact hp.support_nodup.map hf

private lemma walk_internallyDisjoint_map_of_injective' {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) {u v : V} {p q : G.Walk u v}
    (h : p.InternallyDisjoint q) : (p.map f).InternallyDisjoint (q.map f) := by
  rw [Walk.internallyDisjoint_def] at h ⊢
  intro w hwp hwq
  rw [Walk.support_map, List.mem_map] at hwp hwq
  obtain ⟨a, ha, ha_eq⟩ := hwp
  obtain ⟨b, hb, hb_eq⟩ := hwq
  have hab : a = b := hf (ha_eq.trans hb_eq.symm)
  subst hab
  rcases h a ha hb with rfl | rfl
  · exact Or.inl ha_eq.symm
  · exact Or.inr ha_eq.symm

private lemma toSubgraph_verts_inter_eq_of_internallyDisjoint' {V : Type*} {G : SimpleGraph V}
    {u v : V} {p q : G.Walk u v} (h : p.InternallyDisjoint q) :
    p.toSubgraph.verts ∩ q.toSubgraph.verts = {u, v} := by
  ext w
  simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hq⟩ ↦ (Walk.internallyDisjoint_def.1 h) w hp hq, by
    rintro (rfl | rfl)
    · exact ⟨p.start_mem_support, q.start_mem_support⟩
    · exact ⟨p.end_mem_support, q.end_mem_support⟩⟩

private def dualCubeClusterSliceIso {n m : ℕ} (hm : m + 1 = n - 1)
    (tag : Fin (n - 1) → Bool) (c : Fin (m + 1)) (b : Bool) :
    (dualCubeGraph n).induce
        {v : DualCubeVertex n | v ∈ dualCubeCluster n false tag ∧ v.1 (c.cast hm) = b} ≃g
      hypercubeGraph m :=
  let S : Set (DualCubeVertex n) :=
    {v | v ∈ dualCubeCluster n false tag ∧ v.1 (c.cast hm) = b}
  let T : Set (Fin (m + 1) → Bool) := {w | w c = b}
  let e : (dualCubeGraph n).induce S ≃g (hypercubeGraph (m + 1)).induce T :=
    { toFun := fun v ↦ ⟨fun j ↦ v.1.1 (j.cast hm), v.2.2⟩
      invFun := fun w ↦ ⟨(fun i ↦ w.1 (i.cast hm.symm), tag, false),
        ⟨mem_dualCubeCluster_false.2 ⟨rfl, rfl⟩, w.2⟩⟩
      left_inv := fun v ↦ by
        have hv := mem_dualCubeCluster_false.1 v.2.1
        ext <;> simp [hv.1, hv.2]
      right_inv := fun w ↦ by
        ext j; rfl
      map_rel_iff' := fun {u v} ↦ by
        have hu := mem_dualCubeCluster_false.1 u.2.1
        have hv := mem_dualCubeCluster_false.1 v.2.1
        change (hypercubeGraph (m + 1)).Adj (fun j ↦ u.1.1 (j.cast hm))
            (fun j ↦ v.1.1 (j.cast hm)) ↔ (dualCubeGraph n).Adj u.1 v.1
        simp only [dualCubeGraph_adj, hu.1, hv.1, hu.2, hv.2, Bool.false_eq_true, false_and,
          or_false, true_and, ne_eq, not_true_eq_false]
        simp only [hypercubeGraph_adj]
        constructor
        · rintro ⟨j, hjne, hjuniq⟩
          refine ⟨j.cast hm, hjne, fun i hi ↦ ?_⟩
          have hi' : i.cast hm.symm ≠ j := fun h ↦ hi (by simpa [Fin.ext_iff] using h)
          simpa using hjuniq (i.cast hm.symm) hi'
        · rintro ⟨i, hine, hiuniq⟩
          refine ⟨i.cast hm.symm, hine, fun j hj ↦ ?_⟩
          have hj' : j.cast hm ≠ i := fun h ↦ hj (by simpa [Fin.ext_iff] using h)
          exact hiuniq (j.cast hm) hj' }
  e.trans (PaperLib.Subcube.hypercubeSliceGraphIso c b)

/-- Given `4 ≤ n` and three distinct vertices `x, y, z` in the same class-0 cluster
`dualCubeCluster n false tag`, builds `n - 2` connected subgraphs `H i` inside the cluster,
each containing `{x, y, z}`, intersecting pairwise in `{x, y, z}`, pairwise edge-disjoint, and
each containing a distinct exit vertex `Y i ∈ (H i).verts \ {x, y, z}`. -/
theorem exists_subcluster_trees_three {n : ℕ} (hn : 4 ≤ n) (tag : Fin (n - 1) → Bool)
    {x y z : DualCubeVertex n} (hx : x ∈ dualCubeCluster n false tag)
    (hy : y ∈ dualCubeCluster n false tag) (hz : z ∈ dualCubeCluster n false tag)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ (H : Fin (n - 2) → (dualCubeGraph n).Subgraph) (Y : Fin (n - 2) → DualCubeVertex n),
      (∀ i, (H i).Connected) ∧
      (∀ i, ({x, y, z} : Set (DualCubeVertex n)) ⊆ (H i).verts) ∧
      (∀ i, (H i).verts ⊆ dualCubeCluster n false tag) ∧
      Function.Injective Y ∧
      (∀ i, Y i ∈ (H i).verts) ∧
      (∀ i, Y i ∉ ({x, y, z} : Set (DualCubeVertex n))) ∧
      (Pairwise fun i j ↦ (H i).verts ∩ (H j).verts = {x, y, z}) ∧
      (Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  classical
  have hm_eq : (n - 2) + 1 = n - 1 := by omega
  have hx' := mem_dualCubeCluster_false.1 hx
  have hy' := mem_dualCubeCluster_false.1 hy
  have hfst : x.1 ≠ y.1 := fun h ↦ by
    apply hxy
    ext
    · exact congrFun h _
    · exact congrFun (hx'.2.trans hy'.2.symm) _
    · exact hx'.1.trans hy'.1.symm
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (n - 1), x.1 c₀ ≠ y.1 c₀ := by
    by_contra! h
    exact hfst (funext h)
  let c : Fin ((n - 2) + 1) := c₀.cast hm_eq.symm
  have hc_cast : c.cast hm_eq = c₀ := rfl
  let b : Bool := z.1 c₀
  let a₀ : DualCubeVertex n := if x.1 c₀ = b then x else y
  let y₀ : DualCubeVertex n := if x.1 c₀ = b then y else x
  have ha₀_mem : a₀ ∈ dualCubeCluster n false tag := by dsimp only [a₀]; split_ifs <;> assumption
  have hy₀_mem : y₀ ∈ dualCubeCluster n false tag := by dsimp only [y₀]; split_ifs <;> assumption
  have ha₀_bit : a₀.1 c₀ = b := by
    dsimp only [a₀]; split_ifs with hxb
    · exact hxb
    · cases hxc : x.1 c₀ <;> cases hyc : y.1 c₀ <;> cases hb : b <;> simp_all
  have hy₀_bit : y₀.1 c₀ = !b := by
    dsimp only [y₀]; split_ifs with hxb <;>
      cases hxc : x.1 c₀ <;> cases hyc : y.1 c₀ <;> cases hb : b <;> simp_all
  have ha₀_z : a₀ ≠ z := by dsimp only [a₀]; split_ifs <;> assumption
  have hset_eq : ({a₀, y₀, z} : Set (DualCubeVertex n)) = {x, y, z} := by
    dsimp only [a₀, y₀]; split_ifs
    · rfl
    · ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  let Slice (β : Bool) : Set (DualCubeVertex n) :=
    {v | v ∈ dualCubeCluster n false tag ∧ v.1 (c.cast hm_eq) = β}
  have hSlice_conn (β : Bool) :
      ((dualCubeGraph n).induce (Slice β)).IsVertexConnected (n - 2) :=
    (dualCubeClusterSliceIso hm_eq tag c β).isVertexConnected_iff.1
      (isVertexConnected_hypercubeGraph (n - 2))
  have hSlice_card (β : Bool) : n - 2 < Nat.card ↥(Slice β) := by
    rw [Nat.card_congr (dualCubeClusterSliceIso hm_eq tag c β).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    exact Nat.lt_two_pow_self
  have ha₀_Sb : a₀ ∈ Slice b := ⟨ha₀_mem, ha₀_bit⟩
  have hz_Sb : z ∈ Slice b := ⟨hz, rfl⟩
  have hy₀_Snb : y₀ ∈ Slice (!b) := ⟨hy₀_mem, hy₀_bit⟩
  have ha₀z_sub : (⟨a₀, ha₀_Sb⟩ : ↥(Slice b)) ≠ ⟨z, hz_Sb⟩ :=
    fun h ↦ ha₀_z (congrArg Subtype.val h)
  obtain ⟨P₀, hP₀inj, hP₀path, hP₀disj⟩ :=
    (isVertexConnected_iff_forall_exists_paths (hSlice_card b)).1 (hSlice_conn b)
      ⟨a₀, ha₀_Sb⟩ ⟨z, hz_Sb⟩ ha₀z_sub
  let incl_b : (dualCubeGraph n).induce (Slice b) →g dualCubeGraph n := ⟨Subtype.val, id⟩
  let P : Fin (n - 2) → (dualCubeGraph n).Walk a₀ z := fun i ↦ (P₀ i).map incl_b
  have hPinj : Function.Injective P := fun i j heq ↦
    hP₀inj (Walk.map_injective_of_injective (f := incl_b) Subtype.val_injective
      ⟨a₀, ha₀_Sb⟩ ⟨z, hz_Sb⟩ heq)
  have hPpath : ∀ i, (P i).IsPath :=
    fun i ↦ walk_isPath_map_of_injective' incl_b Subtype.val_injective (hP₀path i)
  have hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
    fun i j hij ↦
      walk_internallyDisjoint_map_of_injective' incl_b Subtype.val_injective (hP₀disj hij)
  have hP_Sb : ∀ i, ∀ w ∈ (P i).support, w ∈ Slice b := fun i w hw ↦ by
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact v.2
  let y₀_flip : DualCubeVertex n := (Function.update y₀.1 c₀ b, tag, false)
  obtain ⟨u, hu_inj, hu_mem, hu_not⟩ := exists_distinct_mem_support_notMem_one
    (isBipartite_dualCubeGraph n) ha₀_z hPinj hPpath hPdisj {y₀_flip} (by simp)
  let Y : Fin (n - 2) → DualCubeVertex n := fun i ↦ (Function.update (u i).1 c₀ (!b), tag, false)
  have hu_Sb (i : Fin (n - 2)) : u i ∈ Slice b := hP_Sb i (u i) (hu_mem i)
  have hu_bit (i : Fin (n - 2)) : (u i).1 c₀ = b := (hu_Sb i).2
  have hu_clust (i : Fin (n - 2)) := mem_dualCubeCluster_false.1 (hu_Sb i).1
  have hY_Snb (i : Fin (n - 2)) : Y i ∈ Slice (!b) :=
    ⟨mem_dualCubeCluster_false.2 ⟨rfl, rfl⟩, by simp [Y, hc_cast]⟩
  have hY_bit (i : Fin (n - 2)) : (Y i).1 c₀ = !b := (hY_Snb i).2
  have hY_inj : Function.Injective Y := by
    intro i j heq
    apply hu_inj
    have h1 := congrArg Prod.fst heq
    have hui := hu_clust i
    have huj := hu_clust j
    ext k
    · by_cases hkc : k = c₀
      · subst hkc; exact (hu_Sb i).2.trans (hu_Sb j).2.symm
      · simpa [Y, Function.update_of_ne hkc] using congrFun h1 k
    · exact congrFun (hui.2.trans huj.2.symm) k
    · exact hui.1.trans huj.1.symm
  have hY_ne_y₀ (i : Fin (n - 2)) : Y i ≠ y₀ := by
    intro heq
    apply hu_not i
    rw [Finset.mem_singleton]
    have h1 := congrArg Prod.fst heq
    have hui := hu_clust i
    ext k
    · by_cases hkc : k = c₀
      · subst hkc; simp [y₀_flip, hu_bit i]
      · simpa [Y, y₀_flip, Function.update_of_ne hkc] using congrFun h1 k
    · exact congrFun hui.2 k
    · exact hui.1
  have hY_notMem (i : Fin (n - 2)) : Y i ∉ ({x, y, z} : Set (DualCubeVertex n)) := by
    rw [← hset_eq]
    rintro (h1 | h2 | h3)
    · have hc1 := congrArg (fun v : DualCubeVertex n ↦ v.1 c₀) h1
      rw [hY_bit i, ha₀_bit] at hc1
      exact Bool.not_ne_self b hc1
    · exact hY_ne_y₀ i h2
    · have hc1 := congrArg (fun v : DualCubeVertex n ↦ v.1 c₀) h3
      rw [hY_bit i] at hc1
      exact Bool.not_ne_self b hc1
  have hadj_uY (i : Fin (n - 2)) : (dualCubeGraph n).Adj (u i) (Y i) := by
    have hui := hu_clust i
    rw [dualCubeGraph_adj]
    refine Or.inl ⟨hui.1, rfl, hui.2, ?_⟩
    rw [hypercubeGraph_adj_iff_exists_update_not]
    exact ⟨c₀, by rw [hu_bit i]⟩
  let Ysub : Fin (n - 2) → ↥(Slice (!b)) := fun i ↦ ⟨Y i, hY_Snb i⟩
  have hYsub_inj : Function.Injective Ysub := fun i j h ↦ hY_inj (congrArg Subtype.val h)
  obtain ⟨Q₀, hQ₀path, hQ₀disj⟩ :=
    exists_fan_mem_indexed (hSlice_conn (!b)) ⟨y₀, hy₀_Snb⟩ hYsub_inj
  let incl_nb : (dualCubeGraph n).induce (Slice (!b)) →g dualCubeGraph n := ⟨Subtype.val, id⟩
  let Q : ∀ i : Fin (n - 2), (dualCubeGraph n).Walk y₀ (Y i) := fun i ↦ (Q₀ i).map incl_nb
  have hQ_Snb (i : Fin (n - 2)) : ∀ w ∈ (Q i).support, w ∈ Slice (!b) := fun w hw ↦ by
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact v.2
  have hQverts : Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {y₀} := by
    intro i j hij
    ext w
    simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwi, hwj⟩ ↦ ?_, fun hwy ↦ ?_⟩
    · rw [Walk.support_map, List.mem_map] at hwi hwj
      obtain ⟨a, ha, rfl⟩ := hwi
      obtain ⟨c', hc', hca⟩ := hwj
      obtain rfl := Subtype.ext hca
      exact congrArg Subtype.val (hQ₀disj hij c' ha hc')
    · subst hwy; exact ⟨(Q i).start_mem_support, (Q j).start_mem_support⟩
  have hQedge : Pairwise fun i j ↦ Disjoint (Q i).toSubgraph.edgeSet (Q j).toSubgraph.edgeSet :=
    fun _ _ hij ↦ disjoint_edgeSet_of_inter_verts_subsingleton
      (by rw [hQverts hij]; exact Set.subsingleton_singleton)
  let H : Fin (n - 2) → (dualCubeGraph n).Subgraph := fun i ↦
    (P i).toSubgraph ⊔ (dualCubeGraph n).subgraphOfAdj (hadj_uY i) ⊔ (Q i).toSubgraph
  have hH_verts (i : Fin (n - 2)) :
      (H i).verts = (P i).toSubgraph.verts ∪ (Q i).toSubgraph.verts := by
    ext w
    simp only [H, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Walk.mem_verts_toSubgraph]
    constructor
    · rintro ((hwP | rfl | rfl) | hwQ)
      · exact Or.inl hwP
      · exact Or.inl (hu_mem i)
      · exact Or.inr (Q i).end_mem_support
      · exact Or.inr hwQ
    · rintro (hwP | hwQ)
      · exact Or.inl (Or.inl hwP)
      · exact Or.inr hwQ
  have hSlice_disj : Disjoint (Slice b) (Slice (!b)) := by
    rw [Set.disjoint_left]
    intro v h1 h2
    exact Bool.not_ne_self b (h2.2.symm.trans h1.2)
  refine ⟨H, Y, ?_, ?_, ?_, hY_inj, fun i ↦ ?_, hY_notMem, ?_, ?_⟩
  · intro i
    have h1 : ((P i).toSubgraph ⊔ (dualCubeGraph n).subgraphOfAdj (hadj_uY i)).Connected :=
      subgraph_connected_sup (P i).toSubgraph_connected (Subgraph.subgraphOfAdj_connected _)
        ⟨u i, (P i).mem_verts_toSubgraph.2 (hu_mem i), by simp⟩
    exact subgraph_connected_sup h1 (Q i).toSubgraph_connected
      ⟨Y i, Or.inr (by simp), (Q i).mem_verts_toSubgraph.2 (Q i).end_mem_support⟩
  · intro i
    rw [← hset_eq, hH_verts i]
    rintro v (rfl | rfl | rfl)
    · exact Or.inl ((P i).mem_verts_toSubgraph.2 (P i).start_mem_support)
    · exact Or.inr ((Q i).mem_verts_toSubgraph.2 (Q i).start_mem_support)
    · exact Or.inl ((P i).mem_verts_toSubgraph.2 (P i).end_mem_support)
  · intro i v hv
    rw [hH_verts i] at hv
    rcases hv with hvP | hvQ
    · exact (hP_Sb i v ((P i).mem_verts_toSubgraph.1 hvP)).1
    · exact (hQ_Snb i v ((Q i).mem_verts_toSubgraph.1 hvQ)).1
  · rw [hH_verts i]
    exact Or.inr ((Q i).mem_verts_toSubgraph.2 (Q i).end_mem_support)
  · intro i j hij
    rw [← hset_eq, hH_verts i, hH_verts j]
    ext v
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hvi | hvi, hvj | hvj⟩
      · have hmem : v ∈ (P i).toSubgraph.verts ∩ (P j).toSubgraph.verts := ⟨hvi, hvj⟩
        rw [toSubgraph_verts_inter_eq_of_internallyDisjoint' (hPdisj hij)] at hmem
        rcases hmem with rfl | rfl <;> simp
      · exfalso
        exact Set.disjoint_left.1 hSlice_disj
          (hP_Sb i v ((P i).mem_verts_toSubgraph.1 hvi))
          (hQ_Snb j v ((Q j).mem_verts_toSubgraph.1 hvj))
      · exfalso
        exact Set.disjoint_left.1 hSlice_disj
          (hP_Sb j v ((P j).mem_verts_toSubgraph.1 hvj))
          (hQ_Snb i v ((Q i).mem_verts_toSubgraph.1 hvi))
      · have hmem : v ∈ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts := ⟨hvi, hvj⟩
        rw [hQverts hij] at hmem
        rw [hmem]; simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl ((P i).mem_verts_toSubgraph.2 (P i).start_mem_support),
          Or.inl ((P j).mem_verts_toSubgraph.2 (P j).start_mem_support)⟩
      · exact ⟨Or.inr ((Q i).mem_verts_toSubgraph.2 (Q i).start_mem_support),
          Or.inr ((Q j).mem_verts_toSubgraph.2 (Q j).start_mem_support)⟩
      · exact ⟨Or.inl ((P i).mem_verts_toSubgraph.2 (P i).end_mem_support),
          Or.inl ((P j).mem_verts_toSubgraph.2 (P j).end_mem_support)⟩
  · intro i j hij
    have hPedge : Disjoint (P i).toSubgraph.edgeSet (P j).toSubgraph.edgeSet :=
      walk_toSubgraph_edgeSet_disjoint_of_internallyDisjoint (hPinj.ne hij) (hPpath i) (hPpath j)
        (hPdisj hij)
    rw [Set.disjoint_left]
    intro e hei hej
    simp only [H, Subgraph.edgeSet_sup, Set.mem_union, edgeSet_subgraphOfAdj,
      Set.mem_singleton_iff] at hei hej
    have hP_verts_sub (k : Fin (n - 2)) (f : Sym2 (DualCubeVertex n))
        (hf : f ∈ (P k).toSubgraph.edgeSet) {v : DualCubeVertex n} (hv : v ∈ f) :
        v ∈ Slice b :=
      hP_Sb k v ((P k).mem_verts_toSubgraph.1 ((P k).toSubgraph.mem_verts_of_mem_edge hf hv))
    have hQ_verts_sub (k : Fin (n - 2)) (f : Sym2 (DualCubeVertex n))
        (hf : f ∈ (Q k).toSubgraph.edgeSet) {v : DualCubeVertex n} (hv : v ∈ f) :
        v ∈ Slice (!b) :=
      hQ_Snb k v ((Q k).mem_verts_toSubgraph.1 ((Q k).toSubgraph.mem_verts_of_mem_edge hf hv))
    rcases hei with (hiP | hei) | hiQ <;> rcases hej with (hjP | hej) | hjQ
    · exact Set.disjoint_left.1 hPedge hiP hjP
    · rw [hej] at hiP
      exact Set.disjoint_left.1 hSlice_disj
        (hP_verts_sub i _ hiP (Sym2.mem_mk_right _ _)) (hY_Snb j)
    · induction e using Sym2.ind with | _ v₁ v₂ =>
      exact Set.disjoint_left.1 hSlice_disj
        (hP_verts_sub i _ hiP (Sym2.mem_mk_left _ _))
        (hQ_verts_sub j _ hjQ (Sym2.mem_mk_left _ _))
    · rw [hei] at hjP
      exact Set.disjoint_left.1 hSlice_disj
        (hP_verts_sub j _ hjP (Sym2.mem_mk_right _ _)) (hY_Snb i)
    · rw [hei, Sym2.eq_iff] at hej
      rcases hej with ⟨hu_eq, _⟩ | ⟨hcross, _⟩
      · exact hij (hu_inj hu_eq)
      · exact Set.disjoint_left.1 hSlice_disj (hu_Sb i) (hcross ▸ hY_Snb j)
    · rw [hei] at hjQ
      exact Set.disjoint_left.1 hSlice_disj (hu_Sb i)
        (hQ_verts_sub j _ hjQ (Sym2.mem_mk_left _ _))
    · induction e using Sym2.ind with | _ v₁ v₂ =>
      exact Set.disjoint_left.1 hSlice_disj
        (hP_verts_sub j _ hjP (Sym2.mem_mk_left _ _))
        (hQ_verts_sub i _ hiQ (Sym2.mem_mk_left _ _))
    · rw [hej] at hiQ
      exact Set.disjoint_left.1 hSlice_disj (hu_Sb j)
        (hQ_verts_sub i _ hiQ (Sym2.mem_mk_left _ _))
    · exact Set.disjoint_left.1 (hQedge hij) hiQ hjQ

end SubclusterTrees

end Papers.arxiv_1803_10414
