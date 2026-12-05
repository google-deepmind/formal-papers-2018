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

import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Basic
import Papers.arxiv_1803_10414.Prelims

/-!
# Cluster Paths, Fans, Tag Avoidance, and Image Matching for Dual Cubes

Provides cluster-level path and fan routing primitives inside `(n - 1)`-dimensional hypercube
clusters of `dualCubeGraph n` together with outside-tag avoidance and image-matching reindexing:

* `exists_internallyDisjoint_paths_in_cluster`: `n - 1` internally disjoint paths inside a cluster.
* `exists_fan_in_cluster` & `exists_fan_in_cluster_indexed`: `(n - 1)`-fans inside a cluster.
* `exists_tags_avoiding`, `exists_cluster_vertices_avoiding_tags`,
  `exists_cluster_vertices_matching_tags`: choosing vertices with prescribed or avoiding outside
  tags.
* `exists_equiv_matching_images`: index-matching permutation aligning shared tag values.

## Source correspondence

Routing and tag-selection primitives supporting Theorems , ,
and  of `dualcubes.tex` (`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1803_10414

open SimpleGraph

section ClusterPaths

private lemma walk_isPath_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath := by
  rw [Walk.isPath_def, Walk.support_map]
  exact hp.support_nodup.map hf

private lemma walk_internallyDisjoint_map_of_injective {V W : Type*} {G : SimpleGraph V}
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

private lemma toSubgraph_verts_inter_eq_of_internallyDisjoint {V : Type*} {G : SimpleGraph V}
    {u v : V} {p q : G.Walk u v} (h : p.InternallyDisjoint q) :
    p.toSubgraph.verts ∩ q.toSubgraph.verts = {u, v} := by
  ext w
  simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hq⟩ ↦ (Walk.internallyDisjoint_def.1 h) w hp hq, by
    rintro (rfl | rfl)
    · exact ⟨p.start_mem_support, q.start_mem_support⟩
    · exact ⟨p.end_mem_support, q.end_mem_support⟩⟩

/-- Inside any cluster `dualCubeCluster n cls tag` (`2 ≤ n`), any two distinct vertices `u ≠ v`
are connected by `n - 1` injective internally disjoint paths lying entirely in the cluster. -/
theorem exists_internallyDisjoint_paths_in_cluster {n : ℕ} (_hn : 2 ≤ n) (cls : Bool)
    (tag : Fin (n - 1) → Bool) {u v : DualCubeVertex n}
    (hu : u ∈ dualCubeCluster n cls tag) (hv : v ∈ dualCubeCluster n cls tag) (huv : u ≠ v) :
    ∃ P : Fin (n - 1) → (dualCubeGraph n).Walk u v,
      Function.Injective P ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ w ∈ (P i).support, w ∈ dualCubeCluster n cls tag) ∧
      (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
      (Pairwise fun i j ↦ (P i).toSubgraph.verts ∩ (P j).toSubgraph.verts = {u, v}) ∧
      (Pairwise fun i j ↦ Disjoint (P i).toSubgraph.edgeSet (P j).toSubgraph.edgeSet) := by
  let C := dualCubeCluster n cls tag
  let e := dualCubeClusterIso n cls tag
  have hconn : ((dualCubeGraph n).induce C).IsVertexConnected (n - 1) :=
    e.isVertexConnected_iff.1 (isVertexConnected_hypercubeGraph (n - 1))
  have hcard : n - 1 < Nat.card ↥C := by
    rw [Nat.card_coe_set_eq, ncard_dualCubeCluster]
    exact Nat.lt_two_pow_self
  have hne : (⟨u, hu⟩ : ↥C) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
  obtain ⟨P₀, hP₀inj, hP₀path, hP₀disj⟩ :=
    (isVertexConnected_iff_forall_exists_paths hcard).1 hconn ⟨u, hu⟩ ⟨v, hv⟩ hne
  let incl : (dualCubeGraph n).induce C →g dualCubeGraph n := ⟨Subtype.val, id⟩
  let P : Fin (n - 1) → (dualCubeGraph n).Walk u v := fun i ↦ (P₀ i).map incl
  have hPinj : Function.Injective P := fun i j heq ↦
    hP₀inj (Walk.map_injective_of_injective (f := incl) Subtype.val_injective
      ⟨u, hu⟩ ⟨v, hv⟩ heq)
  have hPpath : ∀ i, (P i).IsPath :=
    fun i ↦ walk_isPath_map_of_injective incl Subtype.val_injective (hP₀path i)
  have hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
    fun i j hij ↦ walk_internallyDisjoint_map_of_injective incl Subtype.val_injective (hP₀disj hij)
  refine ⟨P, hPinj, hPpath, fun i w hw ↦ ?_, hPdisj, fun i j hij ↦
    toSubgraph_verts_inter_eq_of_internallyDisjoint (hPdisj hij), fun i j hij ↦
    walk_toSubgraph_edgeSet_disjoint_of_internallyDisjoint (hPinj.ne hij) (hPpath i) (hPpath j)
      (hPdisj hij)⟩
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨a, -, rfl⟩ := hw
  exact a.2

/-- Fan Lemma inside any cluster `dualCubeCluster n cls tag` (`2 ≤ n`), allowing `x ∈ Y`. -/
theorem exists_fan_in_cluster {n : ℕ} (_hn : 2 ≤ n) (cls : Bool) (tag : Fin (n - 1) → Bool)
    {x : DualCubeVertex n} (hx : x ∈ dualCubeCluster n cls tag) (Y : Finset (DualCubeVertex n))
    (hYsub : (Y : Set (DualCubeVertex n)) ⊆ dualCubeCluster n cls tag)
    {k : ℕ} (hk : k ≤ n - 1) (hkY : k ≤ Y.card) :
    ∃ (y : Fin k → DualCubeVertex n) (Q : ∀ i, (dualCubeGraph n).Walk x (y i)),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧
      (∀ i, (Q i).IsPath) ∧
      (∀ i, ∀ w ∈ (Q i).support, w ∈ dualCubeCluster n cls tag) ∧
      (∀ i, ∀ w ∈ (Q i).support, w ≠ x → w ≠ y i → w ∉ Y) ∧
      (Pairwise fun i j ↦ ∀ w ∈ (Q i).support, w ∈ (Q j).support → w = x) ∧
      (Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {x}) ∧
      (Pairwise fun i j ↦ Disjoint (Q i).toSubgraph.edgeSet (Q j).toSubgraph.edgeSet) := by
  classical
  let C := dualCubeCluster n cls tag
  have hconn : ((dualCubeGraph n).induce C).IsVertexConnected k :=
    ((dualCubeClusterIso n cls tag).isVertexConnected_iff.1
      (isVertexConnected_hypercubeGraph (n - 1))).anti (by exact_mod_cast hk)
  let Y₀ : Finset ↥C := Finset.univ.filter fun v : ↥C ↦ v.1 ∈ Y
  have hY₀_card : Y₀.card = Y.card := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.1 hv).2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv
      exact ⟨⟨v, hYsub hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
  obtain ⟨y₀, Q₀, hy₀inj, hy₀mem, hQ₀path, hQ₀avoid, hQ₀disj⟩ :=
    exists_fan_mem hconn ⟨x, hx⟩ Y₀ (hY₀_card.symm ▸ hkY)
  let incl : (dualCubeGraph n).induce C →g dualCubeGraph n := ⟨Subtype.val, id⟩
  let y : Fin k → DualCubeVertex n := fun i ↦ (y₀ i).1
  let Q : ∀ i, (dualCubeGraph n).Walk x (y i) := fun i ↦ (Q₀ i).map incl
  have hyinj : Function.Injective y := fun i j h ↦ hy₀inj (Subtype.ext h)
  have hQverts : Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {x} := by
    intro i j hij
    ext w
    simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwi, hwj⟩ ↦ ?_, fun hwx ↦ ?_⟩
    · rw [Walk.support_map, List.mem_map] at hwi hwj
      obtain ⟨a, ha, rfl⟩ := hwi
      obtain ⟨b, hb, hba⟩ := hwj
      obtain rfl := Subtype.ext hba
      exact congrArg Subtype.val (hQ₀disj hij b ha hb)
    · subst hwx; exact ⟨(Q i).start_mem_support, (Q j).start_mem_support⟩
  refine ⟨y, Q, hyinj, fun i ↦ (Finset.mem_filter.1 (hy₀mem i)).2,
    fun i ↦ walk_isPath_map_of_injective incl Subtype.val_injective (hQ₀path i),
    fun i w hw ↦ ?_, fun i w hw hwx hwy hwY ↦ ?_, fun i j hij w hwi hwj ↦ ?_, hQverts,
    fun i j hij ↦ disjoint_edgeSet_of_inter_verts_subsingleton
      (by rw [hQverts hij]; exact Set.subsingleton_singleton)⟩
  · rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨a, -, rfl⟩ := hw
    exact a.2
  · rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact hQ₀avoid i a ha (fun h ↦ hwx (congrArg Subtype.val h))
      (fun h ↦ hwy (congrArg Subtype.val h)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwY⟩)
  · have hmem : w ∈ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts :=
      ⟨(Q i).mem_verts_toSubgraph.2 hwi, (Q j).mem_verts_toSubgraph.2 hwj⟩
    rw [hQverts hij] at hmem
    exact hmem

/-- Indexed Fan Lemma inside `dualCubeCluster n cls tag` (`2 ≤ n`, `k ≤ n - 1`): builds
pairwise `{x}`-intersecting paths `Q i` directly to the prescribed target `y i`. -/
theorem exists_fan_in_cluster_indexed {n : ℕ} (_hn : 2 ≤ n) (cls : Bool)
    (tag : Fin (n - 1) → Bool) {x : DualCubeVertex n} (hx : x ∈ dualCubeCluster n cls tag)
    {k : ℕ} (hk : k ≤ n - 1) {y : Fin k → DualCubeVertex n} (hy_inj : Function.Injective y)
    (hy_mem : ∀ i, y i ∈ dualCubeCluster n cls tag) :
    ∃ Q : ∀ i : Fin k, (dualCubeGraph n).Walk x (y i),
      (∀ i, (Q i).IsPath) ∧
      (∀ i, ∀ w ∈ (Q i).support, w ∈ dualCubeCluster n cls tag) ∧
      (Pairwise fun i j ↦ ∀ w ∈ (Q i).support, w ∈ (Q j).support → w = x) ∧
      (Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {x}) ∧
      (Pairwise fun i j ↦ Disjoint (Q i).toSubgraph.edgeSet (Q j).toSubgraph.edgeSet) := by
  let C := dualCubeCluster n cls tag
  have hconn : ((dualCubeGraph n).induce C).IsVertexConnected k :=
    ((dualCubeClusterIso n cls tag).isVertexConnected_iff.1
      (isVertexConnected_hypercubeGraph (n - 1))).anti (by exact_mod_cast hk)
  let y₀ : Fin k → ↥C := fun i ↦ ⟨y i, hy_mem i⟩
  have hy₀_inj : Function.Injective y₀ := fun i j h ↦ hy_inj (congrArg Subtype.val h)
  obtain ⟨Q₀, hQ₀path, hQ₀disj⟩ := exists_fan_mem_indexed hconn ⟨x, hx⟩ hy₀_inj
  let incl : (dualCubeGraph n).induce C →g dualCubeGraph n := ⟨Subtype.val, id⟩
  let Q : ∀ i : Fin k, (dualCubeGraph n).Walk x (y i) := fun i ↦ (Q₀ i).map incl
  have hQdisj : Pairwise fun i j ↦ ∀ w ∈ (Q i).support, w ∈ (Q j).support → w = x := by
    intro i j hij w hwi hwj
    rw [Walk.support_map, List.mem_map] at hwi hwj
    obtain ⟨a, ha, rfl⟩ := hwi
    obtain ⟨b, hb, hba⟩ := hwj
    obtain rfl := Subtype.ext hba
    exact congrArg Subtype.val (hQ₀disj hij b ha hb)
  have hQverts : Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {x} := by
    intro i j hij
    ext w
    simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_singleton_iff]
    exact ⟨fun ⟨hwi, hwj⟩ ↦ hQdisj hij w hwi hwj,
      fun hwx ↦ hwx.symm ▸ ⟨(Q i).start_mem_support, (Q j).start_mem_support⟩⟩
  refine ⟨Q, fun i ↦ walk_isPath_map_of_injective incl Subtype.val_injective (hQ₀path i),
    fun i w hw ↦ ?_, hQdisj, hQverts, fun i j hij ↦
      disjoint_edgeSet_of_inter_verts_subsingleton
        (by rw [hQverts hij]; exact Set.subsingleton_singleton)⟩
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨a, -, rfl⟩ := hw
  exact a.2

/-- Choose `k` distinct tags in `Fin (n - 1) → Bool` avoiding a forbidden set `F`. -/
theorem exists_tags_avoiding {n k : ℕ} (F : Finset (Fin (n - 1) → Bool))
    (hk : F.card + k ≤ 2 ^ (n - 1)) :
    ∃ t : Fin k → (Fin (n - 1) → Bool), Function.Injective t ∧ ∀ i, t i ∉ F := by
  classical
  have hcard : Fintype.card (Fin (n - 1) → Bool) = 2 ^ (n - 1) := by simp [Fintype.card_pi]
  have hcompl : k ≤ Fᶜ.card := by
    have := F.card_add_card_compl
    rw [hcard] at this
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl
  let e : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h), fun i ↦ ?_⟩
  exact Finset.mem_compl.1 (hSsub (e i).2)

/-- Choose `k` distinct vertices in `dualCubeCluster n cls tag` whose outside neighbors have
distinct tags avoiding a forbidden set `F`. -/
theorem exists_cluster_vertices_avoiding_tags (n : ℕ) (cls : Bool)
    (tag : Fin (n - 1) → Bool) (F : Finset (Fin (n - 1) → Bool)) {k : ℕ}
    (hk : F.card + k ≤ 2 ^ (n - 1)) :
    ∃ v : Fin k → DualCubeVertex n,
      Function.Injective v ∧
      (∀ i, v i ∈ dualCubeCluster n cls tag) ∧
      (∀ i, dualCubeTag (dualCubeOutside (v i)) ∉ F) ∧
      Function.Injective fun i ↦ dualCubeTag (dualCubeOutside (v i)) := by
  obtain ⟨t, ht_inj, ht_avoid⟩ := exists_tags_avoiding F hk
  refine ⟨fun i ↦ dualCubeClusterOutsideMatch n cls tag (t i), fun i j heq ↦ ht_inj ?_,
    fun i ↦ dualCubeClusterOutsideMatch_mem n cls tag (t i), fun i ↦ ?_, fun i j heq ↦ ht_inj ?_⟩
  · have h1 := congrArg (fun w ↦ dualCubeTag (dualCubeOutside w)) heq
    rwa [dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch,
      dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch] at h1
  · rw [dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch]
    exact ht_avoid i
  · dsimp only at heq
    rw [dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch,
      dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch] at heq
    exact heq

/-- Choose `k` distinct vertices in `dualCubeCluster n cls tag` whose outside neighbors realize a
given injective family of opposite-class tags `t : Fin k → (Fin (n - 1) → Bool)`. -/
theorem exists_cluster_vertices_matching_tags (n : ℕ) (cls : Bool)
    (tag : Fin (n - 1) → Bool) {k : ℕ} (t : Fin k → (Fin (n - 1) → Bool))
    (ht : Function.Injective t) :
    ∃ v : Fin k → DualCubeVertex n,
      Function.Injective v ∧
      (∀ i, v i ∈ dualCubeCluster n cls tag) ∧
      (∀ i, dualCubeTag (dualCubeOutside (v i)) = t i) := by
  refine ⟨fun i ↦ dualCubeClusterOutsideMatch n cls tag (t i), fun i j heq ↦ ht ?_,
    fun i ↦ dualCubeClusterOutsideMatch_mem n cls tag (t i),
    fun i ↦ dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch n cls tag (t i)⟩
  have h1 := congrArg (fun w ↦ dualCubeTag (dualCubeOutside w)) heq
  rwa [dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch,
    dualCubeTag_dualCubeOutside_dualCubeClusterOutsideMatch] at h1

/-- Given two injective maps `f, g : Fin k → α`, reindex `g` by an equivalence `σ : Fin k ≃ Fin k`
so that every common image value occurs at the same index (`f i = g (σ j) → i = j`). -/
theorem exists_equiv_matching_images {α : Type*} {k : ℕ} {f g : Fin k → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Fin k ≃ Fin k, ∀ i j, f i = g (σ j) → i = j := by
  classical
  let A : Finset α := Finset.univ.image f
  let B : Finset α := Finset.univ.image g
  let S₁ : Finset (Fin k) := Finset.univ.filter fun i ↦ f i ∈ B
  let T₁ : Finset (Fin k) := Finset.univ.filter fun j ↦ g j ∈ A
  have hbij_S₁ : S₁.card = (A ∩ B).card := by
    refine Finset.card_bij (fun i _ ↦ f i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hi.2⟩
    · intro i₁ _ i₂ _ h
      exact hf h
    · intro a ha
      rw [Finset.mem_inter] at ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha.1
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ha.2⟩, rfl⟩
  have hbij_T₁ : T₁.card = (A ∩ B).card := by
    refine Finset.card_bij (fun j _ ↦ g j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_inter.2 ⟨hj.2, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
    · intro j₁ _ j₂ _ h
      exact hg h
    · intro a ha
      rw [Finset.mem_inter] at ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha.2
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, ha.1⟩, rfl⟩
  have hS₂_card : S₁ᶜ.card = T₁ᶜ.card := by
    have h1 := S₁.card_add_card_compl
    have h2 := T₁.card_add_card_compl
    omega
  let e₂ : ↥(S₁ᶜ : Finset (Fin k)) ≃ ↥(T₁ᶜ : Finset (Fin k)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S₁ᶜ)).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₂_card])).symm
  let matchOf (i : Fin k) (hi : i ∈ S₁) : {j : Fin k // g j = f i} := by
    have him : f i ∈ Finset.univ.image g := (Finset.mem_filter.1 hi).2
    exact ⟨Classical.choose (Finset.mem_image.1 him),
      (Classical.choose_spec (Finset.mem_image.1 him)).2⟩
  let toFun : Fin k → Fin k := fun i ↦
    if hi : i ∈ S₁ then (matchOf i hi).1 else (e₂ ⟨i, Finset.mem_compl.2 hi⟩).1
  have htoFun_inj : Function.Injective toFun := by
    intro i₁ i₂ heq
    by_cases h₁ : i₁ ∈ S₁ <;> by_cases h₂ : i₂ ∈ S₁
    · simp only [toFun, h₁, h₂, ↓reduceDIte] at heq
      have hg₁ := (matchOf i₁ h₁).2
      have hg₂ := (matchOf i₂ h₂).2
      rw [heq, hg₂] at hg₁
      exact hf hg₁.symm
    · simp only [toFun, h₁, h₂, ↓reduceDIte] at heq
      have hm₁ : (matchOf i₁ h₁).1 ∈ T₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (matchOf i₁ h₁).2.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i₁)⟩
      have hm₂ : (e₂ ⟨i₂, Finset.mem_compl.2 h₂⟩).1 ∈ T₁ᶜ :=
        (e₂ ⟨i₂, Finset.mem_compl.2 h₂⟩).2
      exact absurd (heq ▸ hm₁) (Finset.mem_compl.1 hm₂)
    · simp only [toFun, h₁, h₂, ↓reduceDIte] at heq
      have hm₁ : (e₂ ⟨i₁, Finset.mem_compl.2 h₁⟩).1 ∈ T₁ᶜ :=
        (e₂ ⟨i₁, Finset.mem_compl.2 h₁⟩).2
      have hm₂ : (matchOf i₂ h₂).1 ∈ T₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (matchOf i₂ h₂).2.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i₂)⟩
      exact absurd (heq.symm ▸ hm₂) (Finset.mem_compl.1 hm₁)
    · simp only [toFun, h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (e₂.injective (Subtype.ext heq))
  let σ : Fin k ≃ Fin k := Equiv.ofBijective toFun ((Finite.injective_iff_bijective).1 htoFun_inj)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  by_cases hi : i ∈ S₁
  · have hgi : g (σ i) = f i := by
      change g (toFun i) = f i
      simp only [toFun, hi, ↓reduceDIte]
      exact (matchOf i hi).2
    exact σ.injective (hg (hgi.trans hij))
  · exfalso
    apply hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, Finset.mem_image.2 ⟨σ j, Finset.mem_univ _, hij.symm⟩⟩

/-- Inside any cluster `dualCubeCluster n cls tag` (`2 ≤ n`), split the `n - 1` cluster neighbors
of `w` into `n - 2` distinct neighbors whose outside tags avoid a single forbidden tag `forbid`,
plus one remaining distinct cluster neighbor `wLast`. -/
theorem exists_cluster_neighbors_avoiding_one_tag {n : ℕ} (hn : 2 ≤ n) (cls : Bool)
    (tag forbid : Fin (n - 1) → Bool) {w : DualCubeVertex n}
    (hw : w ∈ dualCubeCluster n cls tag) :
    ∃ (wKeep : Fin (n - 2) → DualCubeVertex n) (wLast : DualCubeVertex n),
      Function.Injective wKeep ∧
      (∀ k, wKeep k ∈ dualCubeCluster n cls tag) ∧
      (∀ k, (dualCubeGraph n).Adj w (wKeep k)) ∧
      (∀ k, dualCubeTag (dualCubeOutside (wKeep k)) ≠ forbid) ∧
      Function.Injective (fun k ↦ dualCubeTag (dualCubeOutside (wKeep k))) ∧
      wLast ∈ dualCubeCluster n cls tag ∧
      (dualCubeGraph n).Adj w wLast ∧
      (∀ k, wLast ≠ wKeep k) := by
  classical
  let e := dualCubeClusterIso n cls tag
  let x₀ : Fin (n - 1) → Bool := e ⟨w, hw⟩
  let nbr₀ : Fin (n - 1) → DualCubeVertex n :=
    fun i ↦ (e.symm (Function.update x₀ i (!x₀ i))).1
  have hnbr_mem (i : Fin (n - 1)) : nbr₀ i ∈ dualCubeCluster n cls tag :=
    (e.symm (Function.update x₀ i (!x₀ i))).2
  have hnbr_adj (i : Fin (n - 1)) : (dualCubeGraph n).Adj w (nbr₀ i) := by
    change ((dualCubeGraph n).induce (dualCubeCluster n cls tag)).Adj
      ⟨w, hw⟩ (e.symm (Function.update x₀ i (!x₀ i)))
    rw [← e.map_rel_iff, e.apply_symm_apply]
    change (hypercubeGraph (n - 1)).Adj x₀ (Function.update x₀ i (!x₀ i))
    rw [hypercubeGraph_adj]
    refine ⟨i, by simp, fun j hj ↦ by simp [Function.update_of_ne hj]⟩
  have hnbr_inj : Function.Injective nbr₀ := by
    intro i j heq
    by_contra hij
    have hsub : e.symm (Function.update x₀ i (!x₀ i)) =
        e.symm (Function.update x₀ j (!x₀ j)) := Subtype.ext heq
    have hfun := e.symm.injective hsub
    have hval := congrFun hfun i
    simp only [Function.update_self, Function.update_of_ne hij] at hval
    exact Bool.not_ne_self (x₀ i) hval
  have htag_inj : Function.Injective (fun i ↦ dualCubeTag (dualCubeOutside (nbr₀ i))) :=
    fun _ _ h ↦ hnbr_inj (by
      by_contra hne
      exact (lem1_outside_ne (hnbr_mem _) (hnbr_mem _) hne).2 h)
  have hex : ∃ lastIdx : Fin (n - 1),
      ∀ i : Fin (n - 1), i ≠ lastIdx → dualCubeTag (dualCubeOutside (nbr₀ i)) ≠ forbid := by
    by_cases hhit : ∃ i₀ : Fin (n - 1), dualCubeTag (dualCubeOutside (nbr₀ i₀)) = forbid
    · obtain ⟨i₀, hi₀⟩ := hhit
      exact ⟨i₀, fun i hi hEq ↦ hi (htag_inj (hEq.trans hi₀.symm))⟩
    · push Not at hhit
      exact ⟨⟨0, by omega⟩, fun i _ ↦ hhit i⟩
  obtain ⟨lastIdx, hlast⟩ := hex
  have hhm : (n - 2) + 1 = n - 1 := by omega
  let finSub : Fin ((n - 2) + 1) → Fin (n - 1) := Fin.cast hhm
  have hfinSub_inj : Function.Injective finSub := Fin.cast_injective hhm
  let lastCast : Fin ((n - 2) + 1) := lastIdx.cast hhm.symm
  let wKeep : Fin (n - 2) → DualCubeVertex n := fun k ↦ nbr₀ (finSub (lastCast.succAbove k))
  let wLast : DualCubeVertex n := nbr₀ lastIdx
  have hwKeep_inj : Function.Injective wKeep :=
    hnbr_inj.comp (hfinSub_inj.comp (Fin.succAbove_right_injective))
  refine ⟨wKeep, wLast, hwKeep_inj, fun k ↦ hnbr_mem _, fun k ↦ hnbr_adj _,
    fun k ↦ hlast _ ?_, fun k₁ k₂ h ↦ hwKeep_inj (by
      by_contra hne
      exact (lem1_outside_ne (hnbr_mem _) (hnbr_mem _) hne).2 h),
    hnbr_mem lastIdx, hnbr_adj lastIdx, fun k h ↦ ?_⟩
  · intro heq
    exact lastCast.succAbove_ne k
      (hfinSub_inj (show finSub (lastCast.succAbove k) = finSub lastCast from heq))
  · have hne := hnbr_inj h.symm
    exact lastCast.succAbove_ne k
      (hfinSub_inj (show finSub (lastCast.succAbove k) = finSub lastCast from hne))

end ClusterPaths

end Papers.arxiv_1803_10414
