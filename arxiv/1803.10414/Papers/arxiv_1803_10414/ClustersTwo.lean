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
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
public import Papers.arxiv_1803_10414.Prelims

import PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.Basic
import Papers.arxiv_1803_10414.ClusterPaths
import Papers.arxiv_1803_10414.SubclusterTrees
import Papers.arxiv_1803_10414.SupportAvoidance

/-!
# Four-Vertex Steiner Tree Packing Across Two Dual-Cube Clusters

Formalizes Theorem  of
*Two kinds of generalized connectivity of dual cubes* (`arXiv:1803.10414v1`) inside
`Papers.arxiv_1803_10414`:

* `thm_two_clusters_steiner`: any four distinct vertices of `dualCubeGraph n` (`4 ≤ n`) lying in
  exactly two clusters admit `n - 1` internally disjoint Steiner trees.

## Source correspondence

Corresponds to  (Cases 1–4) of `dualcubes.tex`
(`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1803_10414

open SimpleGraph Finset

/-! ### 1. Shared Subgraph-Gluing, Disjointness, and Cluster Helpers -/

section Helpers

private abbrev outEdge {n : ℕ} (v : DualCubeVertex n) : (dualCubeGraph n).Subgraph :=
  (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside v)

private lemma sub4_subset {α : Type*} {x y z w : α} {A : Set α}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A) : ({x, y, z, w} : Set α) ⊆ A := by
  rintro v (rfl | rfl | rfl | rfl) <;> assumption

private lemma connected_sup_mem {V : Type*} {G : SimpleGraph V} {A B : G.Subgraph}
    {v : V} (hA : A.Connected) (hB : B.Connected) (hvA : v ∈ A.verts) (hvB : v ∈ B.verts) :
    (A ⊔ B).Connected :=
  subgraph_connected_sup hA hB ⟨v, hvA, hvB⟩

private lemma connected_outEdge_sup {n : ℕ} {v : DualCubeVertex n}
    {A : (dualCubeGraph n).Subgraph} (hA : A.Connected) (hv : dualCubeOutside v ∈ A.verts) :
    (outEdge v ⊔ A).Connected :=
  connected_sup_mem (Subgraph.subgraphOfAdj_connected (adj_dualCubeOutside v)) hA (by simp) hv

private lemma verts_outEdge_sup {n : ℕ} {v : DualCubeVertex n}
    {A : (dualCubeGraph n).Subgraph} (hv : dualCubeOutside v ∈ A.verts) :
    (outEdge v ⊔ A).verts = insert v A.verts := by
  rw [Subgraph.verts_sup, subgraphOfAdj_verts]
  ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ((rfl | rfl) | h); exacts [Or.inl rfl, Or.inr hv, Or.inr h],
    by rintro (rfl | h); exacts [Or.inl (Or.inl rfl), Or.inr h]⟩

private lemma disjoint_edgeSet_subgraphOfAdj_left {V : Type*} {G : SimpleGraph V}
    {A : G.Subgraph} {a b : V} (hadj : G.Adj a b) (h : ¬ (a ∈ A.verts ∧ b ∈ A.verts)) :
    Disjoint (G.subgraphOfAdj hadj).edgeSet A.edgeSet := by
  rw [Set.disjoint_left]; intro e he1 he2
  rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he1; subst he1
  exact h ⟨A.mem_verts_of_mem_edge he2 (Sym2.mem_mk_left _ _),
    A.mem_verts_of_mem_edge he2 (Sym2.mem_mk_right _ _)⟩

private lemma disjoint_edgeSet_subgraphOfAdj_right {V : Type*} {G : SimpleGraph V}
    {A : G.Subgraph} {a b : V} (hadj : G.Adj a b) (h : ¬ (a ∈ A.verts ∧ b ∈ A.verts)) :
    Disjoint A.edgeSet (G.subgraphOfAdj hadj).edgeSet :=
  (disjoint_edgeSet_subgraphOfAdj_left hadj h).symm

private lemma eq_of_mem_dualCubeCluster_both {n : ℕ} {c₁ c₂ : Bool}
    {t₁ t₂ : Fin (n - 1) → Bool} {v : DualCubeVertex n}
    (h₁ : v ∈ dualCubeCluster n c₁ t₁) (h₂ : v ∈ dualCubeCluster n c₂ t₂) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  rw [mem_dualCubeCluster] at h₁ h₂
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

private lemma dualCubeOutside_mem_true {n : ℕ} {t : Fin (n - 1) → Bool}
    {u : DualCubeVertex n} (hu : u ∈ dualCubeCluster n false t) :
    dualCubeOutside u ∈ dualCubeCluster n true (dualCubeTag (dualCubeOutside u)) := by
  rw [mem_dualCubeCluster] at hu ⊢; exact ⟨by simp [hu.1], rfl⟩

private lemma dualCubeOutside_mem_false {n : ℕ} {t : Fin (n - 1) → Bool}
    {u : DualCubeVertex n} (hu : u ∈ dualCubeCluster n true t) :
    dualCubeOutside u ∈ dualCubeCluster n false (dualCubeTag (dualCubeOutside u)) := by
  rw [mem_dualCubeCluster] at hu ⊢; exact ⟨by simp [hu.1], rfl⟩

private lemma clusterBlock_twoCluster_connected (n : ℕ) (t₀ t₁ : Fin (n - 1) → Bool) :
    (clusterBlock n (dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁)).Connected := by
  have heq : dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁ =
      (⋃ i ∈ ({t₀} : Set (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
        (⋃ j ∈ ({t₁} : Set (Fin (n - 1) → Bool)), dualCubeCluster n true j) := by simp
  rw [heq]; exact clusterBlock_biUnion_dualCubeCluster_connected
    (Set.singleton_nonempty t₀) (Set.singleton_nonempty t₁)

private lemma clusterBlock_threeCluster_connected (n : ℕ) (t₀ r₁ r₂ : Fin (n - 1) → Bool) :
    (clusterBlock n (dualCubeCluster n false t₀ ∪
      (dualCubeCluster n true r₁ ∪ dualCubeCluster n true r₂))).Connected := by
  have heq : dualCubeCluster n false t₀ ∪
      (dualCubeCluster n true r₁ ∪ dualCubeCluster n true r₂) =
      (⋃ i ∈ ({t₀} : Set (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
        (⋃ j ∈ ({r₁, r₂} : Set (Fin (n - 1) → Bool)), dualCubeCluster n true j) := by simp
  rw [heq]; exact clusterBlock_biUnion_dualCubeCluster_connected
    (Set.singleton_nonempty t₀) (Set.insert_nonempty r₁ {r₂})

private def complClusterSet (n : ℕ) (F₀ F₁ : Finset (Fin (n - 1) → Bool)) :
    Set (DualCubeVertex n) :=
  ((⋃ i ∈ F₀, dualCubeCluster n false i) ∪ (⋃ j ∈ F₁, dualCubeCluster n true j))ᶜ

private lemma mem_complClusterSet_false {n : ℕ} {F₀ F₁ : Finset (Fin (n - 1) → Bool)}
    {v : DualCubeVertex n} (hv : v.2.2 = false) :
    v ∈ complClusterSet n F₀ F₁ ↔ dualCubeTag v ∉ F₀ := by
  simp [complClusterSet, mem_dualCubeCluster, hv]

private lemma mem_complClusterSet_true {n : ℕ} {F₀ F₁ : Finset (Fin (n - 1) → Bool)}
    {v : DualCubeVertex n} (hv : v.2.2 = true) :
    v ∈ complClusterSet n F₀ F₁ ↔ dualCubeTag v ∉ F₁ := by
  simp [complClusterSet, mem_dualCubeCluster, hv]

private lemma disjoint_compl_false {n : ℕ}
    {F₀ F₁ : Finset (Fin (n - 1) → Bool)} {t : Fin (n - 1) → Bool} (ht : t ∈ F₀) :
    Disjoint (dualCubeCluster n false t) (complClusterSet n F₀ F₁) := by
  rw [Set.disjoint_left]; intro v hv hK
  have hv' := mem_dualCubeCluster.1 hv
  rw [mem_complClusterSet_false hv'.1, hv'.2] at hK; exact hK ht

private lemma disjoint_compl_true {n : ℕ}
    {F₀ F₁ : Finset (Fin (n - 1) → Bool)} {t : Fin (n - 1) → Bool} (ht : t ∈ F₁) :
    Disjoint (dualCubeCluster n true t) (complClusterSet n F₀ F₁) := by
  rw [Set.disjoint_left]; intro v hv hK
  have hv' := mem_dualCubeCluster.1 hv
  rw [mem_complClusterSet_true hv'.1, hv'.2] at hK; exact hK ht

private def starOut3 {n : ℕ} (a b c : DualCubeVertex n) (R : (dualCubeGraph n).Subgraph) :
    (dualCubeGraph n).Subgraph :=
  outEdge a ⊔ (outEdge b ⊔ (outEdge c ⊔ R))

private lemma starOut3_verts {n : ℕ} {a b c : DualCubeVertex n}
    {R : (dualCubeGraph n).Subgraph} (ha : dualCubeOutside a ∈ R.verts)
    (hb : dualCubeOutside b ∈ R.verts) (hc : dualCubeOutside c ∈ R.verts) :
    (starOut3 a b c R).verts = {a, b, c} ∪ R.verts := by
  have hb' : dualCubeOutside b ∈ (outEdge c ⊔ R).verts := by
    rw [verts_outEdge_sup hc]; exact Set.mem_insert_of_mem c hb
  have ha' : dualCubeOutside a ∈ (outEdge b ⊔ (outEdge c ⊔ R)).verts := by
    rw [verts_outEdge_sup hb', verts_outEdge_sup hc]
    exact Set.mem_insert_of_mem b (Set.mem_insert_of_mem c ha)
  rw [starOut3, verts_outEdge_sup ha', verts_outEdge_sup hb', verts_outEdge_sup hc]
  ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma starOut3_connected {n : ℕ} {a b c : DualCubeVertex n}
    {R : (dualCubeGraph n).Subgraph} (hR : R.Connected) (ha : dualCubeOutside a ∈ R.verts)
    (hb : dualCubeOutside b ∈ R.verts) (hc : dualCubeOutside c ∈ R.verts) :
    (starOut3 a b c R).Connected :=
  connected_outEdge_sup (connected_outEdge_sup (connected_outEdge_sup hR hc) (Or.inr hb))
    (Or.inr (Or.inr ha))

private lemma starOut3_edgeSet_disjoint {n : ℕ} {a b c : DualCubeVertex n}
    {R H : (dualCubeGraph n).Subgraph} (ha : dualCubeOutside a ∉ H.verts)
    (hb : dualCubeOutside b ∉ H.verts) (hc : dualCubeOutside c ∉ H.verts)
    (hR : Disjoint H.edgeSet R.edgeSet) : Disjoint H.edgeSet (starOut3 a b c R).edgeSet := by
  simp only [starOut3, Subgraph.edgeSet_sup, Set.disjoint_union_right]
  exact ⟨disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside a) fun h ↦ ha h.2,
    disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside b) fun h ↦ hb h.2,
    disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside c) fun h ↦ hc h.2, hR⟩

private def bridgeSubgraph {n : ℕ} (A : (dualCubeGraph n).Subgraph) (u : DualCubeVertex n)
    (M : Set (DualCubeVertex n)) (v : DualCubeVertex n) (B : (dualCubeGraph n).Subgraph) :
    (dualCubeGraph n).Subgraph :=
  A ⊔ (outEdge u ⊔ (clusterBlock n M ⊔ (outEdge v ⊔ B)))

private lemma bridgeSubgraph_verts {n : ℕ} {A B : (dualCubeGraph n).Subgraph}
    {u v : DualCubeVertex n} {M : Set (DualCubeVertex n)}
    (huA : u ∈ A.verts) (huM : dualCubeOutside u ∈ M)
    (hvM : dualCubeOutside v ∈ M) (hvB : v ∈ B.verts) :
    (bridgeSubgraph A u M v B).verts = A.verts ∪ M ∪ B.verts := by
  ext w; simp only [bridgeSubgraph, Subgraph.verts_sup, subgraphOfAdj_verts, clusterBlock_verts,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | (rfl | rfl) | h | (rfl | rfl) | h)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inl huA), Or.inl (Or.inr huM), Or.inl (Or.inr h),
      Or.inr hvB, Or.inl (Or.inr hvM), Or.inr h]
  · rintro ((h | h) | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inr h)))]

private lemma bridgeSubgraph_connected {n : ℕ} {A B : (dualCubeGraph n).Subgraph}
    {u v : DualCubeVertex n} {M : Set (DualCubeVertex n)}
    (hA : A.Connected) (hM : (clusterBlock n M).Connected) (hB : B.Connected)
    (huA : u ∈ A.verts) (huM : dualCubeOutside u ∈ M)
    (hvM : dualCubeOutside v ∈ M) (hvB : v ∈ B.verts) :
    (bridgeSubgraph A u M v B).Connected := by
  have c3 : (outEdge v ⊔ B).Connected :=
    connected_sup_mem (Subgraph.subgraphOfAdj_connected (adj_dualCubeOutside v)) hB (by simp) hvB
  have c2 : (clusterBlock n M ⊔ (outEdge v ⊔ B)).Connected :=
    connected_sup_mem hM c3 hvM (by simp [Subgraph.verts_sup, subgraphOfAdj_verts])
  have c1 : (outEdge u ⊔ (clusterBlock n M ⊔ (outEdge v ⊔ B))).Connected :=
    connected_outEdge_sup c2 (Or.inl huM)
  exact connected_sup_mem hA c1 huA (by simp [Subgraph.verts_sup, subgraphOfAdj_verts])

private lemma bridgeSubgraph_edgeSet_disjoint {n : ℕ}
    {A₁ B₁ A₂ B₂ : (dualCubeGraph n).Subgraph} {u₁ v₁ u₂ v₂ : DualCubeVertex n}
    {M₁ M₂ : Set (DualCubeVertex n)}
    (hu₁M : dualCubeOutside u₁ ∈ M₁) (hv₁M : dualCubeOutside v₁ ∈ M₁)
    (hu₂A : u₂ ∈ A₂.verts) (hu₂M : dualCubeOutside u₂ ∈ M₂)
    (hv₂M : dualCubeOutside v₂ ∈ M₂) (hv₂B : v₂ ∈ B₂.verts)
    (hAA : Disjoint A₁.edgeSet A₂.edgeSet) (hBB : Disjoint B₁.edgeSet B₂.edgeSet)
    (hAM : Disjoint A₁.verts M₂) (hMA : Disjoint M₁ A₂.verts)
    (hAB : Disjoint A₁.verts B₂.verts) (hBA : Disjoint B₁.verts A₂.verts)
    (hBM : Disjoint B₁.verts M₂) (hMB : Disjoint M₁ B₂.verts) (hMM : Disjoint M₁ M₂) :
    Disjoint (bridgeSubgraph A₁ u₁ M₁ v₁ B₁).edgeSet
      (bridgeSubgraph A₂ u₂ M₂ v₂ B₂).edgeSet := by
  have h2 := bridgeSubgraph_verts hu₂A hu₂M hv₂M hv₂B
  have hM1 : Disjoint M₁ (bridgeSubgraph A₂ u₂ M₂ v₂ B₂).verts := by
    rw [h2, Set.disjoint_left]; rintro x hx ((h | h) | h)
    exacts [Set.disjoint_left.1 hMA hx h, Set.disjoint_left.1 hMM hx h,
      Set.disjoint_left.1 hMB hx h]
  rw [bridgeSubgraph]; simp only [Subgraph.edgeSet_sup, Set.disjoint_union_left]
  refine ⟨?_, disjoint_edgeSet_subgraphOfAdj_left (adj_dualCubeOutside u₁)
      fun h ↦ Set.disjoint_left.1 hM1 hu₁M h.2, disjoint_edgeSet_of_disjoint_verts hM1,
    disjoint_edgeSet_subgraphOfAdj_left (adj_dualCubeOutside v₁)
      fun h ↦ Set.disjoint_left.1 hM1 hv₁M h.2, ?_⟩
  · simp only [bridgeSubgraph, Subgraph.edgeSet_sup, Set.disjoint_union_right]
    exact ⟨hAA, disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside u₂)
        fun h ↦ Set.disjoint_left.1 hAM h.2 hu₂M, disjoint_edgeSet_of_disjoint_verts hAM,
      disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside v₂)
        fun h ↦ Set.disjoint_left.1 hAM h.2 hv₂M, disjoint_edgeSet_of_disjoint_verts hAB⟩
  · simp only [bridgeSubgraph, Subgraph.edgeSet_sup, Set.disjoint_union_right]
    exact ⟨disjoint_edgeSet_of_disjoint_verts hBA,
      disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside u₂)
        fun h ↦ Set.disjoint_left.1 hBM h.2 hu₂M, disjoint_edgeSet_of_disjoint_verts hBM,
      disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside v₂)
        fun h ↦ Set.disjoint_left.1 hBM h.2 hv₂M, hBB⟩

private lemma bridgeSubgraph_pair_inter {n : ℕ} {A₁ B₁ A₂ B₂ : (dualCubeGraph n).Subgraph}
    {u₁ v₁ u₂ v₂ : DualCubeVertex n} {M₁ M₂ CA CB S_A S_B : Set (DualCubeVertex n)}
    (hu₁A : u₁ ∈ A₁.verts) (hu₁M : dualCubeOutside u₁ ∈ M₁) (hv₁M : dualCubeOutside v₁ ∈ M₁)
    (hv₁B : v₁ ∈ B₁.verts) (hu₂A : u₂ ∈ A₂.verts) (hu₂M : dualCubeOutside u₂ ∈ M₂)
    (hv₂M : dualCubeOutside v₂ ∈ M₂) (hv₂B : v₂ ∈ B₂.verts)
    (hA₁ : A₁.verts ⊆ CA) (hA₂ : A₂.verts ⊆ CA) (hB₁ : B₁.verts ⊆ CB) (hB₂ : B₂.verts ⊆ CB)
    (hCAB : Disjoint CA CB) (hCM₁ : Disjoint CA M₁) (hCM₂ : Disjoint CA M₂)
    (hBM₁ : Disjoint CB M₁) (hBM₂ : Disjoint CB M₂) (hMM : Disjoint M₁ M₂)
    (hA_int : A₁.verts ∩ A₂.verts ⊆ S_A) (hB_int : B₁.verts ∩ B₂.verts ⊆ S_B) :
    (bridgeSubgraph A₁ u₁ M₁ v₁ B₁).verts ∩ (bridgeSubgraph A₂ u₂ M₂ v₂ B₂).verts ⊆
      S_A ∪ S_B := by
  rw [bridgeSubgraph_verts hu₁A hu₁M hv₁M hv₁B, bridgeSubgraph_verts hu₂A hu₂M hv₂M hv₂B]
  rintro w ⟨(h1 | h1) | h1, (h2 | h2) | h2⟩
  exacts [Or.inl (hA_int ⟨h1, h2⟩), (Set.disjoint_left.1 hCM₂ (hA₁ h1) h2).elim,
    (Set.disjoint_left.1 hCAB (hA₁ h1) (hB₂ h2)).elim,
    (Set.disjoint_left.1 hCM₁ (hA₂ h2) h1).elim, (Set.disjoint_left.1 hMM h1 h2).elim,
    (Set.disjoint_left.1 hBM₁ (hB₂ h2) h1).elim,
    (Set.disjoint_left.1 hCAB (hA₂ h2) (hB₁ h1)).elim,
    (Set.disjoint_left.1 hBM₂ (hB₁ h1) h2).elim, Or.inr (hB_int ⟨h1, h2⟩)]

private lemma exists_steiner_of_split {n : ℕ} (_hn : 2 ≤ n) {S : Set (DualCubeVertex n)}
    (H : Fin (n - 2) → (dualCubeGraph n).Subgraph) (L : (dualCubeGraph n).Subgraph)
    (hH_conn : ∀ i, (H i).Connected) (hH_sub : ∀ i, S ⊆ (H i).verts)
    (hH_inter : Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ S)
    (hH_edge : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    (hL_conn : L.Connected) (hL_sub : S ⊆ L.verts)
    (hHL_inter : ∀ i, (H i).verts ∩ L.verts ⊆ S)
    (hHL_edge : ∀ i, Disjoint (H i).edgeSet L.edgeSet) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  let F : Fin (n - 1) → (dualCubeGraph n).Subgraph :=
    fun i ↦ if hi : i.1 < n - 2 then H ⟨i.1, hi⟩ else L
  refine exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs (H := F) ?_ ?_ ?_ ?_
  · intro i; by_cases hi : i.1 < n - 2 <;> simp only [F, hi, ↓reduceDIte] <;>
      [exact hH_conn _; exact hL_conn]
  · intro i; by_cases hi : i.1 < n - 2 <;> simp only [F, hi, ↓reduceDIte] <;>
      [exact hH_sub _; exact hL_sub]
  · intro i j hij; by_cases hi : i.1 < n - 2 <;> by_cases hj : j.1 < n - 2
    · simp only [F, hi, hj, ↓reduceDIte]
      exact hH_inter fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [F, hi, hj, ↓reduceDIte]; exact hHL_inter _
    · simp only [F, hi, hj, ↓reduceDIte]; rw [Set.inter_comm]; exact hHL_inter _
    · exfalso; exact hij (Fin.ext (by omega))
  · intro i j hij; by_cases hi : i.1 < n - 2 <;> by_cases hj : j.1 < n - 2
    · simp only [F, hi, hj, ↓reduceDIte]
      exact hH_edge fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [F, hi, hj, ↓reduceDIte]; exact hHL_edge _
    · simp only [F, hi, hj, ↓reduceDIte]; exact (hHL_edge _).symm
    · exfalso; exact hij (Fin.ext (by omega))

end Helpers

/-! ### 2. Cases 1–4 of  -/

section Cases

private lemma two_clusters_case1 {n : ℕ} (hn : 4 ≤ n) {t₁ t₂ : Fin (n - 1) → Bool}
    (ht : t₁ ≠ t₂) {x y z w : DualCubeVertex n}
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n false t₁) (hw : w ∈ dualCubeCluster n false t₂)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  classical
  let S : Set (DualCubeVertex n) := {x, y, z, w}
  obtain ⟨H₀, Y, hH₀_conn, hH₀_sub, hH₀_clust, hY_inj, hY_mem, hY_not, hH₀_inter, hH₀_edge⟩ :=
    exists_subcluster_trees_three hn t₁ hx hy hz hxy hxz hyz
  let r : Fin (n - 2) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (Y i))
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    exact (lem1_outside_ne (hH₀_clust i (hY_mem i)) (hH₀_clust j (hY_mem j))
      (hY_inj.ne hne)).2 hij
  obtain ⟨wKeep, hwKeep_inj, hwKeep_mem, hwKeep_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₂ r hr_inj
  let F : Finset (Fin (n - 1) → Bool) := Finset.univ.image r
  have hF_card : F.card + 1 ≤ 2 ^ (n - 1) := by
    have h1 : F.card ≤ n - 2 := Finset.card_image_le.trans_eq (Finset.card_fin _)
    have hpow := add_two_le_two_pow_sub_one hn; omega
  obtain ⟨wLast0, -, hwLast_mem0, hwLast_not0, -⟩ :=
    exists_cluster_vertices_avoiding_tags n false t₂ F hF_card
  let wLast : DualCubeVertex n := wLast0 0
  have hwLast_mem : wLast ∈ dualCubeCluster n false t₂ := hwLast_mem0 0
  have hwLast_notF : dualCubeTag (dualCubeOutside wLast) ∉ F := hwLast_not0 0
  have hwLast_ne (i : Fin (n - 2)) : wLast ≠ wKeep i := fun heq ↦ hwLast_notF (by
    rw [heq, hwKeep_tag i]; exact Finset.mem_image_of_mem r (Finset.mem_univ i))
  let wTarget : Fin (n - 1) → DualCubeVertex n :=
    fun i ↦ if hi : i.1 < n - 2 then wKeep ⟨i.1, hi⟩ else wLast
  have hwTarget_inj : Function.Injective wTarget := fun i j heq ↦ by
    by_cases hi : i.1 < n - 2 <;> by_cases hj : j.1 < n - 2
    · simp only [wTarget, hi, hj, ↓reduceDIte] at heq
      exact Fin.ext (by simpa using congrArg Fin.val (hwKeep_inj heq))
    · simp only [wTarget, hi, hj, ↓reduceDIte] at heq; exact (hwLast_ne _ heq.symm).elim
    · simp only [wTarget, hi, hj, ↓reduceDIte] at heq; exact (hwLast_ne _ heq).elim
    · exact Fin.ext (by omega)
  have hwTarget_mem (i : Fin (n - 1)) : wTarget i ∈ dualCubeCluster n false t₂ := by
    by_cases hi : i.1 < n - 2 <;> simp only [wTarget, hi, ↓reduceDIte] <;>
      [exact hwKeep_mem _; exact hwLast_mem]
  obtain ⟨Q, -, hQclust, -, hQverts, hQedge⟩ :=
    exists_fan_in_cluster_indexed (by omega : 2 ≤ n) false t₂ hw (le_refl _)
      hwTarget_inj hwTarget_mem
  let lastIdx : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hwTarget_last : wTarget lastIdx = wLast := by simp [wTarget, lastIdx]
  have hwTarget_lt (i : Fin (n - 2)) : wTarget ⟨i.1, by omega⟩ = wKeep i := by
    simp [wTarget, i.isLt]
  let F₀ : Finset (Fin (n - 1) → Bool) := {t₁, t₂}
  have hF₀ : F₀.card < 2 ^ (n - 1) := by
    have hc : F₀.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hpow := add_two_le_two_pow_sub_one hn; omega
  let K : Set (DualCubeVertex n) := complClusterSet n F₀ F
  have hK_conn : (clusterBlock n K).Connected :=
    clusterBlock_compl_biUnion_dualCubeCluster_connected F₀ F hF₀ (by omega)
  have hout_K {v : DualCubeVertex n} (hv : v ∈ dualCubeCluster n false t₁)
      (hv_ne : ∀ i, v ≠ Y i) : dualCubeOutside v ∈ K := by
    rw [mem_complClusterSet_true (by simp [(mem_dualCubeCluster.1 hv).1])]
    intro hmem; obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    exact hv_ne i (by
      by_contra hne; exact (lem1_outside_ne hv (hH₀_clust i (hY_mem i)) hne).2 hi.symm)
  have hxK := hout_K hx fun i h ↦ hY_not i (by simp [h])
  have hyK := hout_K hy fun i h ↦ hY_not i (by simp [h])
  have hzK := hout_K hz fun i h ↦ hY_not i (by simp [h])
  have hwLastK : dualCubeOutside wLast ∈ K := by
    rw [mem_complClusterSet_true (by simp [(mem_dualCubeCluster.1 hwLast_mem).1])]
    exact hwLast_notF
  have hY1 (i : Fin (n - 2)) : dualCubeOutside (Y i) ∈ dualCubeCluster n true (r i) :=
    dualCubeOutside_mem_true (hH₀_clust i (hY_mem i))
  have hwK1 (i : Fin (n - 2)) : dualCubeOutside (wKeep i) ∈ dualCubeCluster n true (r i) := by
    have h := dualCubeOutside_mem_true (hwKeep_mem i); rwa [hwKeep_tag i] at h
  have hwKm (i : Fin (n - 2)) : wKeep i ∈ (Q ⟨i.1, by omega⟩).toSubgraph.verts := by
    rw [← hwTarget_lt i]; exact (Q _).mem_verts_toSubgraph.2 (Q _).end_mem_support
  have hwLm : wLast ∈ (Q lastIdx).toSubgraph.verts := by
    rw [← hwTarget_last]; exact (Q lastIdx).mem_verts_toSubgraph.2 (Q lastIdx).end_mem_support
  let H : Fin (n - 2) → (dualCubeGraph n).Subgraph := fun i ↦
    bridgeSubgraph (H₀ i) (Y i) (dualCubeCluster n true (r i)) (wKeep i)
      (Q ⟨i.1, by omega⟩).toSubgraph
  let R : (dualCubeGraph n).Subgraph :=
    (outEdge wLast ⊔ clusterBlock n K) ⊔ (Q lastIdx).toSubgraph
  let L : (dualCubeGraph n).Subgraph := starOut3 x y z R
  have hR_verts : R.verts = K ∪ (Q lastIdx).toSubgraph.verts := by
    rw [Subgraph.verts_sup, verts_outEdge_sup hwLastK, clusterBlock_verts]
    ext v; simp only [Set.mem_union, Set.mem_insert_iff]
    exact ⟨by rintro ((rfl | h) | h); exacts [Or.inr hwLm, Or.inl h, Or.inr h],
      by rintro (h | h); exacts [Or.inl (Or.inr h), Or.inr h]⟩
  have hR_conn : R.Connected :=
    connected_sup_mem (connected_outEdge_sup hK_conn hwLastK)
      (Q lastIdx).toSubgraph_connected (by simp) hwLm
  have hH_verts (i : Fin (n - 2)) :
      (H i).verts = (H₀ i).verts ∪ dualCubeCluster n true (r i) ∪
        (Q ⟨i.1, by omega⟩).toSubgraph.verts :=
    bridgeSubgraph_verts (hY_mem i) (hY1 i) (hwK1 i) (hwKm i)
  have hL_verts : L.verts = {x, y, z} ∪ (K ∪ (Q lastIdx).toSubgraph.verts) :=
    (starOut3_verts (hR_verts ▸ Or.inl hxK) (hR_verts ▸ Or.inl hyK)
      (hR_verts ▸ Or.inl hzK)).trans (by rw [hR_verts])
  have hH_conn (i : Fin (n - 2)) : (H i).Connected :=
    bridgeSubgraph_connected (hH₀_conn i) (clusterBlock_dualCubeCluster_connected n true (r i))
      (Q _).toSubgraph_connected (hY_mem i) (hY1 i) (hwK1 i) (hwKm i)
  have hL_conn : L.Connected :=
    starOut3_connected hR_conn (hR_verts ▸ Or.inl hxK) (hR_verts ▸ Or.inl hyK)
      (hR_verts ▸ Or.inl hzK)
  have hC12 : Disjoint (dualCubeCluster n false t₁) (dualCubeCluster n false t₂) :=
    dualCubeCluster_disjoint (Or.inr ht)
  have hCM1 (i : Fin (n - 2)) :
      Disjoint (dualCubeCluster n false t₁) (dualCubeCluster n true (r i)) :=
    dualCubeCluster_disjoint (Or.inl (by decide))
  have hCM2 (i : Fin (n - 2)) :
      Disjoint (dualCubeCluster n false t₂) (dualCubeCluster n true (r i)) :=
    dualCubeCluster_disjoint (Or.inl (by decide))
  have hQ_sub (k : Fin (n - 1)) : (Q k).toSubgraph.verts ⊆ dualCubeCluster n false t₂ :=
    fun v hv ↦ hQclust k v ((Q k).mem_verts_toSubgraph.1 hv)
  have hHK_disj (i : Fin (n - 2)) : Disjoint (H i).verts K := by
    rw [hH_verts i, Set.disjoint_left]; rintro v ((h1 | h2) | h3) hvK
    · exact Set.disjoint_left.1 (disjoint_compl_false (by simp [F₀])) (hH₀_clust i h1) hvK
    · exact Set.disjoint_left.1 (disjoint_compl_true (Finset.mem_image_of_mem r
        (Finset.mem_univ i))) h2 hvK
    · exact Set.disjoint_left.1 (disjoint_compl_false (by simp [F₀])) (hQ_sub _ h3) hvK
  refine exists_steiner_of_split (by omega) H L hH_conn
    (fun i ↦ by
      rw [hH_verts i]
      exact sub4_subset (Or.inl (Or.inl (hH₀_sub i (by simp))))
        (Or.inl (Or.inl (hH₀_sub i (by simp)))) (Or.inl (Or.inl (hH₀_sub i (by simp))))
        (Or.inr ((Q _).mem_verts_toSubgraph.2 (Q _).start_mem_support)))
    (fun i j hij ↦ by
      have hne : (⟨i.1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.1, by omega⟩ :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      exact (bridgeSubgraph_pair_inter (hY_mem i) (hY1 i) (hwK1 i) (hwKm i)
        (hY_mem j) (hY1 j) (hwK1 j) (hwKm j) (hH₀_clust i) (hH₀_clust j) (hQ_sub _) (hQ_sub _)
        hC12 (hCM1 i) (hCM1 j) (hCM2 i) (hCM2 j) (dualCubeCluster_disjoint (Or.inr (hr_inj.ne hij)))
        (by rw [hH₀_inter hij]) (by rw [hQverts hne])).trans
        (by rintro v ((rfl | rfl | rfl) | rfl) <;> simp))
    (fun i j hij ↦ by
      have hne : (⟨i.1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.1, by omega⟩ :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      exact bridgeSubgraph_edgeSet_disjoint (hY1 i) (hwK1 i) (hY_mem j) (hY1 j) (hwK1 j) (hwKm j)
        (hH₀_edge hij) (hQedge hne) ((hCM1 j).mono_left (hH₀_clust i))
        ((hCM1 i).symm.mono_right (hH₀_clust j)) (hC12.mono (hH₀_clust i) (hQ_sub _))
        (hC12.symm.mono (hQ_sub _) (hH₀_clust j)) ((hCM2 j).mono_left (hQ_sub _))
        ((hCM2 i).symm.mono_right (hQ_sub _)) (dualCubeCluster_disjoint (Or.inr (hr_inj.ne hij))))
    hL_conn (by
      rw [hL_verts]
      exact sub4_subset (by simp) (by simp) (by simp)
        (Or.inr (Or.inr ((Q lastIdx).mem_verts_toSubgraph.2 (Q lastIdx).start_mem_support))))
    (fun i ↦ by
      rintro v ⟨hvi, hvL⟩
      have hne : (⟨i.1, by omega⟩ : Fin (n - 1)) ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
      rw [hL_verts] at hvL; rcases hvL with (rfl | rfl | rfl) | hvK | hvQ
      exacts [by simp, by simp, by simp,
        (Set.disjoint_left.1 (hHK_disj i) hvi hvK).elim, by
          rw [hH_verts i] at hvi; rcases hvi with (h1 | h2) | h3
          · exact (Set.disjoint_left.1 hC12 (hH₀_clust i h1) (hQ_sub lastIdx hvQ)).elim
          · exact (Set.disjoint_left.1 (hCM2 i) (hQ_sub lastIdx hvQ) h2).elim
          · have hm : v ∈ (Q ⟨i.1, by omega⟩).toSubgraph.verts ∩
                (Q lastIdx).toSubgraph.verts := ⟨h3, hvQ⟩
            rw [hQverts hne] at hm; rw [hm]; simp])
    (fun i ↦ by
      have hne : (⟨i.1, by omega⟩ : Fin (n - 1)) ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; simp [lastIdx] at this; omega
      have hK_not (v : DualCubeVertex n) (hvK : v ∈ K) : v ∉ (H i).verts :=
        fun h ↦ Set.disjoint_left.1 (hHK_disj i) h hvK
      refine starOut3_edgeSet_disjoint (hK_not _ hxK) (hK_not _ hyK) (hK_not _ hzK) ?_
      simp only [R, Subgraph.edgeSet_sup, Set.disjoint_union_right]
      refine ⟨⟨disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside wLast)
          fun h ↦ hK_not _ hwLastK h.2, disjoint_edgeSet_of_disjoint_verts (hHK_disj i)⟩, ?_⟩
      simp only [H, bridgeSubgraph, Subgraph.edgeSet_sup, Set.disjoint_union_left]
      exact ⟨disjoint_edgeSet_of_disjoint_verts (hC12.mono (hH₀_clust i) (hQ_sub lastIdx)),
        disjoint_edgeSet_subgraphOfAdj_left (adj_dualCubeOutside (Y i)) fun h ↦
          Set.disjoint_left.1 (hCM2 i) (hQ_sub lastIdx h.2) (hY1 i),
        disjoint_edgeSet_of_disjoint_verts ((hCM2 i).symm.mono_right (hQ_sub lastIdx)),
        disjoint_edgeSet_subgraphOfAdj_left (adj_dualCubeOutside (wKeep i)) fun h ↦
          Set.disjoint_left.1 (hCM2 i) (hQ_sub lastIdx h.2) (hwK1 i), hQedge hne⟩)

private lemma case2_finish_w0 {n : ℕ} (hn : 4 ≤ n) {S : Set (DualCubeVertex n)}
    {x y z w : DualCubeVertex n} (hS : S = {x, y, z, w}) {K : Set (DualCubeVertex n)}
    (hK_conn : (clusterBlock n K).Connected) (H : Fin (n - 2) → (dualCubeGraph n).Subgraph)
    (hH_conn : ∀ i, (H i).Connected) (hH_sub : ∀ i, S ⊆ (H i).verts)
    (hH_inter : Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ S)
    (hH_edge : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    (hH_disjK : ∀ i, Disjoint (H i).verts K)
    (hxK : dualCubeOutside x ∈ K) (hyK : dualCubeOutside y ∈ K)
    (hzK : dualCubeOutside z ∈ K) (hwK : dualCubeOutside w ∈ K) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  let R : (dualCubeGraph n).Subgraph := outEdge w ⊔ clusterBlock n K
  let L : (dualCubeGraph n).Subgraph := starOut3 x y z R
  have hR_verts : R.verts = insert w K := verts_outEdge_sup hwK
  have hL_verts : L.verts = {x, y, z} ∪ insert w K :=
    (starOut3_verts (hR_verts ▸ Or.inr hxK) (hR_verts ▸ Or.inr hyK)
      (hR_verts ▸ Or.inr hzK)).trans (by rw [hR_verts])
  exact exists_steiner_of_split (by omega) H L hH_conn hH_sub hH_inter hH_edge
    (starOut3_connected (connected_outEdge_sup hK_conn hwK) (hR_verts ▸ Or.inr hxK)
      (hR_verts ▸ Or.inr hyK) (hR_verts ▸ Or.inr hzK))
    (by rw [hS, hL_verts]; exact sub4_subset (by simp) (by simp) (by simp) (by simp))
    (fun i v ⟨hvi, hvL⟩ ↦ by
      rw [hL_verts] at hvL; rcases hvL with (rfl | rfl | rfl) | (rfl | hvK)
      exacts [by rw [hS]; simp, by rw [hS]; simp, by rw [hS]; simp, by rw [hS]; simp,
        (Set.disjoint_left.1 (hH_disjK i) hvi hvK).elim])
    (fun i ↦ by
      have hnot (v : DualCubeVertex n) (hvK : v ∈ K) : v ∉ (H i).verts :=
        fun h ↦ Set.disjoint_left.1 (hH_disjK i) h hvK
      refine starOut3_edgeSet_disjoint (hnot _ hxK) (hnot _ hyK) (hnot _ hzK) ?_
      simp only [R, Subgraph.edgeSet_sup, Set.disjoint_union_right]
      exact ⟨disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside w) fun h ↦ hnot _ hwK h.2,
        disjoint_edgeSet_of_disjoint_verts (hH_disjK i)⟩)

private lemma case2_finish_wLast0 {n : ℕ} (hn : 4 ≤ n) {S : Set (DualCubeVertex n)}
    {x y z w wLast : DualCubeVertex n} (hS : S = {x, y, z, w})
    (hwLast_adj : (dualCubeGraph n).Adj w wLast) {K : Set (DualCubeVertex n)}
    (hK_conn : (clusterBlock n K).Connected) (H : Fin (n - 2) → (dualCubeGraph n).Subgraph)
    (hH_conn : ∀ i, (H i).Connected) (hH_sub : ∀ i, S ⊆ (H i).verts)
    (hH_inter : Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ S)
    (hH_edge : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    (hH_disjK : ∀ i, Disjoint (H i).verts K) (hH_not_wLast : ∀ i, wLast ∉ (H i).verts)
    (hxK : dualCubeOutside x ∈ K) (hyK : dualCubeOutside y ∈ K)
    (hzK : dualCubeOutside z ∈ K) (hwLastK : dualCubeOutside wLast ∈ K) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  let R : (dualCubeGraph n).Subgraph :=
    (dualCubeGraph n).subgraphOfAdj hwLast_adj ⊔ (outEdge wLast ⊔ clusterBlock n K)
  let L : (dualCubeGraph n).Subgraph := starOut3 x y z R
  have hR_verts : R.verts = {w, wLast} ∪ K := by
    rw [Subgraph.verts_sup, subgraphOfAdj_verts, verts_outEdge_sup hwLastK]
    ext v; simp [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hR_conn : R.Connected :=
    connected_sup_mem (Subgraph.subgraphOfAdj_connected hwLast_adj)
      (connected_outEdge_sup hK_conn hwLastK) (by rw [subgraphOfAdj_verts]; exact Or.inr rfl)
      (by rw [verts_outEdge_sup hwLastK]; exact Set.mem_insert _ _)
  have hL_verts : L.verts = {x, y, z} ∪ ({w, wLast} ∪ K) :=
    (starOut3_verts (hR_verts ▸ Or.inr hxK) (hR_verts ▸ Or.inr hyK)
      (hR_verts ▸ Or.inr hzK)).trans (by rw [hR_verts])
  exact exists_steiner_of_split (by omega) H L hH_conn hH_sub hH_inter hH_edge
    (starOut3_connected hR_conn (hR_verts ▸ Or.inr hxK) (hR_verts ▸ Or.inr hyK)
      (hR_verts ▸ Or.inr hzK))
    (by rw [hS, hL_verts]; exact sub4_subset (by simp) (by simp) (by simp) (by simp))
    (fun i v ⟨hvi, hvL⟩ ↦ by
      rw [hL_verts] at hvL; rcases hvL with (rfl | rfl | rfl) | (rfl | rfl) | hvK
      exacts [by rw [hS]; simp, by rw [hS]; simp, by rw [hS]; simp, by rw [hS]; simp,
        (hH_not_wLast i hvi).elim, (Set.disjoint_left.1 (hH_disjK i) hvi hvK).elim])
    (fun i ↦ by
      have hnot (v : DualCubeVertex n) (hvK : v ∈ K) : v ∉ (H i).verts :=
        fun h ↦ Set.disjoint_left.1 (hH_disjK i) h hvK
      refine starOut3_edgeSet_disjoint (hnot _ hxK) (hnot _ hyK) (hnot _ hzK) ?_
      simp only [R, Subgraph.edgeSet_sup, Set.disjoint_union_right]
      exact ⟨disjoint_edgeSet_subgraphOfAdj_right hwLast_adj fun h ↦ hH_not_wLast i h.2,
        disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside wLast)
          fun h ↦ hnot _ hwLastK h.2, disjoint_edgeSet_of_disjoint_verts (hH_disjK i)⟩)

private lemma case2_replace_i0 {n : ℕ} {S : Set (DualCubeVertex n)}
    (i₀ : Fin (n - 2)) (br : Fin (n - 2) → (dualCubeGraph n).Subgraph)
    (A₀ : (dualCubeGraph n).Subgraph)
    (hbr_conn : ∀ i, (br i).Connected) (hbr_sub : ∀ i, S ⊆ (br i).verts)
    (hbr_inter : ∀ {i j : Fin (n - 2)}, i ≠ j → i ≠ i₀ → j ≠ i₀ → (br i).verts ∩ (br j).verts ⊆ S)
    (hbr_edge : ∀ {i j : Fin (n - 2)}, i ≠ j → i ≠ i₀ → j ≠ i₀ →
      Disjoint (br i).edgeSet (br j).edgeSet)
    (hA₀_conn : A₀.Connected) (hA₀_sub : S ⊆ A₀.verts)
    (hA₀_inter : ∀ k ≠ i₀, A₀.verts ∩ (br k).verts ⊆ S)
    (hA₀_edge : ∀ k ≠ i₀, Disjoint A₀.edgeSet (br k).edgeSet) :
    let H : Fin (n - 2) → (dualCubeGraph n).Subgraph := fun i ↦ if i = i₀ then A₀ else br i
    (∀ i, (H i).Connected) ∧ (∀ i, S ⊆ (H i).verts) ∧
      (Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ S) ∧
      (Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  intro H; refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i = i₀ <;> simp only [H, hi, ↓reduceIte] <;> [exact hA₀_conn; exact hbr_conn i]
  · by_cases hi : i = i₀ <;> simp only [H, hi, ↓reduceIte] <;> [exact hA₀_sub; exact hbr_sub i]
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact (hij (hi.trans hj.symm)).elim
    · subst hi; simp only [H, hj, ↓reduceIte]; exact hA₀_inter j hj
    · subst hj; simp only [H, hi, ↓reduceIte]; rw [Set.inter_comm]; exact hA₀_inter i hi
    · simp only [H, hi, hj, ↓reduceIte]; exact hbr_inter hij hi hj
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact (hij (hi.trans hj.symm)).elim
    · subst hi; simp only [H, hj, ↓reduceIte]; exact hA₀_edge j hj
    · subst hj; simp only [H, hi, ↓reduceIte]; exact (hA₀_edge i hi).symm
    · simp only [H, hi, hj, ↓reduceIte]; exact hbr_edge hij hi hj

private lemma case2_sub211 {n : ℕ} (hn : 4 ≤ n) {t₁ t₂ : Fin (n - 1) → Bool}
    {S K : Set (DualCubeVertex n)} {x y z a b c w wLast : DualCubeVertex n}
    (hS : S = {x, y, z, w}) (hset : ({a, b, c} : Set (DualCubeVertex n)) = {x, y, z})
    (ha : a ∈ dualCubeCluster n false t₁) (ha1 : dualCubeOutside a ∈ dualCubeCluster n true t₂)
    (hw : w ∈ dualCubeCluster n true t₂) (hwLast_adj : (dualCubeGraph n).Adj w wLast)
    (hK_conn : (clusterBlock n K).Connected) (hbK : dualCubeOutside b ∈ K)
    (hcK : dualCubeOutside c ∈ K) (hwK_of_ne : w ≠ dualCubeOutside a → dualCubeOutside w ∈ K)
    (hwLastK_of_ne : wLast ≠ dualCubeOutside a → dualCubeOutside wLast ∈ K)
    {Wkeep : Finset (DualCubeVertex n)} {wKeep : Fin (n - 2) → DualCubeVertex n}
    (hWkeep_eq : Wkeep = Finset.univ.image wKeep)
    (hWkeep_conn :
      (clusterBlock n (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n)))).Connected)
    (hw_not_W : w ∉ (Wkeep : Set (DualCubeVertex n)))
    (hwKeep_out : ∀ k, dualCubeOutside (wKeep k) ∈ dualCubeCluster n false
      (dualCubeTag (dualCubeOutside (wKeep k))))
    (hwKeep_avoid : ∀ k, dualCubeTag (dualCubeOutside (wKeep k)) ≠ t₁)
    {H₀ : Fin (n - 2) → (dualCubeGraph n).Subgraph} {Y : Fin (n - 2) → DualCubeVertex n}
    (hY_mem : ∀ i, Y i ∈ (H₀ i).verts)
    (br : Fin (n - 2) → (dualCubeGraph n).Subgraph)
    (hbr_conn : ∀ i, (br i).Connected) (hbr_sub : ∀ i, S ⊆ (br i).verts)
    (hbr_inter : Pairwise fun i j ↦ (br i).verts ∩ (br j).verts ⊆ S)
    (hbr_edge : Pairwise fun i j ↦ Disjoint (br i).edgeSet (br j).edgeSet)
    (hbr_disjK : ∀ i, Disjoint (br i).verts K) (hbr_not_wLast : ∀ i, wLast ∉ (br i).verts)
    (hbr_not_edge_a : dualCubeOutside a = w → ∀ i, Disjoint (br i).edgeSet (outEdge a).edgeSet)
    (hbr_in_t2 : ∀ i {v}, v ∈ (br i).verts → v ∈ dualCubeCluster n true t₂ →
      v = wKeep i ∨ v = w) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  have _ := hY_mem
  have hS_abc : S = {a, b, c, w} := by
    rw [hS]; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hv := Set.ext_iff.1 hset v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    constructor
    · rintro (h | h | h | rfl)
      · rcases hv.2 (Or.inl h) with h1 | h2 | h3; exacts [Or.inl h1, Or.inr (Or.inl h2),
          Or.inr (Or.inr (Or.inl h3))]
      · rcases hv.2 (Or.inr (Or.inl h)) with h1 | h2 | h3; exacts [Or.inl h1, Or.inr (Or.inl h2),
          Or.inr (Or.inr (Or.inl h3))]
      · rcases hv.2 (Or.inr (Or.inr h)) with h1 | h2 | h3; exacts [Or.inl h1, Or.inr (Or.inl h2),
          Or.inr (Or.inr (Or.inl h3))]
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (h | h | h | rfl)
      · rcases hv.1 (Or.inl h) with h1 | h2 | h3; exacts [Or.inl h1, Or.inr (Or.inl h2),
          Or.inr (Or.inr (Or.inl h3))]
      · rcases hv.1 (Or.inr (Or.inl h)) with h1 | h2 | h3; exacts [Or.inl h1, Or.inr (Or.inl h2),
          Or.inr (Or.inr (Or.inl h3))]
      · rcases hv.1 (Or.inr (Or.inr h)) with h1 | h2 | h3; exacts [Or.inl h1, Or.inr (Or.inl h2),
          Or.inr (Or.inr (Or.inl h3))]
      · exact Or.inr (Or.inr (Or.inr rfl))
  have ha1_notW : dualCubeOutside a ∉ (Wkeep : Set (DualCubeVertex n)) := fun hm ↦ by
    rw [hWkeep_eq, Finset.mem_coe, Finset.mem_image] at hm; obtain ⟨k, -, hk⟩ := hm
    have h0 : a = dualCubeOutside (wKeep k) := by simpa using (congrArg dualCubeOutside hk).symm
    have hk_out : a ∈ dualCubeCluster n false (dualCubeTag (dualCubeOutside (wKeep k))) := by
      rw [h0]; exact hwKeep_out k
    exact hwKeep_avoid k (eq_of_mem_dualCubeCluster_both ha hk_out).2.symm
  by_cases haw : dualCubeOutside a = w
  · have hwLastK := hwLastK_of_ne (haw ▸ hwLast_adj.ne.symm)
    let R₀ : (dualCubeGraph n).Subgraph := outEdge a ⊔
      ((dualCubeGraph n).subgraphOfAdj hwLast_adj ⊔ (outEdge wLast ⊔ clusterBlock n K))
    let L : (dualCubeGraph n).Subgraph := outEdge b ⊔ (outEdge c ⊔ R₀)
    have hR₀_verts : R₀.verts = {a, w, wLast} ∪ K := by
      rw [Subgraph.verts_sup, Subgraph.verts_sup, subgraphOfAdj_verts,
        subgraphOfAdj_verts, verts_outEdge_sup hwLastK, haw]
      ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | h))
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl rfl)),
          Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl)),
          Or.inl (Or.inr (Or.inr rfl)), Or.inr h]
      · rintro ((rfl | rfl | rfl) | h)
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr (Or.inl (Or.inr rfl)),
          Or.inr (Or.inr (Or.inr h))]
    have hR₀_conn : R₀.Connected := by
      have c2 := connected_sup_mem (Subgraph.subgraphOfAdj_connected hwLast_adj)
        (connected_outEdge_sup hK_conn hwLastK) (by rw [subgraphOfAdj_verts]; exact Or.inr rfl)
        (by rw [verts_outEdge_sup hwLastK]; exact Set.mem_insert _ _)
      exact connected_sup_mem (Subgraph.subgraphOfAdj_connected (adj_dualCubeOutside a)) c2
        (by rw [subgraphOfAdj_verts, haw]; exact Or.inr rfl) (Or.inl (by simp))
    have hc_mem : dualCubeOutside c ∈ R₀.verts := by rw [hR₀_verts]; exact Or.inr hcK
    have hb_mem : dualCubeOutside b ∈ (outEdge c ⊔ R₀).verts := by
      rw [verts_outEdge_sup hc_mem, hR₀_verts]; exact Or.inr (Or.inr hbK)
    have hL_verts : L.verts = insert wLast (S ∪ K) := by
      rw [verts_outEdge_sup hb_mem, verts_outEdge_sup hc_mem, hR₀_verts, hS_abc]
      ext v; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl | (rfl | rfl | rfl) | h)
        exacts [Or.inr (Or.inl (Or.inr (Or.inl rfl))),
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
          Or.inr (Or.inl (Or.inl rfl)),
          Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))),
          Or.inl rfl, Or.inr (Or.inr h)]
      · rintro (rfl | (rfl | rfl | rfl | rfl) | h)
        exacts [Or.inr (Or.inr (Or.inl (Or.inr (Or.inr rfl)))),
          Or.inr (Or.inr (Or.inl (Or.inl rfl))), Or.inl rfl,
          Or.inr (Or.inl rfl),
          Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))), Or.inr (Or.inr (Or.inr h))]
    have hL_conn : L.Connected :=
      connected_outEdge_sup (connected_outEdge_sup hR₀_conn hc_mem) hb_mem
    exact exists_steiner_of_split (by omega) br L hbr_conn hbr_sub hbr_inter hbr_edge
      hL_conn (fun v hv ↦ by rw [hL_verts]; exact Or.inr (Or.inl hv))
      (fun i v ⟨hvi, hvL⟩ ↦ by
        rw [hL_verts] at hvL; rcases hvL with rfl | hvS | hvK
        exacts [(hbr_not_wLast i hvi).elim, hvS,
          (Set.disjoint_left.1 (hbr_disjK i) hvi hvK).elim])
      (fun i ↦ by
        have hnot (v : DualCubeVertex n) (hvK : v ∈ K) : v ∉ (br i).verts :=
          fun h ↦ Set.disjoint_left.1 (hbr_disjK i) h hvK
        simp only [L, R₀, Subgraph.edgeSet_sup, Set.disjoint_union_right]
        exact ⟨disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside b) fun h ↦ hnot _ hbK h.2,
          disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside c) fun h ↦ hnot _ hcK h.2,
          hbr_not_edge_a haw i,
          disjoint_edgeSet_subgraphOfAdj_right hwLast_adj fun h ↦ hbr_not_wLast i h.2,
          disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside wLast)
            fun h ↦ hnot _ hwLastK h.2,
          disjoint_edgeSet_of_disjoint_verts (hbr_disjK i)⟩)
  · have hwK := hwK_of_ne (Ne.symm haw)
    let R₀ : (dualCubeGraph n).Subgraph := (outEdge w ⊔ clusterBlock n K) ⊔ (outEdge a ⊔
      clusterBlock n (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n))))
    let L : (dualCubeGraph n).Subgraph := starOut3 b c w R₀
    have ha1_cb : dualCubeOutside a ∈
        (clusterBlock n (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n)))).verts := by
      rw [clusterBlock_verts]; exact ⟨ha1, ha1_notW⟩
    have hw_cb : w ∈
        (clusterBlock n (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n)))).verts := by
      rw [clusterBlock_verts]; exact ⟨hw, hw_not_W⟩
    have hR₀_verts : R₀.verts =
        K ∪ insert a (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n))) := by
      rw [Subgraph.verts_sup, verts_outEdge_sup hwK, clusterBlock_verts,
        verts_outEdge_sup ha1_cb, clusterBlock_verts]
      ext v; simp only [Set.mem_union, Set.mem_insert_iff]
      constructor
      · rintro ((rfl | hK) | (rfl | hsd))
        exacts [Or.inr (Or.inr ⟨hw, hw_not_W⟩), Or.inl hK, Or.inr (Or.inl rfl), Or.inr (Or.inr hsd)]
      · rintro (hK | (rfl | hsd))
        exacts [Or.inl (Or.inr hK), Or.inr (Or.inl rfl), Or.inr (Or.inr hsd)]
    have hL_verts : L.verts =
        S ∪ K ∪ (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n))) := by
      rw [starOut3_verts (hR₀_verts ▸ Or.inl hbK) (hR₀_verts ▸ Or.inl hcK)
        (hR₀_verts ▸ Or.inl hwK), hR₀_verts, hS_abc]
      ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ((rfl | rfl | rfl) | hK | rfl | hsd)
        exacts [Or.inl (Or.inl (Or.inr (Or.inl rfl))),
          Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))),
          Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))),
          Or.inl (Or.inr hK), Or.inl (Or.inl (Or.inl rfl)), Or.inr hsd]
      · rintro (((rfl | rfl | rfl | rfl) | hK) | hsd)
        exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inl (Or.inl rfl),
          Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl)),
          Or.inr (Or.inl hK), Or.inr (Or.inr (Or.inr hsd))]
    have hsdiff_inter (i : Fin (n - 2)) :
        (br i).verts ∩ (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n))) ⊆
          {w} := fun v ⟨hvi, hv2⟩ ↦ by
      rcases hbr_in_t2 i hvi hv2.1 with rfl | rfl
      · exact (hv2.2 (hWkeep_eq ▸ Finset.mem_coe.2
          (Finset.mem_image_of_mem wKeep (Finset.mem_univ i)))).elim
      · rfl
    exact exists_steiner_of_split (by omega) br L hbr_conn hbr_sub hbr_inter hbr_edge
      (starOut3_connected (connected_sup_mem (connected_outEdge_sup hK_conn hwK)
        (connected_outEdge_sup hWkeep_conn ha1_cb)
        (by rw [verts_outEdge_sup hwK]; exact Set.mem_insert _ _) (Or.inr hw_cb))
        (hR₀_verts ▸ Or.inl hbK) (hR₀_verts ▸ Or.inl hcK) (hR₀_verts ▸ Or.inl hwK))
      (fun v hv ↦ by rw [hL_verts]; exact Or.inl (Or.inl hv))
      (fun i v ⟨hvi, hvL⟩ ↦ by
        rw [hL_verts] at hvL; rcases hvL with (hvS | hvK) | hvsd
        exacts [hvS, (Set.disjoint_left.1 (hbr_disjK i) hvi hvK).elim,
          by rw [show v = w from hsdiff_inter i ⟨hvi, hvsd⟩]; simp [hS]])
      (fun i ↦ by
        have hnot (v : DualCubeVertex n) (hvK : v ∈ K) : v ∉ (br i).verts :=
          fun h ↦ Set.disjoint_left.1 (hbr_disjK i) h hvK
        have ha1_not : dualCubeOutside a ∉ (br i).verts := fun h ↦ by
          rcases hbr_in_t2 i h ha1 with h1 | h2
          · exact ha1_notW (hWkeep_eq ▸ h1 ▸ Finset.mem_coe.2
              (Finset.mem_image_of_mem wKeep (Finset.mem_univ i)))
          · exact haw h2
        refine starOut3_edgeSet_disjoint (hnot _ hbK) (hnot _ hcK) (hnot _ hwK) ?_
        simp only [R₀, Subgraph.edgeSet_sup, Set.disjoint_union_right]
        exact ⟨⟨disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside w)
            fun h ↦ hnot _ hwK h.2, disjoint_edgeSet_of_disjoint_verts (hbr_disjK i)⟩,
          disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside a) fun h ↦ ha1_not h.2,
          disjoint_edgeSet_of_inter_verts_subsingleton
            (Set.subsingleton_singleton.anti (hsdiff_inter i))⟩)

private lemma two_clusters_case2 {n : ℕ} (hn : 4 ≤ n) (t₁ t₂ : Fin (n - 1) → Bool)
    {x y z w : DualCubeVertex n}
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n false t₁) (hw : w ∈ dualCubeCluster n true t₂)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  classical
  let S : Set (DualCubeVertex n) := {x, y, z, w}
  obtain ⟨H₀, Y, hH₀_conn, hH₀_sub, hH₀_clust, hY_inj, hY_mem, hY_not, hH₀_inter, hH₀_edge⟩ :=
    exists_subcluster_trees_three hn t₁ hx hy hz hxy hxz hyz
  let r : Fin (n - 2) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (Y i))
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    exact (lem1_outside_ne (hH₀_clust i (hY_mem i)) (hH₀_clust j (hY_mem j))
      (hY_inj.ne hne)).2 hij
  obtain ⟨wKeep, wLast, hwKeep_inj, hwKeep_mem, hwKeep_adj, hwKeep_avoid, hs_inj,
      hwLast_mem, hwLast_adj, hwLast_ne⟩ :=
    exists_cluster_neighbors_avoiding_one_tag (by omega : 2 ≤ n) true t₂ t₁ hw
  let s : Fin (n - 2) → (Fin (n - 1) → Bool) :=
    fun i ↦ dualCubeTag (dualCubeOutside (wKeep i))
  let Wkeep : Finset (DualCubeVertex n) := Finset.univ.image wKeep
  have hWkeep_card : Wkeep.card < n - 1 := by
    have hc : Wkeep.card ≤ n - 2 := Finset.card_image_le.trans_eq (Finset.card_fin _); omega
  have hWkeep_conn :
      (clusterBlock n (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n)))).Connected :=
    clusterBlock_dualCubeCluster_sdiff_connected true t₂ Wkeep hWkeep_card
  have hw_not_W : w ∉ (Wkeep : Set (DualCubeVertex n)) := fun hm ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hm
    obtain ⟨k, -, hk⟩ := hm; exact (hwKeep_adj k).ne hk.symm
  let F₀ : Finset (Fin (n - 1) → Bool) := insert t₁ (Finset.univ.image s)
  let F₁ : Finset (Fin (n - 1) → Bool) := insert t₂ (Finset.univ.image r)
  have hpow := add_two_le_two_pow_sub_one hn
  have hF₀ : F₀.card < 2 ^ (n - 1) := by
    have hc : F₀.card ≤ (n - 2) + 1 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin _)) 1); omega
  have hF₁ : F₁.card < 2 ^ (n - 1) := by
    have hc : F₁.card ≤ (n - 2) + 1 := (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin _)) 1); omega
  let K : Set (DualCubeVertex n) := complClusterSet n F₀ F₁
  have hK_conn : (clusterBlock n K).Connected :=
    clusterBlock_compl_biUnion_dualCubeCluster_connected F₀ F₁ hF₀ hF₁
  have hY1 (i : Fin (n - 2)) : dualCubeOutside (Y i) ∈ dualCubeCluster n true (r i) :=
    dualCubeOutside_mem_true (hH₀_clust i (hY_mem i))
  have hwK0 (i : Fin (n - 2)) : dualCubeOutside (wKeep i) ∈ dualCubeCluster n false (s i) :=
    dualCubeOutside_mem_false (hwKeep_mem i)
  let M (i : Fin (n - 2)) : Set (DualCubeVertex n) :=
    dualCubeCluster n false (s i) ∪ dualCubeCluster n true (r i)
  let br (i : Fin (n - 2)) : (dualCubeGraph n).Subgraph :=
    bridgeSubgraph (H₀ i) (Y i) (M i) (wKeep i) ((dualCubeGraph n).subgraphOfAdj (hwKeep_adj i))
  have hbr_verts (i : Fin (n - 2)) : (br i).verts = (H₀ i).verts ∪ M i ∪ {wKeep i, w} := by
    dsimp only [br]
    rw [bridgeSubgraph_verts (M := M i) (hY_mem i) (Or.inr (hY1 i)) (Or.inl (hwK0 i))
      (by rw [subgraphOfAdj_verts]; exact Or.inr rfl), subgraphOfAdj_verts]
    ext v; simp [Set.mem_union, Set.mem_insert_iff]; tauto
  have hbr_conn (i : Fin (n - 2)) : (br i).Connected :=
    bridgeSubgraph_connected (hH₀_conn i) (clusterBlock_twoCluster_connected n (s i) (r i))
      (Subgraph.subgraphOfAdj_connected _) (hY_mem i) (Or.inr (hY1 i)) (Or.inl (hwK0 i)) (by simp)
  have hbr_sub (i : Fin (n - 2)) : S ⊆ (br i).verts := by
    rw [hbr_verts i]
    exact sub4_subset (Or.inl (Or.inl (hH₀_sub i (by simp))))
      (Or.inl (Or.inl (hH₀_sub i (by simp)))) (Or.inl (Or.inl (hH₀_sub i (by simp))))
      (Or.inr (by simp))
  have hbr_in_t1 (i : Fin (n - 2)) {v : DualCubeVertex n} (hv : v ∈ (br i).verts)
      (h1 : v ∈ dualCubeCluster n false t₁) : v ∈ (H₀ i).verts := by
    rw [hbr_verts i] at hv; rcases hv with (hv | hv | hv) | (rfl | rfl)
    exacts [hv, absurd (eq_of_mem_dualCubeCluster_both hv h1).2 (hwKeep_avoid i),
      absurd (eq_of_mem_dualCubeCluster_both hv h1).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both (hwKeep_mem i) h1).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both hw h1).1 (by decide)]
  have hbr_in_t2 (i : Fin (n - 2)) (hri : r i ≠ t₂) {v : DualCubeVertex n}
      (hv : v ∈ (br i).verts) (h2 : v ∈ dualCubeCluster n true t₂) : v = wKeep i ∨ v = w := by
    rw [hbr_verts i] at hv; rcases hv with (hv | hv | hv) | (rfl | rfl)
    exacts [absurd (eq_of_mem_dualCubeCluster_both (hH₀_clust i hv) h2).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both hv h2).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both hv h2).2 hri, Or.inl rfl, Or.inr rfl]
  have hbr_disjK (i : Fin (n - 2)) : Disjoint (br i).verts K := by
    rw [hbr_verts i, Set.disjoint_left]; rintro v ((hv | hv | hv) | (rfl | rfl)) hvK
    · exact Set.disjoint_left.1 (disjoint_compl_false (Finset.mem_insert_self _ _))
        (hH₀_clust i hv) hvK
    · exact Set.disjoint_left.1 (disjoint_compl_false (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem s (Finset.mem_univ i)))) hv hvK
    · exact Set.disjoint_left.1 (disjoint_compl_true (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem r (Finset.mem_univ i)))) hv hvK
    · exact Set.disjoint_left.1 (disjoint_compl_true (Finset.mem_insert_self _ _))
        (hwKeep_mem i) hvK
    · exact Set.disjoint_left.1 (disjoint_compl_true (Finset.mem_insert_self _ _)) hw hvK
  have hbr_not_wLast (i : Fin (n - 2)) (hri : r i ≠ t₂) : wLast ∉ (br i).verts := fun hv ↦ by
    rcases hbr_in_t2 i hri hv hwLast_mem with h1 | h2
    exacts [hwLast_ne i h1, hwLast_adj.ne h2.symm]
  have hC12 : Disjoint (dualCubeCluster n false t₁) (dualCubeCluster n true t₂) :=
    dualCubeCluster_disjoint (Or.inl (by decide))
  have hCM1 (k : Fin (n - 2)) : Disjoint (dualCubeCluster n false t₁) (M k) := by
    rw [Set.disjoint_left]; rintro v hv (h1 | h2)
    exacts [hwKeep_avoid k (eq_of_mem_dualCubeCluster_both hv h1).2.symm,
      absurd (eq_of_mem_dualCubeCluster_both hv h2).1 (by decide)]
  have hCM2 {k : Fin (n - 2)} (hrk : r k ≠ t₂) : Disjoint (dualCubeCluster n true t₂) (M k) := by
    rw [Set.disjoint_left]; rintro v hv (h1 | h2)
    exacts [absurd (eq_of_mem_dualCubeCluster_both hv h1).1 (by decide),
      hrk (eq_of_mem_dualCubeCluster_both hv h2).2.symm]
  have hMM {i j : Fin (n - 2)} (hij : i ≠ j) : Disjoint (M i) (M j) := by
    rw [Set.disjoint_left]; rintro v (h1 | h1) (h2 | h2)
    exacts [hs_inj.ne hij (eq_of_mem_dualCubeCluster_both h1 h2).2,
      absurd (eq_of_mem_dualCubeCluster_both h1 h2).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both h1 h2).1 (by decide),
      hr_inj.ne hij (eq_of_mem_dualCubeCluster_both h1 h2).2]
  have hB_sub (k : Fin (n - 2)) :
      ((dualCubeGraph n).subgraphOfAdj (hwKeep_adj k)).verts ⊆ dualCubeCluster n true t₂ := by
    rintro v (rfl | rfl)
    · exact hw
    · exact hwKeep_mem k
  have hbr_inter {i j : Fin (n - 2)} (hij : i ≠ j) (hri : r i ≠ t₂) (hrj : r j ≠ t₂) :
      (br i).verts ∩ (br j).verts ⊆ S := by
    have hB_int : ((dualCubeGraph n).subgraphOfAdj (hwKeep_adj i)).verts ∩
        ((dualCubeGraph n).subgraphOfAdj (hwKeep_adj j)).verts ⊆ {w} := by
      rintro v ⟨h1, h2⟩; rcases h1 with rfl | rfl
      · rfl
      · rcases h2 with rfl | h
        · rfl
        · exact (hij (hwKeep_inj h)).elim
    exact (bridgeSubgraph_pair_inter (hY_mem i) (Or.inr (hY1 i)) (Or.inl (hwK0 i))
      (by simp) (hY_mem j) (Or.inr (hY1 j)) (Or.inl (hwK0 j)) (by simp)
      (hH₀_clust i) (hH₀_clust j) (hB_sub i) (hB_sub j) hC12 (hCM1 i) (hCM1 j)
      (hCM2 hri) (hCM2 hrj) (hMM hij) (by rw [hH₀_inter hij]) hB_int).trans
      (by rintro v ((rfl | rfl | rfl) | rfl) <;> simp [S])
  have hbr_edge {i j : Fin (n - 2)} (hij : i ≠ j) (hri : r i ≠ t₂) (hrj : r j ≠ t₂) :
      Disjoint (br i).edgeSet (br j).edgeSet := by
    have hBB : Disjoint ((dualCubeGraph n).subgraphOfAdj (hwKeep_adj i)).edgeSet
        ((dualCubeGraph n).subgraphOfAdj (hwKeep_adj j)).edgeSet :=
      disjoint_edgeSet_subgraphOfAdj_left (hwKeep_adj i) fun ⟨_, h⟩ ↦ by
        rcases h with h1 | h2
        · exact (hwKeep_adj i).ne h1.symm
        · exact hij (hwKeep_inj h2)
    exact bridgeSubgraph_edgeSet_disjoint (Or.inr (hY1 i)) (Or.inl (hwK0 i)) (hY_mem j)
      (Or.inr (hY1 j)) (Or.inl (hwK0 j)) (by simp) (hH₀_edge hij) hBB
      ((hCM1 j).mono_left (hH₀_clust i)) ((hCM1 i).symm.mono_right (hH₀_clust j))
      (hC12.mono (hH₀_clust i) (hB_sub j)) (hC12.symm.mono (hB_sub i) (hH₀_clust j))
      ((hCM2 hrj).mono_left (hB_sub i)) ((hCM2 hri).symm.mono_right (hB_sub j)) (hMM hij)
  have hH₀_br_edge (i k : Fin (n - 2)) (hik : i ≠ k) : Disjoint (H₀ i).edgeSet (br k).edgeSet := by
    simp only [br, bridgeSubgraph, Subgraph.edgeSet_sup, Set.disjoint_union_right]
    exact ⟨hH₀_edge hik,
      disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside (Y k)) fun h ↦
        absurd (eq_of_mem_dualCubeCluster_both (hH₀_clust i h.2) (hY1 k)).1 (by decide),
      disjoint_edgeSet_of_disjoint_verts ((hCM1 k).mono_left (hH₀_clust i)),
      disjoint_edgeSet_subgraphOfAdj_right (adj_dualCubeOutside (wKeep k)) fun h ↦
        hwKeep_avoid k (eq_of_mem_dualCubeCluster_both (hH₀_clust i h.2) (hwK0 k)).2.symm,
      disjoint_edgeSet_subgraphOfAdj_right (hwKeep_adj k) fun h ↦
        absurd (eq_of_mem_dualCubeCluster_both (hH₀_clust i h.1) hw).1 (by decide)⟩
  have hout_K_of_not (v : DualCubeVertex n) (hv : v ∈ dualCubeCluster n false t₁)
      (hvt : dualCubeTag (dualCubeOutside v) ≠ t₂) (hvY : ∀ i, v ≠ Y i) :
      dualCubeOutside v ∈ K := by
    rw [mem_complClusterSet_true (by simp [(mem_dualCubeCluster.1 hv).1])]
    intro hm; rw [Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with h1 | ⟨i, -, hi⟩
    · exact hvt h1
    · exact hvY i (by
        by_contra hne; exact (lem1_outside_ne hv (hH₀_clust i (hY_mem i)) hne).2 hi.symm)
  have hwLastK_of_ne {u : DualCubeVertex n} (hu : u ∈ dualCubeCluster n true t₂) (hne : wLast ≠ u)
      (hu0 : dualCubeTag (dualCubeOutside u) = t₁) : dualCubeOutside wLast ∈ K := by
    rw [mem_complClusterSet_false (by simp [(mem_dualCubeCluster.1 hwLast_mem).1])]
    rw [Finset.mem_insert, Finset.mem_image]; rintro (h1 | ⟨k, -, hk⟩)
    · exact (lem1_outside_ne hwLast_mem hu hne).2 (h1.trans hu0.symm)
    · exact hwLast_ne k (by
        by_contra h; exact (lem1_outside_ne hwLast_mem (hwKeep_mem k) h).2 hk.symm)
  have hwK_of_ne {u : DualCubeVertex n} (hu : u ∈ dualCubeCluster n true t₂) (hne : w ≠ u)
      (hu0 : dualCubeTag (dualCubeOutside u) = t₁) : dualCubeOutside w ∈ K := by
    rw [mem_complClusterSet_false (by simp [(mem_dualCubeCluster.1 hw).1])]
    rw [Finset.mem_insert, Finset.mem_image]; rintro (h1 | ⟨k, -, hk⟩)
    · exact (lem1_outside_ne hw hu hne).2 (h1.trans hu0.symm)
    · exact (hwKeep_adj k).ne (by
        by_contra h; exact (lem1_outside_ne hw (hwKeep_mem k) h).2 hk.symm)
  by_cases hhit : ∃ i₀ : Fin (n - 2), r i₀ = t₂
  · -- Subcase 2.2
    obtain ⟨i₀, hi₀⟩ := hhit
    have hr_ne (i : Fin (n - 2)) (hi : i ≠ i₀) : r i ≠ t₂ :=
      fun heq ↦ hi (hr_inj (heq.trans hi₀.symm))
    have hxyz_not (v : DualCubeVertex n) (hv : v ∈ dualCubeCluster n false t₁)
        (hvY : ∀ i, v ≠ Y i) : dualCubeOutside v ∈ K :=
      hout_K_of_not v hv (fun heq ↦ hvY i₀ (by
        by_contra hne
        exact (lem1_outside_ne hv (hH₀_clust i₀ (hY_mem i₀)) hne).2 (heq.trans hi₀.symm))) hvY
    have hxK := hxyz_not x hx fun i h ↦ hY_not i (by simp [h])
    have hyK := hxyz_not y hy fun i h ↦ hY_not i (by simp [h])
    have hzK := hxyz_not z hz fun i h ↦ hY_not i (by simp [h])
    have hYi₀_mem : dualCubeOutside (Y i₀) ∈ dualCubeCluster n true t₂ := by
      have h := hY1 i₀; rwa [hi₀] at h
    have hYi₀_tag : dualCubeTag (dualCubeOutside (dualCubeOutside (Y i₀))) = t₁ := by
      simpa using (mem_dualCubeCluster.1 (hH₀_clust i₀ (hY_mem i₀))).2
    have hYi₀_notW : dualCubeOutside (Y i₀) ∉ (Wkeep : Set (DualCubeVertex n)) := fun hm ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hm; obtain ⟨k, -, hk⟩ := hm
      have h0 : Y i₀ = dualCubeOutside (wKeep k) := by
        simpa using (congrArg dualCubeOutside hk).symm
      exact hwKeep_avoid k (eq_of_mem_dualCubeCluster_both (hH₀_clust i₀ (hY_mem i₀))
        (h0 ▸ hwK0 k)).2.symm
    by_cases hw_eq : dualCubeOutside (Y i₀) = w
    · -- Subcase 2.2.2
      have hadj_Yw : (dualCubeGraph n).Adj (Y i₀) w := hw_eq ▸ adj_dualCubeOutside (Y i₀)
      let A₀ : (dualCubeGraph n).Subgraph := H₀ i₀ ⊔ (dualCubeGraph n).subgraphOfAdj hadj_Yw
      have hA₀_verts : A₀.verts = insert w (H₀ i₀).verts := by
        ext v; simp only [A₀, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by rintro (hv | rfl | rfl); exacts [Or.inr hv, Or.inr (hY_mem i₀), Or.inl rfl],
          by rintro (rfl | hv); exacts [Or.inr (Or.inr rfl), Or.inl hv]⟩
      obtain ⟨hHc, hHs, hHi, hHe⟩ := case2_replace_i0 i₀ br A₀ hbr_conn hbr_sub
        (fun hij hi hj ↦ hbr_inter hij (hr_ne _ hi) (hr_ne _ hj))
        (fun hij hi hj ↦ hbr_edge hij (hr_ne _ hi) (hr_ne _ hj))
        (connected_sup_mem (hH₀_conn i₀) (Subgraph.subgraphOfAdj_connected hadj_Yw)
          (hY_mem i₀) (by rw [subgraphOfAdj_verts]; exact Or.inl rfl))
        (by
          dsimp only [S]; rw [hA₀_verts]
          exact sub4_subset (Or.inr (hH₀_sub _ (by simp))) (Or.inr (hH₀_sub _ (by simp)))
            (Or.inr (hH₀_sub _ (by simp))) (Or.inl rfl))
        (fun k hk v ⟨h1, h2⟩ ↦ by
          rw [hA₀_verts] at h1; rcases h1 with rfl | h1
          · simp [S]
          · have hm : v ∈ (H₀ i₀).verts ∩ (H₀ k).verts :=
              ⟨h1, hbr_in_t1 k h2 (hH₀_clust i₀ h1)⟩
            rw [hH₀_inter hk.symm] at hm; rcases hm with rfl | rfl | rfl <;> simp [S])
        (fun k hk ↦ by
          have hYi₀_not : Y i₀ ∉ (br k).verts := fun h ↦ hY_not i₀ (by
            have hm : Y i₀ ∈ (H₀ i₀).verts ∩ (H₀ k).verts :=
              ⟨hY_mem i₀, hbr_in_t1 k h (hH₀_clust i₀ (hY_mem i₀))⟩
            rw [hH₀_inter hk.symm] at hm; exact hm)
          simp only [A₀, Subgraph.edgeSet_sup, Set.disjoint_union_left]
          exact ⟨hH₀_br_edge i₀ k hk.symm,
            disjoint_edgeSet_subgraphOfAdj_left hadj_Yw fun h ↦ hYi₀_not h.1⟩)
      let H := fun i ↦ if i = i₀ then A₀ else br i
      exact case2_finish_wLast0 hn rfl hwLast_adj hK_conn H hHc hHs hHi hHe
        (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [H, ↓reduceIte, hA₀_verts, Set.disjoint_left]
            rintro v (rfl | hv) hvK
            · exact Set.disjoint_left.1 (disjoint_compl_true (Finset.mem_insert_self _ _)) hw hvK
            · exact Set.disjoint_left.1 (disjoint_compl_false (Finset.mem_insert_self _ _))
                (hH₀_clust i hv) hvK
          · simp only [H, hi, ↓reduceIte]; exact hbr_disjK i)
        (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [H, ↓reduceIte, hA₀_verts]; rintro (h1 | h2)
            · exact hwLast_adj.ne h1.symm
            · exact absurd (eq_of_mem_dualCubeCluster_both (hH₀_clust i h2) hwLast_mem).1
                (by decide)
          · simp only [H, hi, ↓reduceIte]; exact hbr_not_wLast i (hr_ne i hi))
        hxK hyK hzK (hwLastK_of_ne hYi₀_mem (hw_eq ▸ hwLast_adj.ne.symm) hYi₀_tag)
    · -- Subcase 2.2.1
      let A₀ : (dualCubeGraph n).Subgraph := H₀ i₀ ⊔ outEdge (Y i₀) ⊔
        clusterBlock n (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n)))
      have hA₀_verts : A₀.verts = (H₀ i₀).verts ∪
          (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n))) := by
        ext v; simp only [A₀, Subgraph.verts_sup, subgraphOfAdj_verts, clusterBlock_verts,
          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((h1 | rfl | rfl) | h2)
          · exact Or.inl h1
          · exact Or.inl (hY_mem i₀)
          · exact Or.inr ⟨hYi₀_mem, hYi₀_notW⟩
          · exact Or.inr h2
        · rintro (h1 | h2)
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h2
      obtain ⟨hHc, hHs, hHi, hHe⟩ := case2_replace_i0 i₀ br A₀ hbr_conn hbr_sub
        (fun hij hi hj ↦ hbr_inter hij (hr_ne _ hi) (hr_ne _ hj))
        (fun hij hi hj ↦ hbr_edge hij (hr_ne _ hi) (hr_ne _ hj))
        (connected_sup_mem (connected_sup_mem (hH₀_conn i₀)
          (Subgraph.subgraphOfAdj_connected (adj_dualCubeOutside (Y i₀))) (hY_mem i₀)
          (by rw [subgraphOfAdj_verts]; exact Or.inl rfl))
          hWkeep_conn (Or.inr (by simp)) ⟨hYi₀_mem, hYi₀_notW⟩)
        (by
          dsimp only [S]; rw [hA₀_verts]
          exact sub4_subset (Or.inl (hH₀_sub _ (by simp))) (Or.inl (hH₀_sub _ (by simp)))
            (Or.inl (hH₀_sub _ (by simp))) (Or.inr ⟨hw, hw_not_W⟩))
        (fun k hk v ⟨h1, h2⟩ ↦ by
          rw [hA₀_verts] at h1; rcases h1 with h1 | h1
          · have hm : v ∈ (H₀ i₀).verts ∩ (H₀ k).verts :=
              ⟨h1, hbr_in_t1 k h2 (hH₀_clust i₀ h1)⟩
            rw [hH₀_inter hk.symm] at hm; rcases hm with rfl | rfl | rfl <;> simp [S]
          · rcases hbr_in_t2 k (hr_ne k hk) h2 h1.1 with rfl | rfl
            · exact (h1.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem wKeep
                (Finset.mem_univ k)))).elim
            · simp [S])
        (fun k hk ↦ by
          have hY1_not : dualCubeOutside (Y i₀) ∉ (br k).verts := fun h ↦ by
            rcases hbr_in_t2 k (hr_ne k hk) h hYi₀_mem with h1 | h2
            · exact hYi₀_notW (h1 ▸ Finset.mem_coe.2 (Finset.mem_image_of_mem wKeep
                (Finset.mem_univ k)))
            · exact hw_eq h2
          have hsdiff_sub : (dualCubeCluster n true t₂ \ (Wkeep : Set (DualCubeVertex n))) ∩
              (br k).verts ⊆ {w} := fun v ⟨hv1, hv2⟩ ↦ by
            rcases hbr_in_t2 k (hr_ne k hk) hv2 hv1.1 with rfl | rfl
            · exact (hv1.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem wKeep
                (Finset.mem_univ k)))).elim
            · rfl
          simp only [A₀, Subgraph.edgeSet_sup, Set.disjoint_union_left]
          exact ⟨⟨hH₀_br_edge i₀ k hk.symm, disjoint_edgeSet_subgraphOfAdj_left
              (adj_dualCubeOutside (Y i₀)) fun h ↦ hY1_not h.2⟩,
            disjoint_edgeSet_of_inter_verts_subsingleton
              (Set.subsingleton_singleton.anti hsdiff_sub)⟩)
      let H := fun i ↦ if i = i₀ then A₀ else br i
      exact case2_finish_w0 hn rfl hK_conn H hHc hHs hHi hHe
        (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [H, ↓reduceIte, hA₀_verts, Set.disjoint_left]
            rintro v (hv | hv) hvK
            · exact Set.disjoint_left.1 (disjoint_compl_false (Finset.mem_insert_self _ _))
                (hH₀_clust i hv) hvK
            · exact Set.disjoint_left.1 (disjoint_compl_true (Finset.mem_insert_self _ _)) hv.1 hvK
          · simp only [H, hi, ↓reduceIte]; exact hbr_disjK i)
        hxK hyK hzK (hwK_of_ne hYi₀_mem (Ne.symm hw_eq) hYi₀_tag)
  · -- Subcase 2.1
    push Not at hhit
    have hbr_inter' : Pairwise fun i j ↦ (br i).verts ∩ (br j).verts ⊆ S :=
      fun _ _ hij ↦ hbr_inter hij (hhit _) (hhit _)
    have hbr_edge' : Pairwise fun i j ↦ Disjoint (br i).edgeSet (br j).edgeSet :=
      fun _ _ hij ↦ hbr_edge hij (hhit _) (hhit _)
    by_cases hhit_xyz : ∃ v ∈ ({x, y, z} : Set (DualCubeVertex n)),
        dualCubeOutside v ∈ dualCubeCluster n true t₂
    · -- Subcase 2.1.1
      have run211 {a b c : DualCubeVertex n}
          (hset : ({a, b, c} : Set (DualCubeVertex n)) = {x, y, z})
          (ha : a ∈ dualCubeCluster n false t₁) (hb : b ∈ dualCubeCluster n false t₁)
          (hc : c ∈ dualCubeCluster n false t₁) (hab : a ≠ b) (hac : a ≠ c)
          (ha1 : dualCubeOutside a ∈ dualCubeCluster n true t₂) :
          ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
            (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T :=
        case2_sub211 hn rfl hset ha ha1 hw hwLast_adj hK_conn
          (hout_K_of_not b hb (fun heq ↦ (lem1_outside_ne ha hb hab).2
            ((mem_dualCubeCluster.1 ha1).2.trans heq.symm))
            (fun i heq ↦ hY_not i (by rw [← hset]; simp [heq])))
          (hout_K_of_not c hc (fun heq ↦ (lem1_outside_ne ha hc hac).2
            ((mem_dualCubeCluster.1 ha1).2.trans heq.symm))
            (fun i heq ↦ hY_not i (by rw [← hset]; simp [heq])))
          (fun hne ↦ hwK_of_ne ha1 hne (by simpa using (mem_dualCubeCluster.1 ha).2))
          (fun hne ↦ hwLastK_of_ne ha1 hne (by simpa using (mem_dualCubeCluster.1 ha).2))
          rfl hWkeep_conn hw_not_W hwK0 hwKeep_avoid hY_mem
          br hbr_conn hbr_sub hbr_inter' hbr_edge' hbr_disjK
          (fun i ↦ hbr_not_wLast i (hhit i))
          (fun _ i ↦ by
            rw [Set.disjoint_left]; intro e he1 he2
            rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he2; subst he2
            simp only [br, bridgeSubgraph, Subgraph.edgeSet_sup, Set.mem_union,
              edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he1
            rcases he1 with (he | he | he | he | he)
            · exact absurd (eq_of_mem_dualCubeCluster_both ha1
                (hH₀_clust i ((H₀ i).mem_verts_of_mem_edge he (Sym2.mem_mk_right _ _)))).1
                (by decide)
            · rw [Sym2.eq_iff] at he; rcases he with ⟨haY, _⟩ | ⟨rfl, _⟩
              · exact hY_not i (by rw [← hset, ← haY]; simp)
              · exact absurd (eq_of_mem_dualCubeCluster_both ha (hY1 i)).1 (by decide)
            · rcases mem_verts_of_mem_edgeSet_clusterBlock he (Sym2.mem_mk_left _ _) with h0 | h1
              · exact hwKeep_avoid i (eq_of_mem_dualCubeCluster_both ha h0).2.symm
              · exact absurd (eq_of_mem_dualCubeCluster_both ha h1).1 (by decide)
            · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, _⟩ | ⟨h1, _⟩
              · exact absurd (eq_of_mem_dualCubeCluster_both ha (hwKeep_mem i)).1 (by decide)
              · have hk0 : a ∈ dualCubeCluster n false (s i) := h1 ▸ hwK0 i
                exact hwKeep_avoid i (eq_of_mem_dualCubeCluster_both ha hk0).2.symm
            · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, _⟩ | ⟨h2, _⟩
              · exact absurd (eq_of_mem_dualCubeCluster_both ha hw).1 (by decide)
              · exact absurd (eq_of_mem_dualCubeCluster_both ha (h2 ▸ hwKeep_mem i)).1 (by decide))
          (fun i ↦ hbr_in_t2 i (hhit i))
      obtain ⟨v, hv_mem, hv1⟩ := hhit_xyz
      rcases hv_mem with rfl | rfl | rfl
      · exact run211 rfl hx hy hz hxy hxz hv1
      · exact run211 (by ext u; simp; tauto) hy hx hz hxy.symm hyz hv1
      · exact run211 (by ext u; simp; tauto) hz hx hy hxz.symm hyz.symm hv1
    · -- Subcase 2.1.2
      push Not at hhit_xyz
      have hxyz_K (v : DualCubeVertex n) (hv : v ∈ dualCubeCluster n false t₁)
          (hvS : v ∈ ({x, y, z} : Set (DualCubeVertex n))) : dualCubeOutside v ∈ K :=
        hout_K_of_not v hv (fun heq ↦ hhit_xyz v hvS
          (by have := dualCubeOutside_mem_true hv; simpa [heq] using this))
          (fun i heq ↦ hY_not i (heq ▸ hvS))
      have hxK := hxyz_K x hx (by simp)
      have hyK := hxyz_K y hy (by simp)
      have hzK := hxyz_K z hz (by simp)
      by_cases hw0_t1 : dualCubeOutside w ∈ dualCubeCluster n false t₁
      · exact case2_finish_wLast0 hn rfl hwLast_adj hK_conn br hbr_conn hbr_sub hbr_inter'
          hbr_edge' hbr_disjK (fun i ↦ hbr_not_wLast i (hhit i)) hxK hyK hzK
          (hwLastK_of_ne hw hwLast_adj.ne.symm (mem_dualCubeCluster.1 hw0_t1).2)
      · have hwK : dualCubeOutside w ∈ K := by
          rw [mem_complClusterSet_false (by simp [(mem_dualCubeCluster.1 hw).1])]
          rw [Finset.mem_insert, Finset.mem_image]; rintro (h1 | ⟨k, -, hk⟩)
          · exact hw0_t1 (mem_dualCubeCluster.2 ⟨by simp [(mem_dualCubeCluster.1 hw).1], h1⟩)
          · exact (hwKeep_adj k).ne (by
              by_contra hne; exact (lem1_outside_ne hw (hwKeep_mem k) hne).2 hk.symm)
        exact case2_finish_w0 hn rfl hK_conn br hbr_conn hbr_sub hbr_inter' hbr_edge'
          hbr_disjK hxK hyK hzK hwK

private lemma two_clusters_case3 {n : ℕ} (hn : 4 ≤ n) {t₁ t₂ : Fin (n - 1) → Bool}
    (ht : t₁ ≠ t₂) {x y z w : DualCubeVertex n}
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n false t₂) (hw : w ∈ dualCubeCluster n false t₂)
    (hxy : x ≠ y) (hzw : z ≠ w) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  classical
  let S : Set (DualCubeVertex n) := {x, y, z, w}
  obtain ⟨P, hPinj, hPpath, hPclust, hPdisj, hPverts, hPedge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega : 2 ≤ n) false t₁ hx hy hxy
  obtain ⟨Q₀, hQ₀inj, hQ₀path, hQ₀clust, hQ₀disj, _, hQ₀edge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega : 2 ≤ n) false t₂ hz hw hzw
  obtain ⟨u, hu_inj, hu_mem⟩ := exists_distinct_mem_support_of_paths hxy hPinj hPpath hPdisj
  obtain ⟨v₀, hv₀_inj, hv₀_mem⟩ := exists_distinct_mem_support_of_paths hzw hQ₀inj hQ₀path hQ₀disj
  let ru : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (u i))
  let rv₀ : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (v₀ i))
  have hru_inj : Function.Injective ru := fun i j hij ↦ by
    by_contra hne
    exact (lem1_outside_ne (hPclust i _ (hu_mem i)) (hPclust j _ (hu_mem j))
      (hu_inj.ne hne)).2 hij
  have hrv₀_inj : Function.Injective rv₀ := fun i j hij ↦ by
    by_contra hne
    exact (lem1_outside_ne (hQ₀clust i _ (hv₀_mem i)) (hQ₀clust j _ (hv₀_mem j))
      (hv₀_inj.ne hne)).2 hij
  obtain ⟨σ, hσ⟩ := exists_equiv_matching_images hru_inj hrv₀_inj
  let Q : ∀ i : Fin (n - 1), (dualCubeGraph n).Walk z w := fun i ↦ Q₀ (σ i)
  let v : Fin (n - 1) → DualCubeVertex n := fun i ↦ v₀ (σ i)
  let rv : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ rv₀ (σ i)
  have hrv_inj : Function.Injective rv := hrv₀_inj.comp σ.injective
  have hQ_verts_inter : Pairwise fun i j ↦
      (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {z, w} := fun i j hij ↦ by
    have hd := hQ₀disj (σ.injective.ne hij)
    ext a; simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ Walk.internallyDisjoint_def.1 hd a h1 h2, by
      rintro (rfl | rfl)
      · exact ⟨(Q₀ (σ i)).start_mem_support, (Q₀ (σ j)).start_mem_support⟩
      · exact ⟨(Q₀ (σ i)).end_mem_support, (Q₀ (σ j)).end_mem_support⟩⟩
  have hc_bound : ({t₁, t₂} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    have h1 : ({t₁, t₂} : Finset (Fin (n - 1) → Bool)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have hpow := add_two_le_two_pow_sub_one hn; omega
  obtain ⟨c, hc_inj, hc_avoid⟩ := exists_tags_avoiding ({t₁, t₂} : Finset _) hc_bound
  let M (i : Fin (n - 1)) : Set (DualCubeVertex n) :=
    dualCubeCluster n false (c i) ∪
      (dualCubeCluster n true (ru i) ∪ dualCubeCluster n true (rv i))
  let H : Fin (n - 1) → (dualCubeGraph n).Subgraph :=
    fun i ↦ bridgeSubgraph (P i).toSubgraph (u i) (M i) (v i) (Q i).toSubgraph
  have hu1 (i : Fin (n - 1)) : dualCubeOutside (u i) ∈ dualCubeCluster n true (ru i) :=
    dualCubeOutside_mem_true (hPclust i _ (hu_mem i))
  have hv1 (i : Fin (n - 1)) : dualCubeOutside (v i) ∈ dualCubeCluster n true (rv i) :=
    dualCubeOutside_mem_true (hQ₀clust (σ i) _ (hv₀_mem (σ i)))
  have hP_sub (i : Fin (n - 1)) : (P i).toSubgraph.verts ⊆ dualCubeCluster n false t₁ :=
    fun a ha ↦ hPclust i a ((P i).mem_verts_toSubgraph.1 ha)
  have hQ_sub (i : Fin (n - 1)) : (Q i).toSubgraph.verts ⊆ dualCubeCluster n false t₂ :=
    fun a ha ↦ hQ₀clust (σ i) a ((Q i).mem_verts_toSubgraph.1 ha)
  have hM_disj {i j : Fin (n - 1)} (hij : i ≠ j) : Disjoint (M i) (M j) := by
    rw [Set.disjoint_left]; rintro a (ha0 | ha1 | ha2) (hb0 | hb1 | hb2)
    exacts [hc_inj.ne hij (eq_of_mem_dualCubeCluster_both ha0 hb0).2,
      absurd (eq_of_mem_dualCubeCluster_both ha0 hb1).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both ha0 hb2).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both ha1 hb0).1 (by decide),
      hru_inj.ne hij (eq_of_mem_dualCubeCluster_both ha1 hb1).2,
      hij (hσ i j (eq_of_mem_dualCubeCluster_both ha1 hb2).2),
      absurd (eq_of_mem_dualCubeCluster_both ha2 hb0).1 (by decide),
      hij.symm (hσ j i (eq_of_mem_dualCubeCluster_both ha2 hb1).2.symm),
      hrv_inj.ne hij (eq_of_mem_dualCubeCluster_both ha2 hb2).2]
  have hCM (t : Fin (n - 1) → Bool) (i : Fin (n - 1)) (hct : c i ≠ t) :
      Disjoint (dualCubeCluster n false t) (M i) := by
    rw [Set.disjoint_left]; rintro a ha (h1 | h2 | h3)
    exacts [hct (eq_of_mem_dualCubeCluster_both ha h1).2.symm,
      absurd (eq_of_mem_dualCubeCluster_both ha h2).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both ha h3).1 (by decide)]
  have hC12 : Disjoint (dualCubeCluster n false t₁) (dualCubeCluster n false t₂) :=
    dualCubeCluster_disjoint (Or.inr ht)
  refine exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs (H := H)
    (fun i ↦ bridgeSubgraph_connected (P i).toSubgraph_connected
      (clusterBlock_threeCluster_connected n (c i) (ru i) (rv i)) (Q i).toSubgraph_connected
      ((P i).mem_verts_toSubgraph.2 (hu_mem i)) (Or.inr (Or.inl (hu1 i)))
      (Or.inr (Or.inr (hv1 i))) ((Q i).mem_verts_toSubgraph.2 (hv₀_mem (σ i))))
    (fun i ↦ by
      rw [bridgeSubgraph_verts ((P i).mem_verts_toSubgraph.2 (hu_mem i)) (Or.inr (Or.inl (hu1 i)))
        (Or.inr (Or.inr (hv1 i))) ((Q i).mem_verts_toSubgraph.2 (hv₀_mem (σ i)))]
      exact sub4_subset
        (Or.inl (Or.inl ((P i).mem_verts_toSubgraph.2 (P i).start_mem_support)))
        (Or.inl (Or.inl ((P i).mem_verts_toSubgraph.2 (P i).end_mem_support)))
        (Or.inr ((Q i).mem_verts_toSubgraph.2 (Q₀ (σ i)).start_mem_support))
        (Or.inr ((Q i).mem_verts_toSubgraph.2 (Q₀ (σ i)).end_mem_support)))
    (fun i j hij ↦ (bridgeSubgraph_pair_inter ((P i).mem_verts_toSubgraph.2 (hu_mem i))
      (Or.inr (Or.inl (hu1 i))) (Or.inr (Or.inr (hv1 i)))
      ((Q i).mem_verts_toSubgraph.2 (hv₀_mem (σ i))) ((P j).mem_verts_toSubgraph.2 (hu_mem j))
      (Or.inr (Or.inl (hu1 j))) (Or.inr (Or.inr (hv1 j)))
      ((Q j).mem_verts_toSubgraph.2 (hv₀_mem (σ j))) (hP_sub i) (hP_sub j) (hQ_sub i) (hQ_sub j)
      hC12 (hCM t₁ i fun h ↦ hc_avoid i (by simp [h]))
      (hCM t₁ j fun h ↦ hc_avoid j (by simp [h])) (hCM t₂ i fun h ↦ hc_avoid i (by simp [h]))
      (hCM t₂ j fun h ↦ hc_avoid j (by simp [h])) (hM_disj hij)
      (by rw [hPverts hij]) (by rw [hQ_verts_inter hij])).trans
      (by rintro a ((rfl | rfl) | (rfl | rfl)) <;> simp))
    (fun i j hij ↦ bridgeSubgraph_edgeSet_disjoint (Or.inr (Or.inl (hu1 i)))
      (Or.inr (Or.inr (hv1 i))) ((P j).mem_verts_toSubgraph.2 (hu_mem j))
      (Or.inr (Or.inl (hu1 j))) (Or.inr (Or.inr (hv1 j)))
      ((Q j).mem_verts_toSubgraph.2 (hv₀_mem (σ j))) (hPedge hij) (hQ₀edge (σ.injective.ne hij))
      ((hCM t₁ j fun h ↦ hc_avoid j (by simp [h])).mono_left (hP_sub i))
      ((hCM t₁ i fun h ↦ hc_avoid i (by simp [h])).symm.mono_right (hP_sub j))
      (hC12.mono (hP_sub i) (hQ_sub j)) (hC12.symm.mono (hQ_sub i) (hP_sub j))
      ((hCM t₂ j fun h ↦ hc_avoid j (by simp [h])).mono_left (hQ_sub i))
      ((hCM t₂ i fun h ↦ hc_avoid i (by simp [h])).symm.mono_right (hQ_sub j)) (hM_disj hij))

private lemma two_clusters_case4 {n : ℕ} (_hn : 4 ≤ n) (t₁ t₂ : Fin (n - 1) → Bool)
    {x y z w : DualCubeVertex n}
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n true t₂) (hw : w ∈ dualCubeCluster n true t₂)
    (hxy : x ≠ y) (hzw : z ≠ w) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  classical
  let S : Set (DualCubeVertex n) := {x, y, z, w}
  obtain ⟨P, hPinj, hPpath, hPclust, hPdisj, hPverts, hPedge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega : 2 ≤ n) false t₁ hx hy hxy
  obtain ⟨Q, hQinj, hQpath, hQclust, hQdisj, hQverts, hQedge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega : 2 ≤ n) true t₂ hz hw hzw
  obtain ⟨u, hu_inj, hu_mem, hu_not⟩ := exists_distinct_mem_support_notMem_one
    (isBipartite_dualCubeGraph n) hxy hPinj hPpath hPdisj
    {dualCubeClusterOutsideMatch n false t₁ t₂} (by simp)
  obtain ⟨v, hv_inj, hv_mem, hv_not⟩ := exists_distinct_mem_support_notMem_one
    (isBipartite_dualCubeGraph n) hzw hQinj hQpath hQdisj
    {dualCubeClusterOutsideMatch n true t₂ t₁} (by simp)
  let r : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (u i))
  let s : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (v i))
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    exact (lem1_outside_ne (hPclust i _ (hu_mem i)) (hPclust j _ (hu_mem j))
      (hu_inj.ne hne)).2 hij
  have hs_inj : Function.Injective s := fun i j hij ↦ by
    by_contra hne
    exact (lem1_outside_ne (hQclust i _ (hv_mem i)) (hQclust j _ (hv_mem j))
      (hv_inj.ne hne)).2 hij
  have hr_ne (i : Fin (n - 1)) : r i ≠ t₂ := fun heq ↦ hu_not i (by
    rw [Finset.mem_singleton]
    exact eq_dualCubeClusterOutsideMatch_of_tag (hPclust i _ (hu_mem i)) heq)
  have hs_ne (i : Fin (n - 1)) : s i ≠ t₁ := fun heq ↦ hv_not i (by
    rw [Finset.mem_singleton]
    exact eq_dualCubeClusterOutsideMatch_of_tag (hQclust i _ (hv_mem i)) heq)
  let M (i : Fin (n - 1)) : Set (DualCubeVertex n) :=
    dualCubeCluster n false (s i) ∪ dualCubeCluster n true (r i)
  let H : Fin (n - 1) → (dualCubeGraph n).Subgraph :=
    fun i ↦ bridgeSubgraph (P i).toSubgraph (u i) (M i) (v i) (Q i).toSubgraph
  have hu1 (i : Fin (n - 1)) : dualCubeOutside (u i) ∈ dualCubeCluster n true (r i) :=
    dualCubeOutside_mem_true (hPclust i _ (hu_mem i))
  have hv0 (i : Fin (n - 1)) : dualCubeOutside (v i) ∈ dualCubeCluster n false (s i) :=
    dualCubeOutside_mem_false (hQclust i _ (hv_mem i))
  have hP_sub (i : Fin (n - 1)) : (P i).toSubgraph.verts ⊆ dualCubeCluster n false t₁ :=
    fun a ha ↦ hPclust i a ((P i).mem_verts_toSubgraph.1 ha)
  have hQ_sub (i : Fin (n - 1)) : (Q i).toSubgraph.verts ⊆ dualCubeCluster n true t₂ :=
    fun a ha ↦ hQclust i a ((Q i).mem_verts_toSubgraph.1 ha)
  have hM_disj {i j : Fin (n - 1)} (hij : i ≠ j) : Disjoint (M i) (M j) := by
    rw [Set.disjoint_left]; rintro a (ha0 | ha1) (hb0 | hb1)
    exacts [hs_inj.ne hij (eq_of_mem_dualCubeCluster_both ha0 hb0).2,
      absurd (eq_of_mem_dualCubeCluster_both ha0 hb1).1 (by decide),
      absurd (eq_of_mem_dualCubeCluster_both ha1 hb0).1 (by decide),
      hr_inj.ne hij (eq_of_mem_dualCubeCluster_both ha1 hb1).2]
  have hCM1 (i : Fin (n - 1)) : Disjoint (dualCubeCluster n false t₁) (M i) := by
    rw [Set.disjoint_left]; rintro a ha (h0 | h1)
    exacts [hs_ne i (eq_of_mem_dualCubeCluster_both ha h0).2.symm,
      absurd (eq_of_mem_dualCubeCluster_both ha h1).1 (by decide)]
  have hCM2 (i : Fin (n - 1)) : Disjoint (dualCubeCluster n true t₂) (M i) := by
    rw [Set.disjoint_left]; rintro a ha (h0 | h1)
    exacts [absurd (eq_of_mem_dualCubeCluster_both ha h0).1 (by decide),
      hr_ne i (eq_of_mem_dualCubeCluster_both ha h1).2.symm]
  have hC12 : Disjoint (dualCubeCluster n false t₁) (dualCubeCluster n true t₂) :=
    dualCubeCluster_disjoint (Or.inl (by decide))
  refine exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs (H := H)
    (fun i ↦ bridgeSubgraph_connected (P i).toSubgraph_connected
      (clusterBlock_twoCluster_connected n (s i) (r i)) (Q i).toSubgraph_connected
      ((P i).mem_verts_toSubgraph.2 (hu_mem i)) (Or.inr (hu1 i)) (Or.inl (hv0 i))
      ((Q i).mem_verts_toSubgraph.2 (hv_mem i)))
    (fun i ↦ by
      rw [bridgeSubgraph_verts ((P i).mem_verts_toSubgraph.2 (hu_mem i)) (Or.inr (hu1 i))
        (Or.inl (hv0 i)) ((Q i).mem_verts_toSubgraph.2 (hv_mem i))]
      exact sub4_subset
        (Or.inl (Or.inl ((P i).mem_verts_toSubgraph.2 (P i).start_mem_support)))
        (Or.inl (Or.inl ((P i).mem_verts_toSubgraph.2 (P i).end_mem_support)))
        (Or.inr ((Q i).mem_verts_toSubgraph.2 (Q i).start_mem_support))
        (Or.inr ((Q i).mem_verts_toSubgraph.2 (Q i).end_mem_support)))
    (fun i j hij ↦ (bridgeSubgraph_pair_inter ((P i).mem_verts_toSubgraph.2 (hu_mem i))
      (Or.inr (hu1 i)) (Or.inl (hv0 i)) ((Q i).mem_verts_toSubgraph.2 (hv_mem i))
      ((P j).mem_verts_toSubgraph.2 (hu_mem j)) (Or.inr (hu1 j)) (Or.inl (hv0 j))
      ((Q j).mem_verts_toSubgraph.2 (hv_mem j)) (hP_sub i) (hP_sub j) (hQ_sub i) (hQ_sub j)
      hC12 (hCM1 i) (hCM1 j) (hCM2 i) (hCM2 j) (hM_disj hij)
      (by rw [hPverts hij]) (by rw [hQverts hij])).trans
      (by rintro a ((rfl | rfl) | (rfl | rfl)) <;> simp))
    (fun i j hij ↦ bridgeSubgraph_edgeSet_disjoint (Or.inr (hu1 i)) (Or.inl (hv0 i))
      ((P j).mem_verts_toSubgraph.2 (hu_mem j)) (Or.inr (hu1 j)) (Or.inl (hv0 j))
      ((Q j).mem_verts_toSubgraph.2 (hv_mem j)) (hPedge hij) (hQedge hij)
      ((hCM1 j).mono_left (hP_sub i)) ((hCM1 i).symm.mono_right (hP_sub j))
      (hC12.mono (hP_sub i) (hQ_sub j)) (hC12.symm.mono (hQ_sub i) (hP_sub j))
      ((hCM2 j).mono_left (hQ_sub i)) ((hCM2 i).symm.mono_right (hQ_sub j)) (hM_disj hij))

end Cases

/-! ### 3. Main Theorem -/

section MainTheorem

private lemma exists_three_of_ncard_eq_three {α : Type*} {A : Set α} (h : A.ncard = 3) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = {x, y, z} := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : A.ncard ≠ 0)
  have hdiff : (A \ {x}).ncard = 2 := by rw [Set.ncard_sdiff_singleton_of_mem hx, h]
  obtain ⟨y, z, hyz, hdiff_eq⟩ := Set.ncard_eq_two.1 hdiff
  have hy : y ∈ A \ {x} := hdiff_eq ▸ by simp
  have hz : z ∈ A \ {x} := hdiff_eq ▸ by simp
  refine ⟨x, y, z, Ne.symm hy.2, Ne.symm hz.2, hyz, ?_⟩
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, by rintro (rfl | rfl | rfl) <;> [exact hx; exact hy.1; exact hz.1]⟩
  by_cases hvx : v = x
  · exact Or.inl hvx
  · have hm : v ∈ A \ {x} := ⟨hv, hvx⟩; rw [hdiff_eq] at hm; exact Or.inr hm

private lemma thm_two_clusters_class0 {n : ℕ} (hn : 4 ≤ n) (S : Set (DualCubeVertex n))
    (t₁ : Fin (n - 1) → Bool) (c₂ : Bool × (Fin (n - 1) → Bool)) (hc : (false, t₁) ≠ c₂)
    (hS_eq : S = (S ∩ dualCubeCluster n false t₁) ∪ (S ∩ dualCubeCluster n c₂.1 c₂.2))
    (hge : (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard ≤ (S ∩ dualCubeCluster n false t₁).ncard)
    (hcard : (S ∩ dualCubeCluster n false t₁).ncard +
      (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard = 4)
    (hpos : 1 ≤ (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  let S₁ := S ∩ dualCubeCluster n false t₁
  let S₂ := S ∩ dualCubeCluster n c₂.1 c₂.2
  have hge' : S₂.ncard ≤ S₁.ncard := hge
  have hcard' : S₁.ncard + S₂.ncard = 4 := hcard
  have hpos' : 1 ≤ S₂.ncard := hpos
  have hcases : (S₁.ncard = 3 ∧ S₂.ncard = 1) ∨ (S₁.ncard = 2 ∧ S₂.ncard = 2) := by omega
  rcases hcases with ⟨h3, h1⟩ | ⟨h2a, h2b⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, hS₁⟩ := exists_three_of_ncard_eq_three h3
    obtain ⟨w, hS₂⟩ := Set.ncard_eq_one.1 h1
    have hS : S = {x, y, z, w} := by
      change S = S₁ ∪ S₂ at hS_eq; rw [hS_eq, hS₁, hS₂]; ext v; simp; tauto
    have hx : x ∈ dualCubeCluster n false t₁ := (hS₁ ▸ by simp : x ∈ S₁).2
    have hy : y ∈ dualCubeCluster n false t₁ := (hS₁ ▸ by simp : y ∈ S₁).2
    have hz : z ∈ dualCubeCluster n false t₁ := (hS₁ ▸ by simp : z ∈ S₁).2
    have hw : w ∈ dualCubeCluster n c₂.1 c₂.2 := (hS₂ ▸ by simp : w ∈ S₂).2
    rw [hS]; rcases c₂ with ⟨b₂, t₂⟩; cases b₂
    · exact two_clusters_case1 hn (fun h ↦ hc (by simp [h])) hx hy hz hw hxy hxz hyz
    · exact two_clusters_case2 hn t₁ t₂ hx hy hz hw hxy hxz hyz
  · obtain ⟨x, y, hxy, hS₁⟩ := Set.ncard_eq_two.1 h2a
    obtain ⟨z, w, hzw, hS₂⟩ := Set.ncard_eq_two.1 h2b
    have hS : S = {x, y, z, w} := by
      change S = S₁ ∪ S₂ at hS_eq; rw [hS_eq, hS₁, hS₂]; ext v; simp; tauto
    have hx : x ∈ dualCubeCluster n false t₁ := (hS₁ ▸ by simp : x ∈ S₁).2
    have hy : y ∈ dualCubeCluster n false t₁ := (hS₁ ▸ by simp : y ∈ S₁).2
    have hz : z ∈ dualCubeCluster n c₂.1 c₂.2 := (hS₂ ▸ by simp : z ∈ S₂).2
    have hw : w ∈ dualCubeCluster n c₂.1 c₂.2 := (hS₂ ▸ by simp : w ∈ S₂).2
    rw [hS]; rcases c₂ with ⟨b₂, t₂⟩; cases b₂
    · exact two_clusters_case3 hn (fun h ↦ hc (by simp [h])) hx hy hz hw hxy hzw
    · exact two_clusters_case4 hn t₁ t₂ hx hy hz hw hxy hzw

private lemma thm_two_clusters_ordered {n : ℕ} (hn : 4 ≤ n) (S : Set (DualCubeVertex n))
    (c₁ c₂ : Bool × (Fin (n - 1) → Bool)) (hc : c₁ ≠ c₂)
    (hS_eq : S = (S ∩ dualCubeCluster n c₁.1 c₁.2) ∪ (S ∩ dualCubeCluster n c₂.1 c₂.2))
    (hge : (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard ≤ (S ∩ dualCubeCluster n c₁.1 c₁.2).ncard)
    (hcard : (S ∩ dualCubeCluster n c₁.1 c₁.2).ncard +
      (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard = 4)
    (hpos : 1 ≤ (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  rcases c₁ with ⟨b₁, t₁⟩; cases b₁
  · exact thm_two_clusters_class0 hn S t₁ c₂ hc hS_eq hge hcard hpos
  · rw [← exists_steinerFamily_iff_dualCubeClassSwap]
    let sw := dualCubeClassSwapIso n; let S' := sw '' S
    have hsw_inter (b : Bool) (t : Fin (n - 1) → Bool) :
        S' ∩ dualCubeCluster n (!b) t = sw '' (S ∩ dualCubeCluster n b t) := by
      rw [← dualCubeClassSwapIso_image_cluster n b t, ← Set.image_inter sw.injective]
    have h1 : S' ∩ dualCubeCluster n false t₁ = sw '' (S ∩ dualCubeCluster n true t₁) := by
      simpa using hsw_inter true t₁
    have hS'_eq :
        S' = (S' ∩ dualCubeCluster n false t₁) ∪ (S' ∩ dualCubeCluster n (!c₂.1) c₂.2) := by
      rw [h1, hsw_inter c₂.1 c₂.2, ← Set.image_union, ← hS_eq]
    have hnc1 : (S' ∩ dualCubeCluster n false t₁).ncard =
        (S ∩ dualCubeCluster n true t₁).ncard := by
      rw [h1, Set.ncard_image_of_injective _ sw.injective]
    have hnc2 : (S' ∩ dualCubeCluster n (!c₂.1) c₂.2).ncard =
        (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard := by
      rw [hsw_inter c₂.1 c₂.2, Set.ncard_image_of_injective _ sw.injective]
    have hc' : (false, t₁) ≠ (!c₂.1, c₂.2) := fun h ↦ hc (by
      rcases Prod.mk.inj h with ⟨hb, ht⟩; exact Prod.ext (by simpa using hb.symm) ht)
    exact thm_two_clusters_class0 hn S' t₁ (!c₂.1, c₂.2) hc' hS'_eq
      (by simpa [hnc1, hnc2] using hge) (by simpa [hnc1, hnc2] using hcard)
      (by simpa [hnc2] using hpos)

/-- Any set of four distinct vertices belonging to exactly two clusters of `dualCubeGraph n`
(`4 ≤ n`) admits `n - 1` internally disjoint Steiner trees. -/
theorem thm_two_clusters_steiner {n : ℕ} (hn : 4 ≤ n) (S : Set (DualCubeVertex n))
    (hS_card : S.ncard = 4) (hclusters : (dualCubeClusterOf '' S).ncard = 2) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨c₁, c₂, hc, himg⟩ := Set.ncard_eq_two.1 hclusters
  let S₁ := S ∩ dualCubeCluster n c₁.1 c₁.2
  let S₂ := S ∩ dualCubeCluster n c₂.1 c₂.2
  have hS_eq : S = S₁ ∪ S₂ := by
    ext v; refine ⟨fun hv ↦ ?_, by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
    rcases (himg ▸ Set.mem_image_of_mem _ hv : dualCubeClusterOf v ∈ ({c₁, c₂} : Set _)) with
      h1 | h2
    · exact Or.inl ⟨hv, mem_dualCubeCluster_iff_clusterOf.2 h1⟩
    · exact Or.inr ⟨hv, mem_dualCubeCluster_iff_clusterOf.2 h2⟩
  have hdisj : Disjoint S₁ S₂ :=
    (dualCubeCluster_disjoint (by by_contra! h; exact hc (Prod.ext h.1 h.2))).mono
      Set.inter_subset_right Set.inter_subset_right
  have hcard : S₁.ncard + S₂.ncard = 4 := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← hS_eq, hS_card]
  have hpos1 : 1 ≤ S₁.ncard := by
    obtain ⟨v, hv, hvc⟩ : c₁ ∈ dualCubeClusterOf '' S := himg ▸ Set.mem_insert c₁ {c₂}
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).2
      ⟨v, hv, mem_dualCubeCluster_iff_clusterOf.2 hvc⟩)
  have hpos2 : 1 ≤ S₂.ncard := by
    obtain ⟨v, hv, hvc⟩ : c₂ ∈ dualCubeClusterOf '' S :=
      himg ▸ Set.mem_insert_of_mem c₁ (Set.mem_singleton c₂)
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).2
      ⟨v, hv, mem_dualCubeCluster_iff_clusterOf.2 hvc⟩)
  by_cases hle : S₂.ncard ≤ S₁.ncard
  · exact thm_two_clusters_ordered hn S c₁ c₂ hc hS_eq hle hcard hpos2
  · have hS_eq' : S = S₂ ∪ S₁ := by rw [Set.union_comm]; exact hS_eq
    change ¬ (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard ≤
      (S ∩ dualCubeCluster n c₁.1 c₁.2).ncard at hle
    change (S ∩ dualCubeCluster n c₁.1 c₁.2).ncard +
      (S ∩ dualCubeCluster n c₂.1 c₂.2).ncard = 4 at hcard
    exact thm_two_clusters_ordered hn S c₂ c₁ hc.symm hS_eq' (by omega) (by omega) hpos1

end MainTheorem

end Papers.arxiv_1803_10414
