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

import Papers.arxiv_1803_10414.ClusterPaths
import Papers.arxiv_1803_10414.SupportAvoidance

/-!
# Three-Cluster Steiner Families in Dual Cubes

Formalizes Theorem  of *Two kinds of generalized connectivity of dual cubes*
(`arXiv:1803.10414v1`) inside `Papers.arxiv_1803_10414`: any four distinct vertices belonging to
exactly three clusters of `dualCubeGraph n` (`4 ≤ n`) admit `n - 1` internally disjoint Steiner
trees under standard Lean axioms:

* `thm_three_clusters_steiner`: main three-cluster Steiner family theorem,
  covering the three class distributions (`(0,0,0)`, `(0,0,1)`, and `(0,1,1)` up to class swap),
  including the length-1 edge obstruction subcase via cluster vertex deletion.

## Source correspondence

Corresponds to Theorem  (Cases 1, 2, 3, and Subcases 3.1–3.2) of
`dualcubes.tex` (`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_1803_10414

open SimpleGraph

/-! ### 1. Subgraph-Gluing and Cluster Disjointness Helpers -/

section SubgraphHelpers

private lemma adj_of_walk_length_eq_one {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.length = 1) : G.Adj x y := by
  cases p with
  | nil => simp at hp
  | @cons _ _ _ hadj q => cases q with | nil => exact hadj | cons _ _ => simp at hp

private lemma mem_edgeSet_of_walk_length_eq_one {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.length = 1) : s(x, y) ∈ p.toSubgraph.edgeSet := by
  cases p with
  | nil => simp at hp
  | @cons _ _ _ hadj q => cases q with | nil => simp | cons _ _ => simp at hp

private lemma toSubgraph_verts_inter_eq_of_internallyDisjoint {V : Type*} {G : SimpleGraph V}
    {x y : V} {p q : G.Walk x y} (hpq : p.InternallyDisjoint q) :
    p.toSubgraph.verts ∩ q.toSubgraph.verts = {x, y} := by
  ext v; simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hp, hq⟩ ↦ (Walk.internallyDisjoint_def.1 hpq) v hp hq, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨p.start_mem_support, q.start_mem_support⟩
  · exact ⟨p.end_mem_support, q.end_mem_support⟩

private lemma adj_toWalk_family_props {V : Type*} {G : SimpleGraph V} {z : V} {C : Set V}
    (hz : z ∈ C) {m : ℕ} {w : Fin m → V} (hw_inj : Function.Injective w)
    (hw_mem : ∀ i, w i ∈ C) (hadj : ∀ i, G.Adj z (w i)) :
    (∀ i v, v ∈ (hadj i).toWalk.support → v ∈ C) ∧
      Pairwise fun i j ↦
        (hadj i).toWalk.toSubgraph.verts ∩ (hadj j).toWalk.toSubgraph.verts = {z} := by
  refine ⟨fun i v hv ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hz
    · exact hw_mem i
  · ext v; simp only [Set.mem_inter_iff, Walk.mem_verts_toSubgraph, Walk.support_cons,
      Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
    rintro ⟨h1, h2⟩
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2
      · exact absurd (hw_inj (h1.symm.trans h2)) hij

private lemma edge_eq_mk_of_mem_pair {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {x y : V} {e : Sym2 V} (he : e ∈ H.edgeSet) (hsub : ∀ v ∈ e, v = x ∨ v = y) :
    e = s(x, y) := by
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := (H.edgeSet_subset he).ne
  rcases hsub a (Sym2.mem_mk_left _ _) with rfl | rfl <;>
    rcases hsub b (Sym2.mem_mk_right _ _) with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hab rfl).elim

private lemma notMem_edgeSet_of_exists_notMem_verts {V : Type*} {G : SimpleGraph V}
    {B : G.Subgraph} {e : Sym2 V} (h : ∃ v ∈ e, v ∉ B.verts) : e ∉ B.edgeSet := by
  intro he; obtain ⟨v, hve, hvB⟩ := h; exact hvB (B.mem_verts_of_mem_edge he hve)

private lemma disj_01 {n : ℕ} (t₀ t₁ : Fin (n - 1) → Bool) :
    Disjoint (dualCubeCluster n false t₀) (dualCubeCluster n true t₁) :=
  dualCubeCluster_disjoint (Or.inl Bool.false_ne_true)

private lemma disj_10 {n : ℕ} (t₁ t₀ : Fin (n - 1) → Bool) :
    Disjoint (dualCubeCluster n true t₁) (dualCubeCluster n false t₀) :=
  dualCubeCluster_disjoint (Or.inl Bool.false_ne_true.symm)

private lemma disj_tag {n : ℕ} {b : Bool} {t₁ t₂ : Fin (n - 1) → Bool} (ht : t₁ ≠ t₂) :
    Disjoint (dualCubeCluster n b t₁) (dualCubeCluster n b t₂) :=
  dualCubeCluster_disjoint (Or.inr ht)

private lemma false_of_01 {n : ℕ} {t₁ t₂ : Fin (n - 1) → Bool} {v : DualCubeVertex n}
    (h₀ : v ∈ dualCubeCluster n false t₁) (h₁ : v ∈ dualCubeCluster n true t₂) : False :=
  Set.disjoint_left.1 (disj_01 t₁ t₂) h₀ h₁

private lemma false_of_tag {n : ℕ} {b : Bool} {t₁ t₂ : Fin (n - 1) → Bool} (ht : t₁ ≠ t₂)
    {v : DualCubeVertex n} (h₁ : v ∈ dualCubeCluster n b t₁)
    (h₂ : v ∈ dualCubeCluster n b t₂) : False :=
  Set.disjoint_left.1 (disj_tag ht) h₁ h₂

private lemma disj_two_clusters_bool {n : ℕ} {s₁ r₁ s₂ r₂ : Fin (n - 1) → Bool}
    (hs : s₁ ≠ s₂) (hr : r₁ ≠ r₂) :
    Disjoint (dualCubeCluster n false s₁ ∪ dualCubeCluster n true r₁)
      (dualCubeCluster n false s₂ ∪ dualCubeCluster n true r₂) :=
  Disjoint.union_left
    (Disjoint.union_right (disj_tag hs) (disj_01 s₁ r₂))
    (Disjoint.union_right (disj_10 r₁ s₂) (disj_tag hr))

private lemma disj_three_clusters {n : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin (n - 1) → Bool}
    (ha₁ : a₁ ≠ a₂) (hb₁ : a₁ ≠ b₂) (ha₂ : b₁ ≠ a₂) (hb₂ : b₁ ≠ b₂) (hc : c₁ ≠ c₂) :
    Disjoint
      (dualCubeCluster n false a₁ ∪ dualCubeCluster n false b₁ ∪ dualCubeCluster n true c₁)
      (dualCubeCluster n false a₂ ∪ dualCubeCluster n false b₂ ∪ dualCubeCluster n true c₂) :=
  Disjoint.union_left
    (Disjoint.union_left
      (Disjoint.union_right (Disjoint.union_right (disj_tag ha₁) (disj_tag hb₁)) (disj_01 _ _))
      (Disjoint.union_right (Disjoint.union_right (disj_tag ha₂) (disj_tag hb₂)) (disj_01 _ _)))
    (Disjoint.union_right (Disjoint.union_right (disj_10 _ _) (disj_10 _ _)) (disj_tag hc))

private lemma outsideTag_inj_of_mem_cluster {n m : ℕ} {cls : Bool} {t : Fin (n - 1) → Bool}
    {u : Fin m → DualCubeVertex n} (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, u i ∈ dualCubeCluster n cls t) :
    Function.Injective (fun i ↦ dualCubeTag (dualCubeOutside (u i))) := fun _ _ h ↦
  hu_inj (by_contra fun hne ↦ (lem1_outside_ne (hu_mem _) (hu_mem _) hne).2 h)

private lemma dualCubeOutside_mem_cluster_of_tag {n : ℕ} {cls : Bool}
    {t : Fin (n - 1) → Bool} {v : DualCubeVertex n} (hv : v ∈ dualCubeCluster n cls t) :
    dualCubeOutside v ∈ dualCubeCluster n (!cls) (dualCubeTag (dualCubeOutside v)) :=
  mem_dualCubeCluster.2 ⟨by simp [(mem_dualCubeCluster.1 hv).1], rfl⟩

private lemma exists_cluster_vertices_outside_matching (n : ℕ) (cls : Bool)
    (tag : Fin (n - 1) → Bool) {k : ℕ} (t : Fin k → (Fin (n - 1) → Bool))
    (ht : Function.Injective t) :
    ∃ v : Fin k → DualCubeVertex n,
      Function.Injective v ∧ (∀ i, v i ∈ dualCubeCluster n cls tag) ∧
      (∀ i, dualCubeOutside (v i) ∈ dualCubeCluster n (!cls) (t i)) := by
  obtain ⟨v, hv_inj, hv_mem, hv_tag⟩ := exists_cluster_vertices_matching_tags n cls tag t ht
  exact ⟨v, hv_inj, hv_mem, fun i ↦ hv_tag i ▸ dualCubeOutside_mem_cluster_of_tag (hv_mem i)⟩

private lemma clusterBlock_one_one_connected (n : ℕ) (t₀ t₁ : Fin (n - 1) → Bool) :
    (clusterBlock n (dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁)).Connected := by
  have h := clusterBlock_biUnion_dualCubeCluster_connected (n := n)
    (Set.singleton_nonempty t₀) (Set.singleton_nonempty t₁)
  have heq :
      ((⋃ i ∈ ({t₀} : Set (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
        (⋃ j ∈ ({t₁} : Set (Fin (n - 1) → Bool)), dualCubeCluster n true j)) =
      (dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁) := by simp
  rwa [heq] at h

private lemma clusterBlock_two_one_connected (n : ℕ) (t₀ t₀' t₁ : Fin (n - 1) → Bool) :
    (clusterBlock n
      (dualCubeCluster n false t₀ ∪ dualCubeCluster n false t₀' ∪
        dualCubeCluster n true t₁)).Connected := by
  have h := clusterBlock_biUnion_dualCubeCluster_connected (n := n)
    (Set.insert_nonempty t₀ {t₀'}) (Set.singleton_nonempty t₁)
  have heq :
      ((⋃ i ∈ ({t₀, t₀'} : Set (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
        (⋃ j ∈ ({t₁} : Set (Fin (n - 1) → Bool)), dualCubeCluster n true j)) =
      (dualCubeCluster n false t₀ ∪ dualCubeCluster n false t₀' ∪
        dualCubeCluster n true t₁) := by
    ext v; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_prop, exists_eq_or_imp, exists_eq_left]
  rwa [heq] at h

private def bridgeSubgraph {n : ℕ} {x y z w : DualCubeVertex n}
    (P : (dualCubeGraph n).Walk x y) (u zV wV : DualCubeVertex n)
    (Q : (dualCubeGraph n).Walk z zV) (R : (dualCubeGraph n).Walk w wV)
    (K : Set (DualCubeVertex n)) : (dualCubeGraph n).Subgraph :=
  P.toSubgraph ⊔ (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside u) ⊔
    clusterBlock n K ⊔ (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside zV) ⊔
    Q.toSubgraph ⊔ (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside wV) ⊔ R.toSubgraph

private lemma bridgeSubgraph_verts {n : ℕ} {x y z w : DualCubeVertex n}
    {P : (dualCubeGraph n).Walk x y} {u zV wV : DualCubeVertex n}
    {Q : (dualCubeGraph n).Walk z zV} {R : (dualCubeGraph n).Walk w wV}
    {K : Set (DualCubeVertex n)} (hu : u ∈ P.support) (hu_out : dualCubeOutside u ∈ K)
    (hz_out : dualCubeOutside zV ∈ K) (hw_out : dualCubeOutside wV ∈ K) :
    (bridgeSubgraph P u zV wV Q R K).verts =
      P.toSubgraph.verts ∪ Q.toSubgraph.verts ∪ R.toSubgraph.verts ∪ K := by
  ext v
  simp only [bridgeSubgraph, Subgraph.verts_sup, subgraphOfAdj_verts, clusterBlock_verts,
    Walk.mem_verts_toSubgraph, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((((((hv | rfl | rfl) | hv) | rfl | rfl) | hv) | rfl | rfl) | hv)
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inr hu_out
    · exact Or.inr hv
    · exact Or.inl (Or.inl (Or.inr Q.end_mem_support))
    · exact Or.inr hz_out
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr R.end_mem_support)
    · exact Or.inr hw_out
    · exact Or.inl (Or.inr hv)
  · rintro (((hv | hv) | hv) | hv)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hv)))))
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inr hv
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hv))))

private lemma bridgeSubgraph_connected {n : ℕ} {x y z w : DualCubeVertex n}
    {P : (dualCubeGraph n).Walk x y} {u zV wV : DualCubeVertex n}
    {Q : (dualCubeGraph n).Walk z zV} {R : (dualCubeGraph n).Walk w wV}
    {K : Set (DualCubeVertex n)} (hK : (clusterBlock n K).Connected) (hu : u ∈ P.support)
    (hu_out : dualCubeOutside u ∈ K) (hz_out : dualCubeOutside zV ∈ K)
    (hw_out : dualCubeOutside wV ∈ K) :
    (bridgeSubgraph P u zV wV Q R K).Connected := by
  have c1 : (P.toSubgraph ⊔ (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside u)).Connected :=
    subgraph_connected_sup P.toSubgraph_connected (Subgraph.subgraphOfAdj_connected _)
      ⟨u, P.mem_verts_toSubgraph.2 hu, by simp⟩
  have c2 := subgraph_connected_sup c1 hK ⟨dualCubeOutside u, Or.inr (by simp), hu_out⟩
  have c3 : (_ ⊔ (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside zV)).Connected :=
    subgraph_connected_sup c2 (Subgraph.subgraphOfAdj_connected _)
      ⟨dualCubeOutside zV, Or.inr hz_out, by simp⟩
  have c4 := subgraph_connected_sup c3 Q.toSubgraph_connected
    ⟨zV, Or.inr (by simp), Q.mem_verts_toSubgraph.2 Q.end_mem_support⟩
  have c5 : (_ ⊔ (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside wV)).Connected :=
    subgraph_connected_sup c4 (Subgraph.subgraphOfAdj_connected _)
      ⟨dualCubeOutside wV, Or.inl (Or.inl (Or.inr hw_out)), by simp⟩
  exact subgraph_connected_sup c5 R.toSubgraph_connected
    ⟨wV, Or.inr (by simp), R.mem_verts_toSubgraph.2 R.end_mem_support⟩

private lemma bridgeSubgraph_edge_in_PQR {n : ℕ} {x y z w : DualCubeVertex n}
    {P : (dualCubeGraph n).Walk x y} {u zV wV : DualCubeVertex n}
    {Q : (dualCubeGraph n).Walk z zV} {R : (dualCubeGraph n).Walk w wV}
    {K : Set (DualCubeVertex n)} {B : (dualCubeGraph n).Subgraph} (hKB : Disjoint K B.verts)
    (hu_out : dualCubeOutside u ∈ K) (hz_out : dualCubeOutside zV ∈ K)
    (hw_out : dualCubeOutside wV ∈ K) {e : Sym2 (DualCubeVertex n)}
    (he : e ∈ (bridgeSubgraph P u zV wV Q R K).edgeSet) (heB : e ∈ B.edgeSet) :
    e ∈ P.toSubgraph.edgeSet ∨ e ∈ Q.toSubgraph.edgeSet ∨ e ∈ R.toSubgraph.edgeSet := by
  simp only [bridgeSubgraph, Subgraph.edgeSet_sup, Set.mem_union, edgeSet_subgraphOfAdj,
    Set.mem_singleton_iff] at he
  rcases he with ((((((h | h) | h) | h) | h) | h) | h)
  · exact Or.inl h
  · exact absurd heB (notMem_edgeSet_of_exists_notMem_verts
      ⟨dualCubeOutside u, by simp [h], Set.disjoint_left.1 hKB hu_out⟩)
  · exact absurd heB (notMem_edgeSet_of_exists_notMem_verts (by
      induction e using Sym2.ind with | _ v₁ _ =>
      exact ⟨v₁, Sym2.mem_mk_left _ _,
        Set.disjoint_left.1 hKB (mem_verts_of_mem_edgeSet_clusterBlock h (Sym2.mem_mk_left _ _))⟩))
  · exact absurd heB (notMem_edgeSet_of_exists_notMem_verts
      ⟨dualCubeOutside zV, by simp [h], Set.disjoint_left.1 hKB hz_out⟩)
  · exact Or.inr (Or.inl h)
  · exact absurd heB (notMem_edgeSet_of_exists_notMem_verts
      ⟨dualCubeOutside wV, by simp [h], Set.disjoint_left.1 hKB hw_out⟩)
  · exact Or.inr (Or.inr h)

private lemma bridgeSubgraph_family_spec {n m : ℕ} {x y z w : DualCubeVertex n}
    {C_P C_Q C_R : Set (DualCubeVertex n)}
    (hPQ : Disjoint C_P C_Q) (hPR : Disjoint C_P C_R) (hQR : Disjoint C_Q C_R)
    (K : Fin m → Set (DualCubeVertex n))
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (hKP : ∀ i, Disjoint (K i) C_P) (hKQ : ∀ i, Disjoint (K i) C_Q)
    (hKR : ∀ i, Disjoint (K i) C_R) (hK_conn : ∀ i, (clusterBlock n (K i)).Connected)
    {P : Fin m → (dualCubeGraph n).Walk x y}
    (hP_verts : ∀ i v, v ∈ (P i).support → v ∈ C_P)
    (hP_inter : Pairwise fun i j ↦ (P i).toSubgraph.verts ∩ (P j).toSubgraph.verts = {x, y})
    (hP_edge : Pairwise fun i j ↦ Disjoint (P i).toSubgraph.edgeSet (P j).toSubgraph.edgeSet)
    {u : Fin m → DualCubeVertex n} (hu_mem : ∀ i, u i ∈ (P i).support)
    (hu_out : ∀ i, dualCubeOutside (u i) ∈ K i)
    {zVec : Fin m → DualCubeVertex n} (hz_out : ∀ i, dualCubeOutside (zVec i) ∈ K i)
    (Q : ∀ i, (dualCubeGraph n).Walk z (zVec i))
    (hQ_verts : ∀ i v, v ∈ (Q i).support → v ∈ C_Q)
    (hQ_inter : Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {z})
    {wVec : Fin m → DualCubeVertex n} (hw_out : ∀ i, dualCubeOutside (wVec i) ∈ K i)
    (R : ∀ i, (dualCubeGraph n).Walk w (wVec i))
    (hR_verts : ∀ i v, v ∈ (R i).support → v ∈ C_R)
    (hR_inter : Pairwise fun i j ↦ (R i).toSubgraph.verts ∩ (R j).toSubgraph.verts = {w}) :
    let H (i : Fin m) := bridgeSubgraph (P i) (u i) (zVec i) (wVec i) (Q i) (R i) (K i)
    (∀ i, (H i).Connected) ∧ (∀ i, ({x, y, z, w} : Set (DualCubeVertex n)) ⊆ (H i).verts) ∧
    (Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ {x, y, z, w}) ∧
    (Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
  intro H
  have hH_verts (i : Fin m) :
      (H i).verts = (P i).toSubgraph.verts ∪ (Q i).toSubgraph.verts ∪
        (R i).toSubgraph.verts ∪ K i :=
    bridgeSubgraph_verts (hu_mem i) (hu_out i) (hz_out i) (hw_out i)
  have hK_H {a b : Fin m} (hab : a ≠ b) : Disjoint (K a) (H b).verts := by
    rw [Set.disjoint_left, hH_verts b]; rintro v hv (((h | h) | h) | h)
    · exact Set.disjoint_left.1 (hKP a) hv (hP_verts b v ((P b).mem_verts_toSubgraph.1 h))
    · exact Set.disjoint_left.1 (hKQ a) hv (hQ_verts b v ((Q b).mem_verts_toSubgraph.1 h))
    · exact Set.disjoint_left.1 (hKR a) hv (hR_verts b v ((R b).mem_verts_toSubgraph.1 h))
    · exact Set.disjoint_left.1 (hK_disj hab) hv h
  refine ⟨fun i ↦ bridgeSubgraph_connected (hK_conn i) (hu_mem i) (hu_out i) (hz_out i) (hw_out i),
    fun i ↦ ?_, fun i j hij v ⟨hvi, hvj⟩ ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hH_verts i]; rintro v (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl ((P i).mem_verts_toSubgraph.2 (P i).start_mem_support)))
    · exact Or.inl (Or.inl (Or.inl ((P i).mem_verts_toSubgraph.2 (P i).end_mem_support)))
    · exact Or.inl (Or.inl (Or.inr ((Q i).mem_verts_toSubgraph.2 (Q i).start_mem_support)))
    · exact Or.inl (Or.inr ((R i).mem_verts_toSubgraph.2 (R i).start_mem_support))
  · have hvi' := hvi; have hvj' := hvj; rw [hH_verts i] at hvi; rw [hH_verts j] at hvj
    have hPi (a : Fin m) {v} (hv : v ∈ (P a).toSubgraph.verts) : v ∈ C_P :=
      hP_verts a v ((P a).mem_verts_toSubgraph.1 hv)
    have hQi (a : Fin m) {v} (hv : v ∈ (Q a).toSubgraph.verts) : v ∈ C_Q :=
      hQ_verts a v ((Q a).mem_verts_toSubgraph.1 hv)
    have hRi (a : Fin m) {v} (hv : v ∈ (R a).toSubgraph.verts) : v ∈ C_R :=
      hR_verts a v ((R a).mem_verts_toSubgraph.1 hv)
    rcases hvi with ((hiP | hiQ) | hiR) | hiK
    · rcases hvj with ((hjP | hjQ) | hjR) | hjK
      · have hmem : v ∈ (P i).toSubgraph.verts ∩ (P j).toSubgraph.verts := ⟨hiP, hjP⟩
        rw [hP_inter hij] at hmem; rcases hmem with rfl | rfl <;> simp
      · exact (Set.disjoint_left.1 hPQ (hPi i hiP) (hQi j hjQ)).elim
      · exact (Set.disjoint_left.1 hPR (hPi i hiP) (hRi j hjR)).elim
      · exact (Set.disjoint_left.1 (hK_H hij.symm) hjK hvi').elim
    · rcases hvj with ((hjP | hjQ) | hjR) | hjK
      · exact (Set.disjoint_left.1 hPQ (hPi j hjP) (hQi i hiQ)).elim
      · have hmem : v ∈ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts := ⟨hiQ, hjQ⟩
        rw [hQ_inter hij] at hmem; rw [hmem]; simp
      · exact (Set.disjoint_left.1 hQR (hQi i hiQ) (hRi j hjR)).elim
      · exact (Set.disjoint_left.1 (hK_H hij.symm) hjK hvi').elim
    · rcases hvj with ((hjP | hjQ) | hjR) | hjK
      · exact (Set.disjoint_left.1 hPR (hPi j hjP) (hRi i hiR)).elim
      · exact (Set.disjoint_left.1 hQR (hQi j hjQ) (hRi i hiR)).elim
      · have hmem : v ∈ (R i).toSubgraph.verts ∩ (R j).toSubgraph.verts := ⟨hiR, hjR⟩
        rw [hR_inter hij] at hmem; rw [hmem]; simp
      · exact (Set.disjoint_left.1 (hK_H hij.symm) hjK hvi').elim
    · exact (Set.disjoint_left.1 (hK_H hij) hiK hvj').elim
  · dsimp only; rw [Set.disjoint_left]; intro e hei hej
    have hdiff {W₁ W₂ : (dualCubeGraph n).Subgraph} {C₁ C₂ : Set (DualCubeVertex n)}
        (hdisj : Disjoint C₁ C₂) (h1 : ∀ v ∈ e, e ∈ W₁.edgeSet → v ∈ C₁)
        (h2 : ∀ v ∈ e, e ∈ W₂.edgeSet → v ∈ C₂) (he1 : e ∈ W₁.edgeSet) (he2 : e ∈ W₂.edgeSet) :
        False := by
      induction e using Sym2.ind with | _ v₁ _ =>
      exact Set.disjoint_left.1 hdisj (h1 v₁ (Sym2.mem_mk_left _ _) he1)
        (h2 v₁ (Sym2.mem_mk_left _ _) he2)
    have hP_sub (a : Fin m) (v : DualCubeVertex n) (hv : v ∈ e)
        (hf : e ∈ (P a).toSubgraph.edgeSet) : v ∈ C_P :=
      hP_verts a v ((P a).mem_verts_toSubgraph.1 ((P a).toSubgraph.mem_verts_of_mem_edge hf hv))
    have hQ_sub (a : Fin m) (v : DualCubeVertex n) (hv : v ∈ e)
        (hf : e ∈ (Q a).toSubgraph.edgeSet) : v ∈ C_Q :=
      hQ_verts a v ((Q a).mem_verts_toSubgraph.1 ((Q a).toSubgraph.mem_verts_of_mem_edge hf hv))
    have hR_sub (a : Fin m) (v : DualCubeVertex n) (hv : v ∈ e)
        (hf : e ∈ (R a).toSubgraph.edgeSet) : v ∈ C_R :=
      hR_verts a v ((R a).mem_verts_toSubgraph.1 ((R a).toSubgraph.mem_verts_of_mem_edge hf hv))
    rcases bridgeSubgraph_edge_in_PQR (hK_H hij) (hu_out i) (hz_out i) (hw_out i) hei hej with
        hiP | hiQ | hiR <;>
      rcases bridgeSubgraph_edge_in_PQR (hK_H hij.symm) (hu_out j) (hz_out j) (hw_out j) hej hei
        with hjP | hjQ | hjR
    · exact Set.disjoint_left.1 (hP_edge hij) hiP hjP
    · exact hdiff hPQ (hP_sub i) (hQ_sub j) hiP hjQ
    · exact hdiff hPR (hP_sub i) (hR_sub j) hiP hjR
    · exact hdiff hPQ (hP_sub j) (hQ_sub i) hjP hiQ
    · exact Set.disjoint_left.1 (disjoint_edgeSet_of_inter_verts_subsingleton
        (by rw [hQ_inter hij]; exact Set.subsingleton_singleton)) hiQ hjQ
    · exact hdiff hQR (hQ_sub i) (hR_sub j) hiQ hjR
    · exact hdiff hPR (hP_sub j) (hR_sub i) hjP hiR
    · exact hdiff hQR (hQ_sub j) (hR_sub i) hjQ hiR
    · exact Set.disjoint_left.1 (disjoint_edgeSet_of_inter_verts_subsingleton
        (by rw [hR_inter hij]; exact Set.subsingleton_singleton)) hiR hjR

private lemma steiner_of_disjoint_cluster_bridges {n m : ℕ} {x y z w : DualCubeVertex n}
    {S : Set (DualCubeVertex n)} (hS_eq : S = {x, y, z, w})
    {C_P C_Q C_R : Set (DualCubeVertex n)}
    (hPQ : Disjoint C_P C_Q) (hPR : Disjoint C_P C_R) (hQR : Disjoint C_Q C_R)
    (K : Fin m → Set (DualCubeVertex n))
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (hKP : ∀ i, Disjoint (K i) C_P) (hKQ : ∀ i, Disjoint (K i) C_Q)
    (hKR : ∀ i, Disjoint (K i) C_R) (hK_conn : ∀ i, (clusterBlock n (K i)).Connected)
    {P : Fin m → (dualCubeGraph n).Walk x y}
    (hP_verts : ∀ i v, v ∈ (P i).support → v ∈ C_P)
    (hP_inter : Pairwise fun i j ↦ (P i).toSubgraph.verts ∩ (P j).toSubgraph.verts = {x, y})
    (hP_edge : Pairwise fun i j ↦ Disjoint (P i).toSubgraph.edgeSet (P j).toSubgraph.edgeSet)
    {u : Fin m → DualCubeVertex n} (hu_mem : ∀ i, u i ∈ (P i).support)
    (hu_out : ∀ i, dualCubeOutside (u i) ∈ K i)
    {zVec : Fin m → DualCubeVertex n} (hz_out : ∀ i, dualCubeOutside (zVec i) ∈ K i)
    (Q : ∀ i, (dualCubeGraph n).Walk z (zVec i))
    (hQ_verts : ∀ i v, v ∈ (Q i).support → v ∈ C_Q)
    (hQ_inter : Pairwise fun i j ↦ (Q i).toSubgraph.verts ∩ (Q j).toSubgraph.verts = {z})
    {wVec : Fin m → DualCubeVertex n} (hw_out : ∀ i, dualCubeOutside (wVec i) ∈ K i)
    (R : ∀ i, (dualCubeGraph n).Walk w (wVec i))
    (hR_verts : ∀ i v, v ∈ (R i).support → v ∈ C_R)
    (hR_inter : Pairwise fun i j ↦ (R i).toSubgraph.verts ∩ (R j).toSubgraph.verts = {w}) :
    ∃ T : Fin m → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨hconn, hS, hinter, hedge⟩ := bridgeSubgraph_family_spec hPQ hPR hQR K hK_disj hKP hKQ
    hKR hK_conn hP_verts hP_inter hP_edge hu_mem hu_out hz_out Q hQ_verts hQ_inter hw_out R
    hR_verts hR_inter
  exact exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs
    hconn (fun i ↦ hS_eq ▸ hS i) (fun _ _ hij v hv ↦ hS_eq ▸ hinter hij hv) hedge

end SubgraphHelpers

/-! ### 2. Cases 1 and 2 of Three-Cluster Steiner Families -/

section CasesOneTwo

private lemma three_clusters_case1 {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {S : Set (DualCubeVertex n)} (hS_eq : S = {x, y, z, w}) (hxy : x ≠ y)
    {t₁ t₂ t₃ : Fin (n - 1) → Bool} (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n false t₂) (hw : w ∈ dualCubeCluster n false t₃) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨P, hPinj, hPpath, hPmem, hPdisj, hPinter, hPedge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega) false t₁ hx hy hxy
  obtain ⟨u, hu_inj, hu_mem⟩ := exists_distinct_mem_support_of_paths hxy hPinj hPpath hPdisj
  let r := fun i ↦ dualCubeTag (dualCubeOutside (u i))
  have hr_inj := outsideTag_inj_of_mem_cluster hu_inj (fun i ↦ hPmem i _ (hu_mem i))
  obtain ⟨zVec, hz_inj, hz_mem, hz_out⟩ :=
    exists_cluster_vertices_outside_matching n false t₂ r hr_inj
  obtain ⟨wVec, hw_inj, hw_mem, hw_out⟩ :=
    exists_cluster_vertices_outside_matching n false t₃ r hr_inj
  obtain ⟨Q, _, hQmem, _, hQinter, _⟩ :=
    exists_fan_in_cluster_indexed (by omega) false t₂ hz le_rfl hz_inj hz_mem
  obtain ⟨R, _, hRmem, _, hRinter, _⟩ :=
    exists_fan_in_cluster_indexed (by omega) false t₃ hw le_rfl hw_inj hw_mem
  exact steiner_of_disjoint_cluster_bridges hS_eq (disj_tag ht₁₂) (disj_tag ht₁₃) (disj_tag ht₂₃)
    (fun i ↦ dualCubeCluster n true (r i)) (fun i j hij ↦ disj_tag (hr_inj.ne hij))
    (fun _ ↦ disj_10 _ _) (fun _ ↦ disj_10 _ _) (fun _ ↦ disj_10 _ _)
    (fun i ↦ clusterBlock_dualCubeCluster_connected n true (r i))
    hPmem hPinter hPedge hu_mem
    (fun i ↦ dualCubeOutside_mem_cluster_of_tag (hPmem i _ (hu_mem i)))
    hz_out Q hQmem hQinter hw_out R hRmem hRinter

private lemma three_clusters_case2 {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {S : Set (DualCubeVertex n)} (hS_eq : S = {x, y, z, w}) (hxy : x ≠ y)
    {t₁ t₂ t₃ : Fin (n - 1) → Bool} (ht₁₂ : t₁ ≠ t₂)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n false t₂) (hw : w ∈ dualCubeCluster n true t₃) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨P, hPinj, hPpath, hPmem, hPdisj, hPinter, hPedge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega) false t₁ hx hy hxy
  let Bad : Finset (DualCubeVertex n) := {dualCubeClusterOutsideMatch n false t₁ t₃}
  obtain ⟨u, hu_inj, hu_mem, hu_not⟩ := exists_distinct_mem_support_notMem_one
    (isBipartite_dualCubeGraph n) hxy hPinj hPpath hPdisj Bad (by simp [Bad])
  let r := fun i ↦ dualCubeTag (dualCubeOutside (u i))
  have hr_inj := outsideTag_inj_of_mem_cluster hu_inj (fun i ↦ hPmem i _ (hu_mem i))
  have hr_ne (i : Fin (n - 1)) : r i ≠ t₃ := fun heq ↦ hu_not i <| by
    rw [Finset.mem_singleton]
    exact eq_dualCubeClusterOutsideMatch_of_tag (hPmem i _ (hu_mem i)) heq
  obtain ⟨zVec, hz_inj, hz_mem, hz_out⟩ :=
    exists_cluster_vertices_outside_matching n false t₂ r hr_inj
  have hcard : ({t₁, t₂} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    have h2 : ({t₁, t₂} : Finset (Fin (n - 1) → Bool)).card ≤ 2 := Finset.card_le_two
    have hpow := add_two_le_two_pow_sub_one hn; omega
  obtain ⟨wVec, hw_inj, hw_mem, hs_avoid, hs_inj⟩ :=
    exists_cluster_vertices_avoiding_tags n true t₃ {t₁, t₂} hcard
  let s := fun i ↦ dualCubeTag (dualCubeOutside (wVec i))
  have hs_ne1 (i : Fin (n - 1)) : s i ≠ t₁ := fun h ↦ by have hm := hs_avoid i; simp [s, h] at hm
  have hs_ne2 (i : Fin (n - 1)) : s i ≠ t₂ := fun h ↦ by have hm := hs_avoid i; simp [s, h] at hm
  obtain ⟨Q, _, hQmem, _, hQinter, _⟩ :=
    exists_fan_in_cluster_indexed (by omega) false t₂ hz le_rfl hz_inj hz_mem
  obtain ⟨R, _, hRmem, _, hRinter, _⟩ :=
    exists_fan_in_cluster_indexed (by omega) true t₃ hw le_rfl hw_inj hw_mem
  let K (i : Fin (n - 1)) : Set (DualCubeVertex n) :=
    dualCubeCluster n false (s i) ∪ dualCubeCluster n true (r i)
  exact steiner_of_disjoint_cluster_bridges hS_eq (disj_tag ht₁₂) (disj_01 _ _) (disj_01 _ _) K
    (fun i j hij ↦ disj_two_clusters_bool (hs_inj.ne hij) (hr_inj.ne hij))
    (fun i ↦ Disjoint.union_left (disj_tag (hs_ne1 i)) (disj_10 _ _))
    (fun i ↦ Disjoint.union_left (disj_tag (hs_ne2 i)) (disj_10 _ _))
    (fun i ↦ Disjoint.union_left (disj_01 _ _) (disj_tag (hr_ne i)))
    (fun i ↦ clusterBlock_one_one_connected n (s i) (r i))
    hPmem hPinter hPedge hu_mem
    (fun i ↦ Or.inr (dualCubeOutside_mem_cluster_of_tag (hPmem i _ (hu_mem i))))
    (fun i ↦ Or.inr (hz_out i)) Q hQmem hQinter
    (fun i ↦ Or.inl (dualCubeOutside_mem_cluster_of_tag (hw_mem i))) R hRmem hRinter

end CasesOneTwo

/-! ### 3. Case 3 of Three-Cluster Steiner Families -/

section CaseThree

private lemma three_clusters_case3_subcase2_ordered {n : ℕ} (hn : 4 ≤ n)
    {x y z w : DualCubeVertex n} {S : Set (DualCubeVertex n)}
    (hS_eq : S = {x, y, z, w}) (hxy : x ≠ y)
    {t₁ t₂ t₃ : Fin (n - 1) → Bool} (ht₂₃ : t₂ ≠ t₃)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n true t₂) (hw : w ∈ dualCubeCluster n true t₃)
    (P : Fin (n - 1) → (dualCubeGraph n).Walk x y)
    (hPmem : ∀ i v, v ∈ (P i).support → v ∈ dualCubeCluster n false t₁)
    (hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hPedge : Pairwise fun i j ↦ Disjoint (P i).toSubgraph.edgeSet (P j).toSubgraph.edgeSet)
    (j : Fin (n - 1)) (hj1 : (P j).length = 1)
    (havoid : ∀ i ≠ j, ∃ v ∈ (P i).support, v ≠ x ∧ v ≠ y)
    (hx_out : dualCubeOutside x ∈ dualCubeCluster n true t₂)
    (hy_out : dualCubeOutside y ∈ dualCubeCluster n true t₃) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  have hadj_xy : (dualCubeGraph n).Adj x y := adj_of_walk_length_eq_one hj1
  have hsxy_mem : s(x, y) ∈ (P j).toSubgraph.edgeSet := mem_edgeSet_of_walk_length_eq_one hj1
  obtain ⟨zKeep, _, hzKeep_inj, hzKeep_mem, hzKeep_adj, hsz_ne, hsz_inj, -⟩ :=
    exists_cluster_neighbors_avoiding_one_tag (by omega) true t₂ t₁ hz
  obtain ⟨wKeep, _, hwKeep_inj, hwKeep_mem, hwKeep_adj, hsw_ne, hsw_inj, -⟩ :=
    exists_cluster_neighbors_avoiding_one_tag (by omega) true t₃ t₁ hw
  let sz (k : Fin (n - 2)) := dualCubeTag (dualCubeOutside (zKeep k))
  let sw (k : Fin (n - 2)) := dualCubeTag (dualCubeOutside (wKeep k))
  obtain ⟨σ, hσ⟩ := exists_equiv_matching_images hsz_inj hsw_inj
  let w' (k : Fin (n - 2)) := wKeep (σ k)
  let sw' (k : Fin (n - 2)) := sw (σ k)
  have hw'_inj : Function.Injective w' := hwKeep_inj.comp σ.injective
  have hw'_mem (k : Fin (n - 2)) : w' k ∈ dualCubeCluster n true t₃ := hwKeep_mem (σ k)
  have hw'_adj (k : Fin (n - 2)) : (dualCubeGraph n).Adj w (w' k) := hwKeep_adj (σ k)
  have hsw'_ne (k : Fin (n - 2)) : sw' k ≠ t₁ := hsw_ne (σ k)
  have hsw'_inj : Function.Injective sw' := hsw_inj.comp σ.injective
  let Z : Finset (DualCubeVertex n) := Finset.univ.image zKeep
  let W : Finset (DualCubeVertex n) := Finset.univ.image wKeep
  have hZ_card : Z.card < n - 1 :=
    (Finset.card_image_le.trans_eq (Finset.card_fin _)).trans_lt (by omega)
  have hW_card : W.card < n - 1 :=
    (Finset.card_image_le.trans_eq (Finset.card_fin _)).trans_lt (by omega)
  have notMem_img (f : Fin (n - 2) → DualCubeVertex n) (a : DualCubeVertex n)
      (hne : ∀ k, f k ≠ a) : a ∉ ((Finset.univ.image f : Finset (DualCubeVertex n)) :
        Set (DualCubeVertex n)) := by
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨k, hk⟩; exact hne k hk
  have hz_notZ : z ∉ (Z : Set (DualCubeVertex n)) :=
    notMem_img zKeep z fun k hk ↦ (hzKeep_adj k).ne hk.symm
  have hw_notW : w ∉ (W : Set (DualCubeVertex n)) :=
    notMem_img wKeep w fun k hk ↦ (hwKeep_adj k).ne hk.symm
  have hx_out_notZ : dualCubeOutside x ∉ (Z : Set (DualCubeVertex n)) :=
    notMem_img zKeep _ fun k hk ↦ hsz_ne k <| by
      simpa [sz, (mem_dualCubeCluster.1 hx).2] using
        congrArg (fun a ↦ dualCubeTag (dualCubeOutside a)) hk
  have hy_out_notW : dualCubeOutside y ∉ (W : Set (DualCubeVertex n)) :=
    notMem_img wKeep _ fun k hk ↦ hsw_ne k <| by
      simpa [sw, (mem_dualCubeCluster.1 hy).2] using
        congrArg (fun a ↦ dualCubeTag (dualCubeOutside a)) hk
  have hm : (n - 2) + 1 = n - 1 := by omega
  let idx (k : Fin (n - 2)) : Fin (n - 1) := Fin.cast hm ((j.cast hm.symm).succAbove k)
  have hidx_inj : Function.Injective idx :=
    (Fin.cast_injective hm).comp Fin.succAbove_right_injective
  have hidx_ne (k : Fin (n - 2)) : idx k ≠ j := fun h ↦
    (j.cast hm.symm).succAbove_ne k (Fin.cast_injective hm h)
  let v (k : Fin (n - 2)) : DualCubeVertex n := (havoid (idx k) (hidx_ne k)).choose
  have hv_mem (k : Fin (n - 2)) : v k ∈ (P (idx k)).support :=
    (havoid (idx k) (hidx_ne k)).choose_spec.1
  have hv_x (k : Fin (n - 2)) : v k ≠ x := (havoid (idx k) (hidx_ne k)).choose_spec.2.1
  have hv_y (k : Fin (n - 2)) : v k ≠ y := (havoid (idx k) (hidx_ne k)).choose_spec.2.2
  have hv_inj : Function.Injective v := fun k₁ k₂ heq ↦ by_contra fun hne ↦ by
    rcases (Walk.internallyDisjoint_def.1 (hPdisj (hidx_inj.ne hne))) (v k₁)
        (hv_mem k₁) (heq ▸ hv_mem k₂) with h | h
    · exact hv_x k₁ h
    · exact hv_y k₁ h
  let r (k : Fin (n - 2)) := dualCubeTag (dualCubeOutside (v k))
  have hr_inj := outsideTag_inj_of_mem_cluster hv_inj (fun k ↦ hPmem _ _ (hv_mem k))
  have hr_ne2 (k : Fin (n - 2)) : r k ≠ t₂ := fun heq ↦
    (lem1_outside_ne hx (hPmem _ _ (hv_mem k)) (hv_x k).symm).2
      ((mem_dualCubeCluster.1 hx_out).2.trans heq.symm)
  have hr_ne3 (k : Fin (n - 2)) : r k ≠ t₃ := fun heq ↦
    (lem1_outside_ne hy (hPmem _ _ (hv_mem k)) (hv_y k).symm).2
      ((mem_dualCubeCluster.1 hy_out).2.trans heq.symm)
  let BZ := clusterBlock n (dualCubeCluster n true t₂ \ (Z : Set (DualCubeVertex n)))
  let BW := clusterBlock n (dualCubeCluster n true t₃ \ (W : Set (DualCubeVertex n)))
  let H_special : (dualCubeGraph n).Subgraph :=
    (dualCubeGraph n).subgraphOfAdj hadj_xy ⊔
      (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside x) ⊔
      (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside y) ⊔ BZ ⊔ BW
  let K' (k : Fin (n - 2)) : Set (DualCubeVertex n) :=
    dualCubeCluster n false (sz k) ∪ dualCubeCluster n false (sw' k) ∪
      dualCubeCluster n true (r k)
  let Q' (k : Fin (n - 2)) : (dualCubeGraph n).Walk z (zKeep k) := (hzKeep_adj k).toWalk
  let R' (k : Fin (n - 2)) : (dualCubeGraph n).Walk w (w' k) := (hw'_adj k).toWalk
  let H_other (k : Fin (n - 2)) : (dualCubeGraph n).Subgraph :=
    bridgeSubgraph (P (idx k)) (v k) (zKeep k) (w' k) (Q' k) (R' k) (K' k)
  let H : Option (Fin (n - 2)) → (dualCubeGraph n).Subgraph
    | none => H_special
    | some k => H_other k
  have hH_spec_verts :
      H_special.verts = {x, y} ∪ (dualCubeCluster n true t₂ \ (Z : Set (DualCubeVertex n))) ∪
        (dualCubeCluster n true t₃ \ (W : Set (DualCubeVertex n))) := by
    ext a
    simp only [H_special, BZ, BW, Subgraph.verts_sup, subgraphOfAdj_verts, clusterBlock_verts,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ((((h | rfl | rfl) | rfl | rfl) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr ⟨hx_out, hx_out_notZ⟩)
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inr ⟨hy_out, hy_out_notW⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hv_out_K' (k : Fin (n - 2)) : dualCubeOutside (v k) ∈ K' k :=
    Or.inr (dualCubeOutside_mem_cluster_of_tag (hPmem _ _ (hv_mem k)))
  have hz_out_K' (k : Fin (n - 2)) : dualCubeOutside (zKeep k) ∈ K' k :=
    Or.inl (Or.inl (dualCubeOutside_mem_cluster_of_tag (hzKeep_mem k)))
  have hw_out_K' (k : Fin (n - 2)) : dualCubeOutside (w' k) ∈ K' k :=
    Or.inl (Or.inr (dualCubeOutside_mem_cluster_of_tag (hw'_mem k)))
  have hH_other_verts (k : Fin (n - 2)) :
      (H_other k).verts =
        (P (idx k)).toSubgraph.verts ∪ (Q' k).toSubgraph.verts ∪
          (R' k).toSubgraph.verts ∪ K' k :=
    bridgeSubgraph_verts (hv_mem k) (hv_out_K' k) (hz_out_K' k) (hw_out_K' k)
  have hK'_disj {k₁ k₂ : Fin (n - 2)} (hk : k₁ ≠ k₂) : Disjoint (K' k₁) (K' k₂) :=
    disj_three_clusters (hsz_inj.ne hk) (fun h ↦ hk (hσ k₁ k₂ h))
      (fun h ↦ hk (hσ k₂ k₁ h.symm).symm) (hsw'_inj.ne hk) (hr_inj.ne hk)
  have hK'_not_clusters (k : Fin (n - 2)) :
      Disjoint (K' k) (dualCubeCluster n false t₁) ∧
      Disjoint (K' k) (dualCubeCluster n true t₂) ∧
      Disjoint (K' k) (dualCubeCluster n true t₃) :=
    ⟨Disjoint.union_left (Disjoint.union_left (disj_tag (hsz_ne k)) (disj_tag (hsw'_ne k)))
        (disj_10 _ _),
      Disjoint.union_left (Disjoint.union_left (disj_01 _ _) (disj_01 _ _)) (disj_tag (hr_ne2 k)),
      Disjoint.union_left (Disjoint.union_left (disj_01 _ _) (disj_01 _ _)) (disj_tag (hr_ne3 k))⟩
  have hK'_spec (k : Fin (n - 2)) : Disjoint (K' k) H_special.verts := by
    have ⟨h1, h2, h3⟩ := hK'_not_clusters k
    rw [Set.disjoint_left, hH_spec_verts]; rintro a ha (((rfl | rfl) | h) | h)
    · exact Set.disjoint_left.1 h1 ha hx
    · exact Set.disjoint_left.1 h1 ha hy
    · exact Set.disjoint_left.1 h2 ha h.1
    · exact Set.disjoint_left.1 h3 ha h.1
  have hzKeep_not_spec (k : Fin (n - 2)) : zKeep k ∉ H_special.verts := by
    rw [hH_spec_verts]; rintro (((rfl | rfl) | h) | h)
    · exact false_of_01 hx (hzKeep_mem k)
    · exact false_of_01 hy (hzKeep_mem k)
    · exact h.2 (Finset.mem_image_of_mem zKeep (Finset.mem_univ k))
    · exact false_of_tag ht₂₃ (hzKeep_mem k) h.1
  have hw'_not_spec (k : Fin (n - 2)) : w' k ∉ H_special.verts := by
    rw [hH_spec_verts]; rintro (((rfl | rfl) | h) | h)
    · exact false_of_01 hx (hw'_mem k)
    · exact false_of_01 hy (hw'_mem k)
    · exact false_of_tag ht₂₃ h.1 (hw'_mem k)
    · exact h.2 (Finset.mem_image_of_mem wKeep (Finset.mem_univ (σ k)))
  obtain ⟨hQ_verts, hQ_inter⟩ := adj_toWalk_family_props hz hzKeep_inj hzKeep_mem hzKeep_adj
  obtain ⟨hR_verts, hR_inter⟩ := adj_toWalk_family_props hw hw'_inj hw'_mem hw'_adj
  obtain ⟨hOther_conn, hOther_S, hOther_inter, hOther_edge⟩ := bridgeSubgraph_family_spec
    (disj_01 _ _) (disj_01 _ _) (disj_tag ht₂₃) K' (fun _ _ hk ↦ hK'_disj hk)
    (fun k ↦ (hK'_not_clusters k).1) (fun k ↦ (hK'_not_clusters k).2.1)
    (fun k ↦ (hK'_not_clusters k).2.2)
    (fun k ↦ clusterBlock_two_one_connected n (sz k) (sw' k) (r k))
    (fun k a ha ↦ hPmem (idx k) a ha)
    (fun k₁ k₂ hk ↦ toSubgraph_verts_inter_eq_of_internallyDisjoint (hPdisj (hidx_inj.ne hk)))
    (fun k₁ k₂ hk ↦ hPedge (hidx_inj.ne hk))
    hv_mem hv_out_K' hz_out_K' Q' hQ_verts hQ_inter hw_out_K' R' hR_verts hR_inter
  have hH_conn : ∀ o, (H o).Connected := by
    rintro (_ | k)
    · have c1 := subgraph_connected_sup (Subgraph.subgraphOfAdj_connected hadj_xy)
        (Subgraph.subgraphOfAdj_connected (adj_dualCubeOutside x)) ⟨x, by simp, by simp⟩
      have c2 := subgraph_connected_sup c1
        (Subgraph.subgraphOfAdj_connected (adj_dualCubeOutside y)) ⟨y, Or.inl (by simp), by simp⟩
      have c3 := subgraph_connected_sup c2
        (clusterBlock_dualCubeCluster_sdiff_connected true t₂ Z hZ_card)
        ⟨dualCubeOutside x, Or.inl (Or.inr (by simp)), ⟨hx_out, hx_out_notZ⟩⟩
      exact subgraph_connected_sup c3
        (clusterBlock_dualCubeCluster_sdiff_connected true t₃ W hW_card)
        ⟨dualCubeOutside y, Or.inl (Or.inr (by simp)), ⟨hy_out, hy_out_notW⟩⟩
    · exact hOther_conn k
  have hH_S : ∀ o, S ⊆ (H o).verts := by
    rintro (_ | k)
    · rw [hS_eq, hH_spec_verts]; rintro a (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨hz, hz_notZ⟩)
      · exact Or.inr ⟨hw, hw_notW⟩
    · rw [hS_eq]; exact hOther_S k
  have hspec_other_inter (k : Fin (n - 2)) : H_special.verts ∩ (H_other k).verts ⊆ S := by
    intro a ⟨haS, haO⟩; have haS' := haS
    rw [hH_spec_verts] at haS; rw [hH_other_verts k] at haO; rw [hS_eq]
    rcases haO with (((haP | haQ) | haR) | haK)
    · have haC := hPmem _ _ ((P (idx k)).mem_verts_toSubgraph.1 haP)
      rcases haS with ((rfl | rfl) | hZ) | hW
      · simp
      · simp
      · exact (false_of_01 haC hZ.1).elim
      · exact (false_of_01 haC hW.1).elim
    · have haC := hQ_verts k a ((Q' k).mem_verts_toSubgraph.1 haQ)
      rcases haS with ((rfl | rfl) | hZ) | hW
      · exact (false_of_01 hx haC).elim
      · exact (false_of_01 hy haC).elim
      · exact (by simpa [Q'] using haQ : a = z ∨ a = zKeep k).elim
          (fun h ↦ by simp [h]) (fun h ↦ (hzKeep_not_spec k (h ▸ haS')).elim)
      · exact (false_of_tag ht₂₃ haC hW.1).elim
    · have haC := hR_verts k a ((R' k).mem_verts_toSubgraph.1 haR)
      rcases haS with ((rfl | rfl) | hZ) | hW
      · exact (false_of_01 hx haC).elim
      · exact (false_of_01 hy haC).elim
      · exact (false_of_tag ht₂₃ hZ.1 haC).elim
      · exact (by simpa [R'] using haR : a = w ∨ a = w' k).elim
          (fun h ↦ by simp [h]) (fun h ↦ (hw'_not_spec k (h ▸ haS')).elim)
    · exact (Set.disjoint_left.1 (hK'_spec k) haK haS').elim
  have hH_inter : Pairwise fun o₁ o₂ ↦ (H o₁).verts ∩ (H o₂).verts ⊆ S := by
    rintro (_ | k₁) (_ | k₂) hne
    · exact (hne rfl).elim
    · exact hspec_other_inter k₂
    · rw [Set.inter_comm]; exact hspec_other_inter k₁
    · rw [hS_eq]; exact hOther_inter fun h ↦ hne (congrArg some h)
  have hspec_other_edge (k : Fin (n - 2)) : Disjoint H_special.edgeSet (H_other k).edgeSet := by
    rw [Set.disjoint_left]; intro e heS heO
    rcases bridgeSubgraph_edge_in_PQR (hK'_spec k) (hv_out_K' k) (hz_out_K' k) (hw_out_K' k)
        heO heS with heP | heQ | heR
    · have hsub : ∀ a ∈ e, a = x ∨ a = y := by
        intro a ha; have haS := H_special.mem_verts_of_mem_edge heS ha
        have haP := hPmem _ _ ((P (idx k)).mem_verts_toSubgraph.1
          ((P (idx k)).toSubgraph.mem_verts_of_mem_edge heP ha))
        rw [hH_spec_verts] at haS; rcases haS with ((rfl | rfl) | hZ) | hW
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (false_of_01 haP hZ.1).elim
        · exact (false_of_01 haP hW.1).elim
      exact Set.disjoint_left.1 (hPedge (hidx_ne k)) heP
        ((edge_eq_mk_of_mem_pair heS hsub) ▸ hsxy_mem)
    · have heq : e = s(z, zKeep k) := by simpa [Q'] using heQ
      exact absurd heS (notMem_edgeSet_of_exists_notMem_verts
        ⟨zKeep k, by simp [heq], hzKeep_not_spec k⟩)
    · have heq : e = s(w, w' k) := by simpa [R'] using heR
      exact absurd heS (notMem_edgeSet_of_exists_notMem_verts
        ⟨w' k, by simp [heq], hw'_not_spec k⟩)
  have hH_edge : Pairwise fun o₁ o₂ ↦ Disjoint (H o₁).edgeSet (H o₂).edgeSet := by
    rintro (_ | k₁) (_ | k₂) hne
    · exact (hne rfl).elim
    · exact hspec_other_edge k₂
    · exact (hspec_other_edge k₁).symm
    · exact hOther_edge fun h ↦ hne (congrArg some h)
  obtain ⟨T₀, hT₀⟩ := exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs
    hH_conn hH_S hH_inter hH_edge
  let eFin : Fin (n - 1) ≃ Option (Fin (n - 2)) :=
    (Fintype.equivOfCardEq (by simp only [Fintype.card_option, Fintype.card_fin]; omega)).symm
  exact ⟨T₀ ∘ eFin, hT₀.comp eFin.injective⟩

private lemma three_clusters_case3 {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {S : Set (DualCubeVertex n)} (hS_eq : S = {x, y, z, w}) (hxy : x ≠ y)
    {t₁ t₂ t₃ : Fin (n - 1) → Bool} (ht₂₃ : t₂ ≠ t₃)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n true t₂) (hw : w ∈ dualCubeCluster n true t₃) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨P, hPinj, hPpath, hPmem, hPdisj, hPinter, hPedge⟩ :=
    exists_internallyDisjoint_paths_in_cluster (by omega) false t₁ hx hy hxy
  let m₂ := dualCubeClusterOutsideMatch n false t₁ t₂
  let m₃ := dualCubeClusterOutsideMatch n false t₁ t₃
  let Bad : Finset (DualCubeVertex n) := {m₂, m₃}
  rcases exists_distinct_mem_support_notMem_two (isBipartite_dualCubeGraph n) hxy hPinj hPpath
      hPdisj Bad Finset.card_le_two with
      ⟨j, hj1, hBad_eq, h_avoid⟩ | ⟨u, hu_inj, hu_mem, hu_not⟩
  · have hBad_set : (Bad : Set (DualCubeVertex n)) = {m₂, m₃} := by simp [Bad]
    have hx_mem : x ∈ ({m₂, m₃} : Set (DualCubeVertex n)) := by
      rw [← hBad_set, hBad_eq]; exact Set.mem_insert x {y}
    have hy_mem : y ∈ ({m₂, m₃} : Set (DualCubeVertex n)) := by
      rw [← hBad_set, hBad_eq]; exact Set.mem_insert_of_mem x rfl
    rcases hx_mem with rfl | rfl
    · have hy_eq : y = m₃ := hy_mem.elim (fun h ↦ absurd h hxy.symm) id
      subst hy_eq
      exact three_clusters_case3_subcase2_ordered hn hS_eq hxy ht₂₃ hx hy hz hw P hPmem
        hPdisj hPedge j hj1 (fun i hij ↦ by
          obtain ⟨v, hv, hvx, hvy, -⟩ := h_avoid i hij; exact ⟨v, hv, hvx, hvy⟩)
        (by simpa [m₂] using dualCubeOutside_dualCubeClusterOutsideMatch_mem n false t₁ t₂)
        (by simpa [m₃] using dualCubeOutside_dualCubeClusterOutsideMatch_mem n false t₁ t₃)
    · have hy_eq : y = m₂ := hy_mem.elim id (fun h ↦ absurd h hxy.symm)
      subst hy_eq
      have hS_swap : S = {m₃, m₂, w, z} := by
        rw [hS_eq]; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact three_clusters_case3_subcase2_ordered hn hS_swap hxy ht₂₃.symm hx hy hw hz P hPmem
        hPdisj hPedge j hj1 (fun i hij ↦ by
          obtain ⟨v, hv, hvx, hvy, -⟩ := h_avoid i hij; exact ⟨v, hv, hvx, hvy⟩)
        (by simpa [m₃] using dualCubeOutside_dualCubeClusterOutsideMatch_mem n false t₁ t₃)
        (by simpa [m₂] using dualCubeOutside_dualCubeClusterOutsideMatch_mem n false t₁ t₂)
  · let r := fun i ↦ dualCubeTag (dualCubeOutside (u i))
    have hr_inj := outsideTag_inj_of_mem_cluster hu_inj (fun i ↦ hPmem i _ (hu_mem i))
    have hr_ne2 (i : Fin (n - 1)) : r i ≠ t₂ := fun heq ↦ hu_not i <| by
      rw [eq_dualCubeClusterOutsideMatch_of_tag (hPmem i _ (hu_mem i)) heq]
      exact Finset.mem_insert_self m₂ {m₃}
    have hr_ne3 (i : Fin (n - 1)) : r i ≠ t₃ := fun heq ↦ hu_not i <| by
      rw [eq_dualCubeClusterOutsideMatch_of_tag (hPmem i _ (hu_mem i)) heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self m₃)
    have hcard : ({t₁} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
      have hpow := add_two_le_two_pow_sub_one hn; simp only [Finset.card_singleton]; omega
    obtain ⟨c, hc_inj, hc_avoid⟩ := exists_tags_avoiding {t₁} hcard
    have hc_ne1 (i : Fin (n - 1)) : c i ≠ t₁ := fun h ↦ hc_avoid i (by simp [h])
    obtain ⟨zVec, hz_inj, hz_mem, hz_out⟩ :=
      exists_cluster_vertices_outside_matching n true t₂ c hc_inj
    obtain ⟨wVec, hw_inj, hw_mem, hw_out⟩ :=
      exists_cluster_vertices_outside_matching n true t₃ c hc_inj
    obtain ⟨Q, _, hQmem, _, hQinter, _⟩ :=
      exists_fan_in_cluster_indexed (by omega) true t₂ hz le_rfl hz_inj hz_mem
    obtain ⟨R, _, hRmem, _, hRinter, _⟩ :=
      exists_fan_in_cluster_indexed (by omega) true t₃ hw le_rfl hw_inj hw_mem
    let K (i : Fin (n - 1)) : Set (DualCubeVertex n) :=
      dualCubeCluster n false (c i) ∪ dualCubeCluster n true (r i)
    exact steiner_of_disjoint_cluster_bridges hS_eq (disj_01 _ _) (disj_01 _ _) (disj_tag ht₂₃) K
      (fun i j hij ↦ disj_two_clusters_bool (hc_inj.ne hij) (hr_inj.ne hij))
      (fun i ↦ Disjoint.union_left (disj_tag (hc_ne1 i)) (disj_10 _ _))
      (fun i ↦ Disjoint.union_left (disj_01 _ _) (disj_tag (hr_ne2 i)))
      (fun i ↦ Disjoint.union_left (disj_01 _ _) (disj_tag (hr_ne3 i)))
      (fun i ↦ clusterBlock_one_one_connected n (c i) (r i))
      hPmem hPinter hPedge hu_mem
      (fun i ↦ Or.inr (dualCubeOutside_mem_cluster_of_tag (hPmem i _ (hu_mem i))))
      (fun i ↦ Or.inl (hz_out i)) Q hQmem hQinter
      (fun i ↦ Or.inl (hw_out i)) R hRmem hRinter

end CaseThree

/-! ### 4. Main Three-Cluster Steiner Family Theorem -/

section MainTheorem

private lemma three_clusters_class0_pair {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {S : Set (DualCubeVertex n)} (hS_eq : S = {x, y, z, w}) (hxy : x ≠ y)
    {b₂ b₃ : Bool} {t₁ t₂ t₃ : Fin (n - 1) → Bool}
    (hc₁₂ : (false, t₁) ≠ (b₂, t₂)) (hc₁₃ : (false, t₁) ≠ (b₃, t₃))
    (hc₂₃ : (b₂, t₂) ≠ (b₃, t₃))
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₁)
    (hz : z ∈ dualCubeCluster n b₂ t₂) (hw : w ∈ dualCubeCluster n b₃ t₃) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  cases b₂ <;> cases b₃
  · exact three_clusters_case1 hn hS_eq hxy
      (fun h ↦ hc₁₂ (congrArg (false, ·) h)) (fun h ↦ hc₁₃ (congrArg (false, ·) h))
      (fun h ↦ hc₂₃ (congrArg (false, ·) h)) hx hy hz hw
  · exact three_clusters_case2 hn hS_eq hxy (fun h ↦ hc₁₂ (congrArg (false, ·) h)) hx hy hz hw
  · have hS_swap : S = {x, y, w, z} := by
      rw [hS_eq]; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact three_clusters_case2 hn hS_swap hxy (fun h ↦ hc₁₃ (congrArg (false, ·) h)) hx hy hw hz
  · exact three_clusters_case3 hn hS_eq hxy (fun h ↦ hc₂₃ (congrArg (true, ·) h)) hx hy hz hw

private lemma dualCubeClassSwapIso_mem_cluster_iff {n : ℕ} {cls : Bool}
    {tag : Fin (n - 1) → Bool} {v : DualCubeVertex n} :
    dualCubeClassSwapIso n v ∈ dualCubeCluster n cls tag ↔ v ∈ dualCubeCluster n (!cls) tag := by
  rw [mem_dualCubeCluster_iff_clusterOf, mem_dualCubeCluster_iff_clusterOf,
    dualCubeClusterOf_dualCubeClassSwapIso, Prod.mk.injEq, Prod.mk.injEq]
  cases (dualCubeClusterOf v).1 <;> cases cls <;> simp

/-- Any set of four distinct vertices belonging to exactly three clusters of `dualCubeGraph n`
(`4 ≤ n`) admits `n - 1` internally disjoint Steiner trees. -/
theorem thm_three_clusters_steiner {n : ℕ} (hn : 4 ≤ n) (S : Set (DualCubeVertex n))
    (hS_card : S.ncard = 4) (hclusters : (dualCubeClusterOf '' S).ncard = 3) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  classical
  let Sf : Finset (DualCubeVertex n) := (Set.toFinite S).toFinset
  have hSf_coe : (Sf : Set (DualCubeVertex n)) = S := Set.Finite.coe_toFinset _
  have hSf_card : Sf.card = 4 := by rw [← Set.ncard_coe_finset, hSf_coe, hS_card]
  let Cf : Finset (Bool × (Fin (n - 1) → Bool)) := Sf.image dualCubeClusterOf
  have hCf_card : Cf.card = 3 := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, hSf_coe, hclusters]
  have hsum : ∑ c ∈ Cf, (Sf.filter fun v ↦ dualCubeClusterOf v = c).card = Sf.card :=
    (Finset.card_eq_sum_card_fiberwise (fun v hv ↦ Finset.mem_image_of_mem _ hv)).symm
  have hex_ge2 : ∃ c₁ ∈ Cf, 2 ≤ (Sf.filter fun v ↦ dualCubeClusterOf v = c₁).card := by
    by_contra! hlt
    have hle : ∑ c ∈ Cf, (Sf.filter fun v ↦ dualCubeClusterOf v = c).card ≤ ∑ _c ∈ Cf, 1 :=
      Finset.sum_le_sum fun c hc ↦ Nat.lt_succ_iff.1 (hlt c hc)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hCf_card] at hle; omega
  obtain ⟨c₁, hc₁_mem, hc₁_ge2⟩ := hex_ge2
  obtain ⟨x, hxF, y, hyF, hxy⟩ := Finset.one_lt_card.1 (by omega :
    1 < (Sf.filter fun v ↦ dualCubeClusterOf v = c₁).card)
  have hxS : x ∈ Sf := (Finset.mem_filter.1 hxF).1
  have hyS : y ∈ Sf := (Finset.mem_filter.1 hyF).1
  have hcx : dualCubeClusterOf x = c₁ := (Finset.mem_filter.1 hxF).2
  have hcy : dualCubeClusterOf y = c₁ := (Finset.mem_filter.1 hyF).2
  have herase_card : (Cf.erase c₁).card = 2 := by rw [Finset.card_erase_of_mem hc₁_mem, hCf_card]
  obtain ⟨c₂, c₃, hc₂₃, hc_eq⟩ := Finset.card_eq_two.1 herase_card
  have hc₂_er : c₂ ∈ Cf.erase c₁ := hc_eq ▸ Finset.mem_insert_self c₂ {c₃}
  have hc₃_er : c₃ ∈ Cf.erase c₁ := hc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₃)
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ Finset.notMem_erase c₁ Cf (h ▸ hc₂_er)
  have hc₁₃ : c₁ ≠ c₃ := fun h ↦ Finset.notMem_erase c₁ Cf (h ▸ hc₃_er)
  obtain ⟨z, hzS, hcz⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hc₂_er)
  obtain ⟨w, hwS, hcw⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hc₃_er)
  have hxz : x ≠ z := fun h ↦ hc₁₂ (hcx.symm.trans (h ▸ hcz))
  have hxw : x ≠ w := fun h ↦ hc₁₃ (hcx.symm.trans (h ▸ hcw))
  have hyz : y ≠ z := fun h ↦ hc₁₂ (hcy.symm.trans (h ▸ hcz))
  have hyw : y ≠ w := fun h ↦ hc₁₃ (hcy.symm.trans (h ▸ hcw))
  have hzw : z ≠ w := fun h ↦ hc₂₃ (hcz.symm.trans (h ▸ hcw))
  have hfour_card : ({x, y, z, w} : Finset (DualCubeVertex n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
      Finset.card_insert_of_notMem (by simp [hyz, hyw]),
      Finset.card_insert_of_notMem (by simp [hzw]), Finset.card_singleton]
  have hsub : ({x, y, z, w} : Finset (DualCubeVertex n)) ⊆ Sf := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hS_eq : S = {x, y, z, w} := by
    have hSf_eq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hSf_coe, ← hSf_eq]; ext v; simp
  rcases c₁ with ⟨b₁, t₁⟩; rcases c₂ with ⟨b₂, t₂⟩; rcases c₃ with ⟨b₃, t₃⟩
  have hxC : x ∈ dualCubeCluster n b₁ t₁ := mem_dualCubeCluster_iff_clusterOf.2 hcx
  have hyC : y ∈ dualCubeCluster n b₁ t₁ := mem_dualCubeCluster_iff_clusterOf.2 hcy
  have hzC : z ∈ dualCubeCluster n b₂ t₂ := mem_dualCubeCluster_iff_clusterOf.2 hcz
  have hwC : w ∈ dualCubeCluster n b₃ t₃ := mem_dualCubeCluster_iff_clusterOf.2 hcw
  cases b₁
  · exact three_clusters_class0_pair hn hS_eq hxy hc₁₂ hc₁₃ hc₂₃ hxC hyC hzC hwC
  · refine (exists_steinerFamily_iff_dualCubeClassSwap S).1 ?_
    let e := dualCubeClassSwapIso n
    have himg : e '' S = {e x, e y, e z, e w} := by
      rw [hS_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have h12 : (false, t₁) ≠ (!b₂, t₂) := fun h ↦ hc₁₂ <|
      Prod.ext (by cases b₂ <;> simp_all) (Prod.mk.inj h).2
    have h13 : (false, t₁) ≠ (!b₃, t₃) := fun h ↦ hc₁₃ <|
      Prod.ext (by cases b₃ <;> simp_all) (Prod.mk.inj h).2
    have h23 : (!b₂, t₂) ≠ (!b₃, t₃) := fun h ↦ hc₂₃ <|
      Prod.ext (Bool.not_inj_iff.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2
    exact three_clusters_class0_pair hn himg (e.injective.ne hxy) h12 h13 h23
      (dualCubeClassSwapIso_mem_cluster_iff.2 hxC)
      (dualCubeClassSwapIso_mem_cluster_iff.2 hyC)
      (dualCubeClassSwapIso_mem_cluster_iff.2 (by simpa using hzC))
      (dualCubeClassSwapIso_mem_cluster_iff.2 (by simpa using hwC))

end MainTheorem

end Papers.arxiv_1803_10414
