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

import PaperLib.Combinatorics.SimpleGraph.DualCube.FaultTolerance
import Papers.arxiv_1803_10414.ClustersFour
import Papers.arxiv_1803_10414.ClustersThree
import Papers.arxiv_1803_10414.ClustersTwo
import Papers.arxiv_1803_10414.Prelims

/-!
# Generalized 4-Connectivity, 3-Connectivity, and Component Connectivity of Dual Cubes

Proves the three main theorems of *Two kinds of generalized connectivity of dual cubes*
(`arXiv:1803.10414v1`) inside `Papers.arxiv_1803_10414` under standard Lean axioms:

* `thm1_generalizedConnectivity_dualCube_four`: $\kappa_4(D_n) = n - 1$ for $n \ge 4$.
* `cor1_generalizedConnectivity_dualCube_three`: $\kappa_3(D_n) = n - 1$ for $n \ge 4$.
* `thm2_componentConnectivity_dualCube`:
  $c\kappa_{r+1}(D_n) = rn - \frac{r(r+1)}{2} + 1$ for $n \ge 2$ and $1 \le r \le n - 1$.
* `dualCube_four_main_witness`: concrete non-vacuity and sanity check on $D_4$ simultaneously
  instantiating `thm1_generalizedConnectivity_dualCube_four`,
  `cor1_generalizedConnectivity_dualCube_three`, and `thm2_componentConnectivity_dualCube`.

## Source correspondence

Corresponds to Theorem , Corollary , and Theorem  of
`dualcubes.tex` (`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1803_10414

open SimpleGraph Finset

/-! ### 1. Single-Cluster Steiner Family ( Case 1) -/

section SingleCluster

private lemma exists_four_of_ncard_eq_four {α : Type*} {S : Set α} (hS : S.ncard = 4) :
    ∃ x y z w : α,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ S = {x, y, z, w} := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have h3 : (S \ {x}).ncard = 3 := by rw [Set.ncard_sdiff_singleton_of_mem hx, hS]
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {x}).ncard ≠ 0)
  have h2 : ((S \ {x}) \ {y}).ncard = 2 := by rw [Set.ncard_sdiff_singleton_of_mem hy, h3]
  obtain ⟨z, w, hzw, hzw_eq⟩ := Set.ncard_eq_two.1 h2
  have hz : z ∈ (S \ {x}) \ {y} := hzw_eq ▸ Set.mem_insert z {w}
  have hw : w ∈ (S \ {x}) \ {y} := hzw_eq ▸ Set.mem_insert_of_mem z (Set.mem_singleton w)
  refine ⟨x, y, z, w, Ne.symm hy.2, Ne.symm hz.1.2, Ne.symm hw.1.2, Ne.symm hz.2,
    Ne.symm hw.2, hzw, ?_⟩
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, by
    rintro (rfl | rfl | rfl | rfl) <;> [exact hx; exact hy.1; exact hz.1.1; exact hw.1.1]⟩
  by_cases hvx : v = x
  · exact Or.inl hvx
  · by_cases hvy : v = y
    · exact Or.inr (Or.inl hvy)
    · have hm : v ∈ (S \ {x}) \ {y} := ⟨⟨hv, hvx⟩, hvy⟩
      rw [hzw_eq] at hm
      exact Or.inr (Or.inr hm)

private lemma thm_one_cluster_steiner_class0 {n : ℕ} (hn : 4 ≤ n)
    (tag : Fin (n - 1) → Bool) {S : Set (DualCubeVertex n)} (hS_card : S.ncard = 4)
    (hS_sub : S ⊆ dualCubeCluster n false tag) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  classical
  let C := dualCubeCluster n false tag
  let e := dualCubeClusterIso n false tag
  let Sc : Set ↥C := Subtype.val ⁻¹' S
  have hSc_img : Subtype.val '' Sc = S := by
    ext v
    simp only [Sc, Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hv ↦ ⟨⟨v, hS_sub hv⟩, hv, rfl⟩⟩
  have hSc_card : Sc.ncard = 4 := by
    rw [← Set.ncard_image_of_injective Sc Subtype.val_injective, hSc_img, hS_card]
  have heS_card : (e '' Sc).ncard = 4 := by
    rw [Set.ncard_image_of_injective _ e.injective, hSc_card]
  have hcard_Q : 4 ≤ Nat.card (Fin (n - 1) → Bool) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
    have h6 := add_two_le_two_pow_sub_one hn
    omega
  have hκQ : n - 2 ≤ (hypercubeGraph (n - 1)).localGeneralizedConnectivity (e '' Sc) := by
    have h := lem3_generalizedConnectivity_hypercubeGraph_four (by omega : 2 ≤ n - 1)
    have hle := (hypercubeGraph (n - 1)).generalizedConnectivity_le_localGeneralizedConnectivity
      heS_card
    omega
  have hκC : n - 2 ≤ ((dualCubeGraph n).induce C).localGeneralizedConnectivity Sc := by
    rwa [e.localGeneralizedConnectivity_eq Sc] at hκQ
  obtain ⟨T₀, hT₀⟩ := exists_isInternallyDisjointSteinerFamily_of_le
    (by omega : 2 ≤ Sc.ncard) hκC
  let incl : (dualCubeGraph n).induce C →g dualCubeGraph n := ⟨Subtype.val, id⟩
  let Hsub : Fin (n - 2) → (dualCubeGraph n).Subgraph := fun i ↦ (T₀ i).map incl
  have hHsub_verts (i : Fin (n - 2)) : (Hsub i).verts = Subtype.val '' (T₀ i).verts := rfl
  have hHsub_conn (i : Fin (n - 2)) : (Hsub i).Connected := by
    have hcoe : (Hsub i).coe.Connected := by
      obtain ⟨r, hr⟩ := (hT₀.1 i).connected.nonempty
      refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨⟨r.1, r, hr, rfl⟩⟩⟩
      rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
      obtain ⟨w⟩ := (hT₀.1 i).connected.coe ⟨u, hu⟩ ⟨v, hv⟩
      let g : (T₀ i).coe →g (Hsub i).coe :=
        ⟨fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩, fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩
      exact ⟨w.map g⟩
    exact Subgraph.connected_iff'.2 hcoe
  have hHsub_S (i : Fin (n - 2)) : S ⊆ (Hsub i).verts := by
    rw [hHsub_verts i, ← hSc_img]
    exact Set.image_mono (hT₀.1 i).subset_verts
  have hHsub_C (i : Fin (n - 2)) : (Hsub i).verts ⊆ C := by
    rw [hHsub_verts i]
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  have hHsub_inter : Pairwise fun i j ↦ (Hsub i).verts ∩ (Hsub j).verts ⊆ S := by
    intro i j hij
    rw [hHsub_verts i, hHsub_verts j, ← Set.image_inter Subtype.val_injective,
      (hT₀.2 hij).1, hSc_img]
  have hHsub_edge : Pairwise fun i j ↦ Disjoint (Hsub i).edgeSet (Hsub j).edgeSet := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ed hed₁ hed₂
    simp only [Hsub, Subgraph.edgeSet_map, Set.mem_image] at hed₁ hed₂
    obtain ⟨f₁, hf₁, rfl⟩ := hed₁
    obtain ⟨f₂, hf₂, hfeq⟩ := hed₂
    have hf12 : f₁ = f₂ := Sym2.map.injective Subtype.val_injective hfeq.symm
    exact Set.disjoint_left.1 (hT₀.2 hij).2 hf₁ (hf12 ▸ hf₂)
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hS_eq⟩ := exists_four_of_ncard_eq_four hS_card
  have hxC : x ∈ C := hS_sub (hS_eq ▸ by simp)
  have hyC : y ∈ C := hS_sub (hS_eq ▸ by simp)
  have hzC : z ∈ C := hS_sub (hS_eq ▸ by simp)
  have hwC : w ∈ C := hS_sub (hS_eq ▸ by simp)
  let K : Set (DualCubeVertex n) :=
    ((⋃ i ∈ ({tag} : Finset (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
      (⋃ j ∈ (∅ : Finset (Fin (n - 1) → Bool)), dualCubeCluster n true j))ᶜ
  have hK_eq : K = Cᶜ := by simp [K, C]
  have hK_conn : (clusterBlock n K).Connected := by
    refine clusterBlock_compl_biUnion_dualCubeCluster_connected {tag} ∅ ?_ ?_
    · have h6 := add_two_le_two_pow_sub_one hn
      simp only [Finset.card_singleton]; omega
    · simp only [Finset.card_empty]; exact Nat.two_pow_pos _
  have hout_K {v : DualCubeVertex n} (hv : v ∈ C) : dualCubeOutside v ∈ K := by
    rw [hK_eq, Set.mem_compl_iff]
    intro hmem
    have hb1 := (mem_dualCubeCluster.1 hv).1
    have hb2 := (mem_dualCubeCluster.1 hmem).1
    simp [hb1] at hb2
  let ex (v : DualCubeVertex n) : (dualCubeGraph n).Subgraph :=
    (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside v)
  let Hlast : (dualCubeGraph n).Subgraph :=
    clusterBlock n K ⊔ ex x ⊔ ex y ⊔ ex z ⊔ ex w
  have hHlast_verts : Hlast.verts = K ∪ S := by
    rw [hS_eq]
    ext v
    simp only [Hlast, ex, Subgraph.verts_sup, clusterBlock_verts, subgraphOfAdj_verts,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((((hvK | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl)
      · exact Or.inl hvK
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (hout_K hxC)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (hout_K hyC)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (hout_K hzC)
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (hout_K hwC)
    · rintro (hvK | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Or.inl (Or.inl hvK)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
  have hHlast_conn : Hlast.Connected := by
    have h1 : (clusterBlock n K ⊔ ex x).Connected :=
      subgraph_connected_sup hK_conn (Subgraph.subgraphOfAdj_connected _)
        ⟨dualCubeOutside x, hout_K hxC, by simp [ex]⟩
    have h2 : (clusterBlock n K ⊔ ex x ⊔ ex y).Connected :=
      subgraph_connected_sup h1 (Subgraph.subgraphOfAdj_connected _)
        ⟨dualCubeOutside y, Or.inl (hout_K hyC), by simp [ex]⟩
    have h3 : (clusterBlock n K ⊔ ex x ⊔ ex y ⊔ ex z).Connected :=
      subgraph_connected_sup h2 (Subgraph.subgraphOfAdj_connected _)
        ⟨dualCubeOutside z, Or.inl (Or.inl (hout_K hzC)), by simp [ex]⟩
    exact subgraph_connected_sup h3 (Subgraph.subgraphOfAdj_connected _)
      ⟨dualCubeOutside w, Or.inl (Or.inl (Or.inl (hout_K hwC))), by simp [ex]⟩
  have hHlast_S : S ⊆ Hlast.verts := by rw [hHlast_verts]; exact Set.subset_union_right
  have hdisj_last (i : Fin (n - 2)) :
      (Hsub i).verts ∩ Hlast.verts ⊆ S ∧ Disjoint (Hsub i).edgeSet Hlast.edgeSet := by
    refine ⟨?_, ?_⟩
    · intro v ⟨hvi, hvl⟩
      rw [hHlast_verts] at hvl
      rcases hvl with hvK | hvS
      · rw [hK_eq] at hvK
        exact (hvK (hHsub_C i hvi)).elim
      · exact hvS
    · rw [Set.disjoint_left]
      intro ed hedi hedl
      have hedC (v : DualCubeVertex n) (hv : v ∈ ed) : v ∈ C :=
        hHsub_C i ((Hsub i).mem_verts_of_mem_edge hedi hv)
      simp only [Hlast, ex, Subgraph.edgeSet_sup, Set.mem_union, edgeSet_subgraphOfAdj,
        Set.mem_singleton_iff] at hedl
      rcases hedl with (((hedK | hedx) | hedy) | hedz) | hedw
      · induction ed using Sym2.ind with | _ a b =>
        have haK : a ∈ K := mem_verts_of_mem_edgeSet_clusterBlock hedK (Sym2.mem_mk_left _ _)
        rw [hK_eq] at haK
        exact haK (hedC a (Sym2.mem_mk_left _ _))
      · have h := hedC (dualCubeOutside x) (hedx ▸ Sym2.mem_mk_right _ _)
        exact (hK_eq ▸ hout_K hxC) h
      · have h := hedC (dualCubeOutside y) (hedy ▸ Sym2.mem_mk_right _ _)
        exact (hK_eq ▸ hout_K hyC) h
      · have h := hedC (dualCubeOutside z) (hedz ▸ Sym2.mem_mk_right _ _)
        exact (hK_eq ▸ hout_K hzC) h
      · have h := hedC (dualCubeOutside w) (hedw ▸ Sym2.mem_mk_right _ _)
        exact (hK_eq ▸ hout_K hwC) h
  have hm_eq : (n - 2) + 1 = n - 1 := by omega
  let Hall : Fin ((n - 2) + 1) → (dualCubeGraph n).Subgraph :=
    Fin.lastCases Hlast Hsub
  have hHall_conn (i : Fin ((n - 2) + 1)) : (Hall i).Connected := by
    induction i using Fin.lastCases with
    | last => simpa [Hall] using hHlast_conn
    | cast i₀ => simpa [Hall] using hHsub_conn i₀
  have hHall_S (i : Fin ((n - 2) + 1)) : S ⊆ (Hall i).verts := by
    induction i using Fin.lastCases with
    | last => simpa [Hall] using hHlast_S
    | cast i₀ => simpa [Hall] using hHsub_S i₀
  have hHall_inter : Pairwise fun i j ↦ (Hall i).verts ∩ (Hall j).verts ⊆ S := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j₀ =>
        simp only [Hall, Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [Set.inter_comm]
        exact (hdisj_last j₀).1
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Hall, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (hdisj_last i₀).1
      | cast j₀ =>
        simp only [Hall, Fin.lastCases_castSucc]
        exact hHsub_inter (fun h ↦ hij (congrArg Fin.castSucc h))
  have hHall_edge : Pairwise fun i j ↦ Disjoint (Hall i).edgeSet (Hall j).edgeSet := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j₀ =>
        simp only [Hall, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (hdisj_last j₀).2.symm
    | cast i₀ =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Hall, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (hdisj_last i₀).2
      | cast j₀ =>
        simp only [Hall, Fin.lastCases_castSucc]
        exact hHsub_edge (fun h ↦ hij (congrArg Fin.castSucc h))
  obtain ⟨T', hT'⟩ := exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs
    hHall_conn hHall_S hHall_inter hHall_edge
  refine ⟨fun i ↦ T' (i.cast hm_eq.symm), fun i ↦ hT'.1 _, fun i j hij ↦ hT'.2 ?_⟩
  exact (Fin.cast_injective hm_eq.symm).ne hij

private lemma thm_one_cluster_steiner {n : ℕ} (hn : 4 ≤ n) (S : Set (DualCubeVertex n))
    (hS_card : S.ncard = 4) (hclusters : (dualCubeClusterOf '' S).ncard = 1) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 hclusters
  rcases c with ⟨cls, tag⟩
  have hS_sub : S ⊆ dualCubeCluster n cls tag := fun v hv ↦ by
    have hmem : dualCubeClusterOf v ∈ ({(cls, tag)} : Set _) := hc ▸ Set.mem_image_of_mem _ hv
    exact mem_dualCubeCluster_iff_clusterOf.2 (Set.mem_singleton_iff.1 hmem)
  cases cls
  · exact thm_one_cluster_steiner_class0 hn tag hS_card hS_sub
  · rw [← exists_steinerFamily_iff_dualCubeClassSwap]
    have hS'_card : (dualCubeClassSwapIso n '' S).ncard = 4 := by
      rw [Set.ncard_image_of_injective S (dualCubeClassSwapIso n).injective, hS_card]
    have hS'_sub : dualCubeClassSwapIso n '' S ⊆ dualCubeCluster n false tag := by
      have himg := dualCubeClassSwapIso_image_cluster n true tag
      simpa using (Set.image_mono hS_sub).trans himg.subset
    exact thm_one_cluster_steiner_class0 hn tag hS'_card hS'_sub

end SingleCluster

/-! ### 2. Generalized 4-Connectivity and 3-Connectivity -/

section GeneralizedConnectivity

/-- The generalized 4-connectivity of the $n$-dimensional dual cube $D_n$ is $n - 1$
for $n \ge 4$. -/
theorem thm1_generalizedConnectivity_dualCube_four {n : ℕ} (hn : 4 ≤ n) :
    (dualCubeGraph n).generalizedConnectivity 4 = n - 1 := by
  have hcard_V : 4 ≤ Nat.card (DualCubeVertex n) := by
    rw [Nat.card_eq_fintype_card, card_dualCubeVertex (by omega)]
    have h1 : 7 ≤ 2 * n - 1 := by omega
    have h2 : 2 ^ 7 ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by omega) h1
    omega
  have hub : (dualCubeGraph n).generalizedConnectivity 4 ≤ n - 1 := by
    let v₀ : DualCubeVertex n := (fun _ ↦ false, fun _ ↦ false, false)
    exact lem5_generalizedConnectivity_le_degree_sub_one (adj_dualCubeOutside v₀)
      (degree_dualCubeGraph (by omega) v₀)
      (degree_dualCubeGraph (by omega) (dualCubeOutside v₀))
      (by omega) hcard_V
  have hlb : n - 1 ≤ (dualCubeGraph n).generalizedConnectivity 4 := by
    rw [le_generalizedConnectivity_iff hcard_V]
    intro S hS_card
    have hS2 : 2 ≤ S.ncard := by omega
    rw [le_localGeneralizedConnectivity_iff hS2]
    have hcl_pos : 1 ≤ (dualCubeClusterOf '' S).ncard := by
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨dualCubeClusterOf v, v, hv, rfl⟩
    have hcl_le : (dualCubeClusterOf '' S).ncard ≤ 4 :=
      (Set.ncard_image_le (Set.toFinite S)).trans hS_card.le
    have hcases : (dualCubeClusterOf '' S).ncard = 1 ∨ (dualCubeClusterOf '' S).ncard = 2 ∨
        (dualCubeClusterOf '' S).ncard = 3 ∨ (dualCubeClusterOf '' S).ncard = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · exact thm_one_cluster_steiner hn S hS_card h1
    · exact thm_two_clusters_steiner hn S hS_card h2
    · exact thm_three_clusters_steiner hn S hS_card h3
    · exact thm_four_clusters_steiner hn S hS_card h4
  exact le_antisymm hub hlb

/-- The generalized 3-connectivity of the $n$-dimensional dual cube $D_n$ is $n - 1$
for $n \ge 4$. -/
theorem cor1_generalizedConnectivity_dualCube_three {n : ℕ} (hn : 4 ≤ n) :
    (dualCubeGraph n).generalizedConnectivity 3 = n - 1 := by
  have hcard_V : 4 ≤ Nat.card (DualCubeVertex n) := by
    rw [Nat.card_eq_fintype_card, card_dualCubeVertex (by omega)]
    have h1 : 7 ≤ 2 * n - 1 := by omega
    have h2 : 2 ^ 7 ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by omega) h1
    omega
  exact lem4_generalizedConnectivity_sub_one_of_regular
    (isRegularOfDegree_dualCubeGraph (by omega)) (le_refl 4) hcard_V
    (thm1_generalizedConnectivity_dualCube_four hn)

end GeneralizedConnectivity

/-! ### 3. Component Connectivity of Dual Cubes and Concrete Witness -/

section ComponentConnectivity

private lemma componentCut_ncard_gt_acl {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r)
    (hrn : r ≤ n - 1) {S : Set (DualCubeVertex n)}
    (hcut : (dualCubeGraph n).IsComponentCut (r + 1) S) :
    r * n - r * (r + 1) / 2 + 1 ≤ S.ncard := by
  classical
  by_contra hlt
  have hle : S.ncard ≤ r * n - r * (r + 1) / 2 := by omega
  have hcomp_ge : r + 1 ≤ Nat.card ((dualCubeGraph n).induce Sᶜ).ConnectedComponent := by
    have h := isComponentCut_iff.1 hcut
    rwa [ENat.card_eq_coe_natCard, Nat.cast_le] at h
  rcases (lem10_angjeli_cheng_liptak hn hr1 hrn).1 S hle with hconn | ⟨C, hsmall, _⟩
  · obtain ⟨u₀⟩ := hconn.nonempty
    have hne : Nonempty ((dualCubeGraph n).induce Sᶜ).ConnectedComponent :=
      ⟨((dualCubeGraph n).induce Sᶜ).connectedComponentMk u₀⟩
    have hsub : Subsingleton ((dualCubeGraph n).induce Sᶜ).ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ by
        induction c₁ using ConnectedComponent.ind with | h u =>
        induction c₂ using ConnectedComponent.ind with | h v =>
        exact ConnectedComponent.eq.2 (hconn u v)⟩
    have h1 : Nat.card ((dualCubeGraph n).induce Sᶜ).ConnectedComponent = 1 :=
      @Nat.card_unique _ hne hsub
    omega
  · let Rest : Set ((dualCubeGraph n).induce Sᶜ).ConnectedComponent := {D | D ≠ C}
    let Vrest : Set ↥Sᶜ := {v : ↥Sᶜ | ((dualCubeGraph n).induce Sᶜ).connectedComponentMk v ≠ C}
    have hRest_ncard : Rest.ncard + 1 =
        Nat.card ((dualCubeGraph n).induce Sᶜ).ConnectedComponent := by
      have huniv : Rest ∪ {C} = Set.univ := by
        ext D; simp only [Rest, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Set.mem_univ, iff_true]; exact ne_or_eq D C
      have hdisj : Disjoint Rest {C} := by simp [Rest]
      have hu := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [huniv, Set.ncard_univ, Set.ncard_singleton] at hu
      omega
    have hRest_ge : r ≤ Rest.ncard := by omega
    let pick (D : ((dualCubeGraph n).induce Sᶜ).ConnectedComponent) : ↥Sᶜ := D.exists_rep.choose
    have hpick_eq (D : ((dualCubeGraph n).induce Sᶜ).ConnectedComponent) :
        ((dualCubeGraph n).induce Sᶜ).connectedComponentMk (pick D) = D :=
      D.exists_rep.choose_spec
    have hpick_maps : Set.MapsTo pick Rest Vrest := fun D hD ↦ by
      change ((dualCubeGraph n).induce Sᶜ).connectedComponentMk (pick D) ≠ C
      rw [hpick_eq]; exact hD
    have hpick_inj : Set.InjOn pick Rest := fun D₁ _ D₂ _ heq ↦ by
      rw [← hpick_eq D₁, ← hpick_eq D₂, heq]
    have hRest_le_Vrest : Rest.ncard ≤ Vrest.ncard :=
      Set.ncard_le_ncard_of_injOn pick hpick_maps hpick_inj (Set.toFinite Vrest)
    have : Vrest.ncard ≤ r - 1 := hsmall
    omega

/-- The $(r + 1)$-component connectivity of the $n$-dimensional dual cube $D_n$ is
$rn - r(r + 1) / 2 + 1$ for $n \ge 2$ and $1 \le r \le n - 1$. -/
theorem thm2_componentConnectivity_dualCube {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r)
    (hrn : r ≤ n - 1) :
    (dualCubeGraph n).componentConnectivity (r + 1) = (r * n - r * (r + 1) / 2 + 1 : ℕ) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hr_eq : r = 1 := by omega
    subst hr_eq
    simpa using componentConnectivity_dualCubeGraph_two_two
  · have hn3 : 3 ≤ n := by omega
    refine le_antisymm (componentConnectivity_le_dualCubeGraph hn hr1 hrn) ?_
    rw [le_componentConnectivity_iff]
    intro S hcut
    rw [← (Set.toFinite S).cast_ncard_eq]
    exact_mod_cast componentCut_ncard_gt_acl hn3 hr1 hrn hcut

/-- Concrete non-vacuity sanity check on $D_4$ ($128$ vertices, $4$-regular) simultaneously
verifying $\kappa_4(D_4) = 3$, $\kappa_3(D_4) = 3$, $c\kappa_2(D_4) = 4$, $c\kappa_3(D_4) = 6$,
and $c\kappa_4(D_4) = 7$. -/
theorem dualCube_four_main_witness :
    Fintype.card (DualCubeVertex 4) = 128 ∧
    (dualCubeGraph 4).IsRegularOfDegree 4 ∧
    (dualCubeGraph 4).generalizedConnectivity 4 = 3 ∧
    (dualCubeGraph 4).generalizedConnectivity 3 = 3 ∧
    (dualCubeGraph 4).componentConnectivity 2 = 4 ∧
    (dualCubeGraph 4).componentConnectivity 3 = 6 ∧
    (dualCubeGraph 4).componentConnectivity 4 = 7 := by
  refine ⟨by simp, isRegularOfDegree_dualCubeGraph (by decide),
    thm1_generalizedConnectivity_dualCube_four (le_refl 4),
    cor1_generalizedConnectivity_dualCube_three (le_refl 4), ?_, ?_, ?_⟩
  · simpa using thm2_componentConnectivity_dualCube (n := 4) (r := 1) (by decide) (by decide)
      (by decide)
  · simpa using thm2_componentConnectivity_dualCube (n := 4) (r := 2) (by decide) (by decide)
      (by decide)
  · simpa using thm2_componentConnectivity_dualCube (n := 4) (r := 3) (by decide) (by decide)
      (by decide)

end ComponentConnectivity

end Papers.arxiv_1803_10414
