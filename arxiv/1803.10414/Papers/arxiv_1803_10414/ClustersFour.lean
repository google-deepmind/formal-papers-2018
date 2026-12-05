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

import Mathlib.Tactic.FinCases
import Papers.arxiv_1803_10414.ClusterPaths

/-!
# Four-Cluster Steiner Trees in Dual Cubes

Proves that any four vertices lying in four distinct clusters of `dualCubeGraph n` (`4 ≤ n`) admit
`n - 1` internally disjoint Steiner trees (`thm_four_clusters_steiner`, ).

## Source correspondence

Corresponds to Theorem  of `dualcubes.tex`
(`arXiv:1803.10414v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1803_10414

open SimpleGraph Finset

section ClustersFour

private def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma set_range_vec4 {α : Type*} (x y z w : α) :
    Set.range (vec4 x y z w) = {x, y, z, w} := by
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp [vec4]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma dualCubeOutside_mem_cluster {n : ℕ} {cls : Bool} {tag₁ tag₂ : Fin (n - 1) → Bool}
    {v : DualCubeVertex n} (hv : v ∈ dualCubeCluster n cls tag₁)
    (htag : dualCubeTag (dualCubeOutside v) = tag₂) :
    dualCubeOutside v ∈ dualCubeCluster n (!cls) tag₂ :=
  mem_dualCubeCluster.2 ⟨by simp [(mem_dualCubeCluster.1 hv).1], htag⟩

private lemma subgraph_connected_sup_iSup {V ι : Type*} {G : SimpleGraph V}
    {A : G.Subgraph} (hA : A.Connected) {f : ι → G.Subgraph}
    (hf : ∀ a, (f a).Connected) (hne : ∀ a, (A.verts ∩ (f a).verts).Nonempty) :
    (A ⊔ ⨆ a, f a).Connected := by
  let U : G.Subgraph := A ⊔ ⨆ a, f a
  let hleA : A ≤ U := le_sup_left
  let hlef (a : ι) : f a ≤ U := (le_iSup f a).trans le_sup_right
  let inclA : A.coe →g U.coe := ⟨fun x ↦ ⟨x.1, hleA.1 x.2⟩, fun h ↦ hleA.2 h⟩
  let inclf (a : ι) : (f a).coe →g U.coe :=
    ⟨fun x ↦ ⟨x.1, (hlef a).1 x.2⟩, fun h ↦ (hlef a).2 h⟩
  obtain ⟨r, hr⟩ := hA.nonempty
  have hreach (x : U.verts) : U.coe.Reachable x ⟨r, hleA.1 hr⟩ := by
    rcases x with ⟨x, hx⟩
    have hx' : x ∈ A.verts ∪ ⋃ a, (f a).verts := by
      simpa [U, Subgraph.verts_sup, Subgraph.verts_iSup] using hx
    rcases hx' with hxA | hxf
    · obtain ⟨w⟩ := hA.coe ⟨x, hxA⟩ ⟨r, hr⟩
      exact ⟨w.map inclA⟩
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hxf
      obtain ⟨z, hzA, hzf⟩ := hne a
      obtain ⟨w₁⟩ := (hf a).coe ⟨x, ha⟩ ⟨z, hzf⟩
      obtain ⟨w₂⟩ := hA.coe ⟨z, hzA⟩ ⟨r, hr⟩
      exact ⟨(w₁.map (inclf a)).append (w₂.map inclA)⟩
  exact Subgraph.connected_iff'.2
    ((SimpleGraph.connected_iff U.coe).2
      ⟨fun x y ↦ (hreach x).trans (hreach y).symm, ⟨⟨r, hleA.1 hr⟩⟩⟩)

private lemma clusterBlock_union_dualCubeCluster_connected (n : ℕ)
    (t₀ t₁ : Fin (n - 1) → Bool) :
    (clusterBlock n (dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁)).Connected := by
  have heq :
      (dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁) =
        ((⋃ i ∈ ({t₀} : Set (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
          (⋃ j ∈ ({t₁} : Set (Fin (n - 1) → Bool)), dualCubeCluster n true j)) := by
    simp
  rw [heq]
  exact clusterBlock_biUnion_dualCubeCluster_connected
    (Set.singleton_nonempty t₀) (Set.singleton_nonempty t₁)

private lemma disjoint_clusterUnion_clusterUnion {n : ℕ}
    {s₀ t₀ s₁ t₁ : Fin (n - 1) → Bool} (h₀ : s₀ ≠ t₀) (h₁ : s₁ ≠ t₁) :
    Disjoint (dualCubeCluster n false s₀ ∪ dualCubeCluster n true s₁)
      (dualCubeCluster n false t₀ ∪ dualCubeCluster n true t₁) := by
  refine Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨?_, ?_⟩,
    Set.disjoint_union_right.2 ⟨?_, ?_⟩⟩
  · exact dualCubeCluster_disjoint (Or.inr h₀)
  · exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true)
  · exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true.symm)
  · exact dualCubeCluster_disjoint (Or.inr h₁)

private lemma disjoint_clusterUnion_cluster {n : ℕ} {cls : Bool}
    {s₀ s₁ t : Fin (n - 1) → Bool}
    (h : if cls then s₁ ≠ t else s₀ ≠ t) :
    Disjoint (dualCubeCluster n false s₀ ∪ dualCubeCluster n true s₁)
      (dualCubeCluster n cls t) := by
  cases cls
  · exact Set.disjoint_union_left.2
      ⟨dualCubeCluster_disjoint (Or.inr h),
        dualCubeCluster_disjoint (Or.inl Bool.false_ne_true.symm)⟩
  · exact Set.disjoint_union_left.2
      ⟨dualCubeCluster_disjoint (Or.inl Bool.false_ne_true), dualCubeCluster_disjoint (Or.inr h)⟩

private lemma exists_steinerFamily_four_clusters_bridge {n : ℕ} (hn : 2 ≤ n)
    {v : Fin 4 → DualCubeVertex n} {cls : Fin 4 → Bool}
    {tag : Fin 4 → (Fin (n - 1) → Bool)}
    (hv_mem : ∀ a, v a ∈ dualCubeCluster n (cls a) (tag a))
    (hC_disj : Pairwise fun a b ↦
      Disjoint (dualCubeCluster n (cls a) (tag a)) (dualCubeCluster n (cls b) (tag b)))
    {u : Fin 4 → Fin (n - 1) → DualCubeVertex n}
    (hu_inj : ∀ a, Function.Injective (u a))
    (hu_mem : ∀ a i, u a i ∈ dualCubeCluster n (cls a) (tag a))
    {K : Fin (n - 1) → Set (DualCubeVertex n)}
    (hK_conn : ∀ i, (clusterBlock n (K i)).Connected)
    (hu_out : ∀ a i, dualCubeOutside (u a i) ∈ K i)
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j))
    (hKC_disj : ∀ i a, Disjoint (K i) (dualCubeCluster n (cls a) (tag a))) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily (Set.range v) T := by
  let C (a : Fin 4) : Set (DualCubeVertex n) := dualCubeCluster n (cls a) (tag a)
  have hfan (a : Fin 4) := exists_fan_in_cluster_indexed hn (cls a) (tag a) (hv_mem a) le_rfl
    (hu_inj a) (hu_mem a)
  choose P hP using hfan
  have hP_sub (a : Fin 4) (i : Fin (n - 1)) : (P a i).toSubgraph.verts ⊆ C a :=
    fun w hw ↦ (hP a).2.1 i w ((P a i).mem_verts_toSubgraph.1 hw)
  have hP_verts (a : Fin 4) :
      Pairwise fun i j ↦ (P a i).toSubgraph.verts ∩ (P a j).toSubgraph.verts = {v a} :=
    (hP a).2.2.2.1
  have hP_edge (a : Fin 4) :
      Pairwise fun i j ↦ Disjoint (P a i).toSubgraph.edgeSet (P a j).toSubgraph.edgeSet :=
    (hP a).2.2.2.2
  let E (a : Fin 4) (i : Fin (n - 1)) : (dualCubeGraph n).Subgraph :=
    (dualCubeGraph n).subgraphOfAdj (adj_dualCubeOutside (u a i))
  let B (a : Fin 4) (i : Fin (n - 1)) : (dualCubeGraph n).Subgraph := (P a i).toSubgraph ⊔ E a i
  let H (i : Fin (n - 1)) : (dualCubeGraph n).Subgraph :=
    clusterBlock n (K i) ⊔ ⨆ a : Fin 4, B a i
  have hB_conn (a : Fin 4) (i : Fin (n - 1)) : (B a i).Connected :=
    subgraph_connected_sup (P a i).toSubgraph_connected (Subgraph.subgraphOfAdj_connected _)
      ⟨u a i, (P a i).mem_verts_toSubgraph.2 (P a i).end_mem_support, by simp [E]⟩
  have hH_conn (i : Fin (n - 1)) : (H i).Connected :=
    subgraph_connected_sup_iSup (hK_conn i) (fun a ↦ hB_conn a i) fun a ↦
      ⟨dualCubeOutside (u a i), hu_out a i, Or.inr (by simp [E])⟩
  have hH_verts (i : Fin (n - 1)) :
      (H i).verts = K i ∪ ⋃ a : Fin 4, (P a i).toSubgraph.verts := by
    ext w
    simp only [H, B, E, Subgraph.verts_sup, Subgraph.verts_iSup, clusterBlock_verts,
      subgraphOfAdj_verts, Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (hwK | ⟨a, hwP | rfl | rfl⟩)
      · exact Or.inl hwK
      · exact Or.inr ⟨a, hwP⟩
      · exact Or.inr ⟨a, (P a i).mem_verts_toSubgraph.2 (P a i).end_mem_support⟩
      · exact Or.inl (hu_out a i)
    · rintro (hwK | ⟨a, hwP⟩)
      · exact Or.inl hwK
      · exact Or.inr ⟨a, Or.inl hwP⟩
  have hS (i : Fin (n - 1)) : Set.range v ⊆ (H i).verts := by
    rintro _ ⟨a, rfl⟩
    rw [hH_verts i]
    exact Or.inr (Set.mem_iUnion.2 ⟨a, (P a i).mem_verts_toSubgraph.2 (P a i).start_mem_support⟩)
  have hinter : Pairwise fun i j ↦ (H i).verts ∩ (H j).verts ⊆ Set.range v := by
    intro i j hij w ⟨hwi, hwj⟩
    rw [hH_verts i] at hwi
    rw [hH_verts j] at hwj
    simp only [Set.mem_union, Set.mem_iUnion] at hwi hwj
    rcases hwi with hwKi | ⟨a, hwa⟩ <;> rcases hwj with hwKj | ⟨b, hwb⟩
    · exact absurd hwKj (Set.disjoint_left.1 (hK_disj hij) hwKi)
    · exact absurd (hP_sub b j hwb) (Set.disjoint_left.1 (hKC_disj i b) hwKi)
    · exact absurd (hP_sub a i hwa) (Set.disjoint_left.1 (hKC_disj j a) hwKj)
    · by_cases hab : a = b
      · subst hab
        have hmem : w ∈ (P a i).toSubgraph.verts ∩ (P a j).toSubgraph.verts := ⟨hwa, hwb⟩
        rw [hP_verts a hij] at hmem
        exact ⟨a, hmem.symm⟩
      · exact absurd (hP_sub b j hwb)
          (Set.disjoint_left.1 (hC_disj hab) (hP_sub a i hwa))
  have hH_edge (i : Fin (n - 1)) (e : Sym2 (DualCubeVertex n)) :
      e ∈ (H i).edgeSet ↔
        e ∈ (clusterBlock n (K i)).edgeSet ∨
          ∃ a : Fin 4, e ∈ (P a i).toSubgraph.edgeSet ∨
            e = s(u a i, dualCubeOutside (u a i)) := by
    simp only [H, B, E, Subgraph.edgeSet_sup, Subgraph.edgeSet_iSup, edgeSet_subgraphOfAdj,
      Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff]
  have hedge : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    rw [hH_edge i] at hei
    rw [hH_edge j] at hej
    have hK_not_C {k a} {f : Sym2 (DualCubeVertex n)}
        (hf : f ∈ (clusterBlock n (K k)).edgeSet) {w : DualCubeVertex n} (hw : w ∈ f)
        (hwC : w ∈ C a) : False :=
      Set.disjoint_left.1 (hKC_disj k a) (mem_verts_of_mem_edgeSet_clusterBlock hf hw) hwC
    have hP_not_K {a k l} {f : Sym2 (DualCubeVertex n)}
        (hf : f ∈ (P a k).toSubgraph.edgeSet) {w : DualCubeVertex n} (hw : w ∈ f)
        (hwK : w ∈ K l) : False :=
      Set.disjoint_left.1 (hKC_disj l a) hwK
        (hP_sub a k ((P a k).toSubgraph.mem_verts_of_mem_edge hf hw))
    induction e using Sym2.ind with | _ p q =>
    rcases hei with hiK | ⟨a, hiP | hiE⟩ <;> rcases hej with hjK | ⟨b, hjP | hjE⟩
    · exact Set.disjoint_left.1 (hK_disj hij)
        (mem_verts_of_mem_edgeSet_clusterBlock hiK (Sym2.mem_mk_left _ _))
        (mem_verts_of_mem_edgeSet_clusterBlock hjK (Sym2.mem_mk_left _ _))
    · exact hP_not_K hjP (Sym2.mem_mk_left _ _)
        (mem_verts_of_mem_edgeSet_clusterBlock hiK (Sym2.mem_mk_left _ _))
    · exact hK_not_C hiK (hjE ▸ Sym2.mem_mk_left _ _) (hu_mem b j)
    · exact hP_not_K hiP (Sym2.mem_mk_left _ _)
        (mem_verts_of_mem_edgeSet_clusterBlock hjK (Sym2.mem_mk_left _ _))
    · by_cases hab : a = b
      · subst hab
        exact Set.disjoint_left.1 (hP_edge a hij) hiP hjP
      · exact Set.disjoint_left.1 (hC_disj hab)
          (hP_sub a i ((P a i).toSubgraph.mem_verts_of_mem_edge hiP (Sym2.mem_mk_left _ _)))
          (hP_sub b j ((P b j).toSubgraph.mem_verts_of_mem_edge hjP (Sym2.mem_mk_left _ _)))
    · exact hP_not_K hiP (hjE ▸ Sym2.mem_mk_right _ _) (hu_out b j)
    · exact hK_not_C hjK (hiE ▸ Sym2.mem_mk_left _ _) (hu_mem a i)
    · exact hP_not_K hjP (hiE ▸ Sym2.mem_mk_right _ _) (hu_out a i)
    · rw [hiE, Sym2.eq_iff] at hjE
      rcases hjE with ⟨hu_eq, _⟩ | ⟨hcross, _⟩
      · by_cases hab : a = b
        · subst hab
          exact hij (hu_inj a hu_eq)
        · exact Set.disjoint_left.1 (hC_disj hab) (hu_mem a i) (hu_eq ▸ hu_mem b j)
      · exact Set.disjoint_left.1 (hKC_disj j a) (hcross ▸ hu_out b j) (hu_mem a i)
  exact exists_isInternallyDisjointSteinerFamily_of_connectedSubgraphs hH_conn hS hinter hedge

private lemma four_clusters_case1 {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {t₁ t₂ t₃ t₄ : Fin (n - 1) → Bool}
    (ht : Pairwise fun a b : Fin 4 ↦ vec4 t₁ t₂ t₃ t₄ a ≠ vec4 t₁ t₂ t₃ t₄ b)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₂)
    (hz : z ∈ dualCubeCluster n false t₃) (hw : w ∈ dualCubeCluster n false t₄) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  have h0 : (∅ : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    have := add_two_le_two_pow_sub_one hn
    simp only [Finset.card_empty, zero_add]
    omega
  obtain ⟨xVec, hx_inj, hx_mem, -, hr_inj⟩ :=
    exists_cluster_vertices_avoiding_tags n false t₁ ∅ h0
  let r : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (xVec i))
  obtain ⟨yVec, hy_inj, hy_mem, hy_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₂ r hr_inj
  obtain ⟨zVec, hz_inj, hz_mem, hz_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₃ r hr_inj
  obtain ⟨wVec, hw_inj, hw_mem, hw_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₄ r hr_inj
  rw [← set_range_vec4 x y z w]
  refine exists_steinerFamily_four_clusters_bridge (by omega)
    (v := vec4 x y z w) (cls := fun _ ↦ false) (tag := vec4 t₁ t₂ t₃ t₄)
    (u := vec4 xVec yVec zVec wVec) (K := fun i ↦ dualCubeCluster n true (r i))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; fin_cases a <;> assumption
  · intro a b hab; exact dualCubeCluster_disjoint (Or.inr (ht hab))
  · intro a; fin_cases a <;> assumption
  · intro a i; fin_cases a
    · exact hx_mem i
    · exact hy_mem i
    · exact hz_mem i
    · exact hw_mem i
  · intro i; exact clusterBlock_dualCubeCluster_connected n true (r i)
  · intro a i; fin_cases a
    · exact dualCubeOutside_mem_cluster (hx_mem i) rfl
    · exact dualCubeOutside_mem_cluster (hy_mem i) (hy_tag i)
    · exact dualCubeOutside_mem_cluster (hz_mem i) (hz_tag i)
    · exact dualCubeOutside_mem_cluster (hw_mem i) (hw_tag i)
  · intro i j hij; exact dualCubeCluster_disjoint (Or.inr (hr_inj.ne hij))
  · intro i a; exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true.symm)

private lemma four_clusters_case2 {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {t₁ t₂ t₃ t₄ : Fin (n - 1) → Bool} (ht₁₂ : t₁ ≠ t₂) (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₂)
    (hz : z ∈ dualCubeCluster n false t₃) (hw : w ∈ dualCubeCluster n true t₄) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  have hle : 3 + (n - 1) ≤ 2 ^ (n - 1) := by
    have := add_two_le_two_pow_sub_one hn
    omega
  have hc_bound : ({t₄} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    rw [Finset.card_singleton]; omega
  obtain ⟨c, hc_inj, hc_avoid⟩ := exists_tags_avoiding {t₄} hc_bound
  obtain ⟨xVec, hx_inj, hx_mem, hx_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₁ c hc_inj
  obtain ⟨yVec, hy_inj, hy_mem, hy_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₂ c hc_inj
  obtain ⟨zVec, hz_inj, hz_mem, hz_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₃ c hc_inj
  have hw_bound : ({t₁, t₂, t₃} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    have hcard : ({t₁, t₂, t₃} : Finset (Fin (n - 1) → Bool)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨wVec, hw_inj, hw_mem, hw_avoid, hs_inj⟩ :=
    exists_cluster_vertices_avoiding_tags n true t₄ {t₁, t₂, t₃} hw_bound
  let s : Fin (n - 1) → (Fin (n - 1) → Bool) := fun i ↦ dualCubeTag (dualCubeOutside (wVec i))
  have hc_ne (i : Fin (n - 1)) : c i ≠ t₄ := by simpa using hc_avoid i
  have hs_ne (i : Fin (n - 1)) : s i ≠ t₁ ∧ s i ≠ t₂ ∧ s i ≠ t₃ := by
    simpa [s] using hw_avoid i
  rw [← set_range_vec4 x y z w]
  refine exists_steinerFamily_four_clusters_bridge (by omega)
    (v := vec4 x y z w) (cls := vec4 false false false true) (tag := vec4 t₁ t₂ t₃ t₄)
    (u := vec4 xVec yVec zVec wVec)
    (K := fun i ↦ dualCubeCluster n false (s i) ∪ dualCubeCluster n true (c i))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; fin_cases a <;> assumption
  · intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [vec4] <;>
      first
      | exact (hab rfl).elim
      | exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true)
      | exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true.symm)
      | exact dualCubeCluster_disjoint (Or.inr ht₁₂)
      | exact dualCubeCluster_disjoint (Or.inr ht₁₂.symm)
      | exact dualCubeCluster_disjoint (Or.inr ht₁₃)
      | exact dualCubeCluster_disjoint (Or.inr ht₁₃.symm)
      | exact dualCubeCluster_disjoint (Or.inr ht₂₃)
      | exact dualCubeCluster_disjoint (Or.inr ht₂₃.symm)
  · intro a; fin_cases a <;> assumption
  · intro a i; fin_cases a
    · exact hx_mem i
    · exact hy_mem i
    · exact hz_mem i
    · exact hw_mem i
  · intro i; exact clusterBlock_union_dualCubeCluster_connected n (s i) (c i)
  · intro a i; fin_cases a
    · exact Or.inr (dualCubeOutside_mem_cluster (hx_mem i) (hx_tag i))
    · exact Or.inr (dualCubeOutside_mem_cluster (hy_mem i) (hy_tag i))
    · exact Or.inr (dualCubeOutside_mem_cluster (hz_mem i) (hz_tag i))
    · exact Or.inl (dualCubeOutside_mem_cluster (hw_mem i) rfl)
  · intro i j hij
    exact disjoint_clusterUnion_clusterUnion (hs_inj.ne hij) (hc_inj.ne hij)
  · intro i a; fin_cases a
    · exact disjoint_clusterUnion_cluster (hs_ne i).1
    · exact disjoint_clusterUnion_cluster (hs_ne i).2.1
    · exact disjoint_clusterUnion_cluster (hs_ne i).2.2
    · exact disjoint_clusterUnion_cluster (hc_ne i)

private lemma four_clusters_case3 {n : ℕ} (hn : 4 ≤ n) {x y z w : DualCubeVertex n}
    {t₁ t₂ t₃ t₄ : Fin (n - 1) → Bool} (ht₁₂ : t₁ ≠ t₂) (ht₃₄ : t₃ ≠ t₄)
    (hx : x ∈ dualCubeCluster n false t₁) (hy : y ∈ dualCubeCluster n false t₂)
    (hz : z ∈ dualCubeCluster n true t₃) (hw : w ∈ dualCubeCluster n true t₄) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily {x, y, z, w} T := by
  have hle : 2 + (n - 1) ≤ 2 ^ (n - 1) := by
    have := add_two_le_two_pow_sub_one hn
    omega
  have hc₁_bound : ({t₃, t₄} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    have hcard : ({t₃, t₄} : Finset (Fin (n - 1) → Bool)).card ≤ 2 := Finset.card_le_two
    omega
  have hc₀_bound : ({t₁, t₂} : Finset (Fin (n - 1) → Bool)).card + (n - 1) ≤ 2 ^ (n - 1) := by
    have hcard : ({t₁, t₂} : Finset (Fin (n - 1) → Bool)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨c₁, hc₁_inj, hc₁_avoid⟩ := exists_tags_avoiding {t₃, t₄} hc₁_bound
  obtain ⟨c₀, hc₀_inj, hc₀_avoid⟩ := exists_tags_avoiding {t₁, t₂} hc₀_bound
  obtain ⟨xVec, hx_inj, hx_mem, hx_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₁ c₁ hc₁_inj
  obtain ⟨yVec, hy_inj, hy_mem, hy_tag⟩ :=
    exists_cluster_vertices_matching_tags n false t₂ c₁ hc₁_inj
  obtain ⟨zVec, hz_inj, hz_mem, hz_tag⟩ :=
    exists_cluster_vertices_matching_tags n true t₃ c₀ hc₀_inj
  obtain ⟨wVec, hw_inj, hw_mem, hw_tag⟩ :=
    exists_cluster_vertices_matching_tags n true t₄ c₀ hc₀_inj
  have hc₁_ne (i : Fin (n - 1)) : c₁ i ≠ t₃ ∧ c₁ i ≠ t₄ := by simpa using hc₁_avoid i
  have hc₀_ne (i : Fin (n - 1)) : c₀ i ≠ t₁ ∧ c₀ i ≠ t₂ := by simpa using hc₀_avoid i
  rw [← set_range_vec4 x y z w]
  refine exists_steinerFamily_four_clusters_bridge (by omega)
    (v := vec4 x y z w) (cls := vec4 false false true true) (tag := vec4 t₁ t₂ t₃ t₄)
    (u := vec4 xVec yVec zVec wVec)
    (K := fun i ↦ dualCubeCluster n false (c₀ i) ∪ dualCubeCluster n true (c₁ i))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; fin_cases a <;> assumption
  · intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [vec4] <;>
      first
      | exact (hab rfl).elim
      | exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true)
      | exact dualCubeCluster_disjoint (Or.inl Bool.false_ne_true.symm)
      | exact dualCubeCluster_disjoint (Or.inr ht₁₂)
      | exact dualCubeCluster_disjoint (Or.inr ht₁₂.symm)
      | exact dualCubeCluster_disjoint (Or.inr ht₃₄)
      | exact dualCubeCluster_disjoint (Or.inr ht₃₄.symm)
  · intro a; fin_cases a <;> assumption
  · intro a i; fin_cases a
    · exact hx_mem i
    · exact hy_mem i
    · exact hz_mem i
    · exact hw_mem i
  · intro i; exact clusterBlock_union_dualCubeCluster_connected n (c₀ i) (c₁ i)
  · intro a i; fin_cases a
    · exact Or.inr (dualCubeOutside_mem_cluster (hx_mem i) (hx_tag i))
    · exact Or.inr (dualCubeOutside_mem_cluster (hy_mem i) (hy_tag i))
    · exact Or.inl (dualCubeOutside_mem_cluster (hz_mem i) (hz_tag i))
    · exact Or.inl (dualCubeOutside_mem_cluster (hw_mem i) (hw_tag i))
  · intro i j hij
    exact disjoint_clusterUnion_clusterUnion (hc₀_inj.ne hij) (hc₁_inj.ne hij)
  · intro i a; fin_cases a
    · exact disjoint_clusterUnion_cluster (hc₀_ne i).1
    · exact disjoint_clusterUnion_cluster (hc₀_ne i).2
    · exact disjoint_clusterUnion_cluster (hc₁_ne i).1
    · exact disjoint_clusterUnion_cluster (hc₁_ne i).2

private lemma four_clusters_of_two_le_false {n : ℕ} (hn : 4 ≤ n)
    (S : Set (DualCubeVertex n)) (hS_card : S.ncard = 4)
    (hclusters : (dualCubeClusterOf '' S).ncard = 4)
    (hF2 : 2 ≤ ((Set.toFinite S).toFinset.filter fun v ↦ v.2.2 = false).card) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  classical
  let S₀ : Finset (DualCubeVertex n) := (Set.toFinite S).toFinset
  have hS₀_set : (S₀ : Set (DualCubeVertex n)) = S := Set.Finite.coe_toFinset _
  have hS₀_card : S₀.card = 4 := by
    rw [← Set.ncard_coe_finset, hS₀_set, hS_card]
  have hInj : Set.InjOn dualCubeClusterOf S :=
    (Set.ncard_image_iff (Set.toFinite S)).1 (hclusters.trans hS_card.symm)
  let F : Finset (DualCubeVertex n) := S₀.filter fun v ↦ v.2.2 = false
  let T : Finset (DualCubeVertex n) := S₀.filter fun v ↦ v.2.2 = true
  change 2 ≤ F.card at hF2
  have hFT_disj : Disjoint F T := by
    rw [Finset.disjoint_left]
    intro v hvF hvT
    exact Bool.false_ne_true
      ((Finset.mem_filter.1 hvF).2.symm.trans (Finset.mem_filter.1 hvT).2)
  have hFT_union : F ∪ T = S₀ := by
    ext v
    simp only [F, T, Finset.mem_union, Finset.mem_filter]
    cases v.2.2 <;> simp
  have hFT_card : F.card + T.card = 4 := by
    rw [← Finset.card_union_of_disjoint hFT_disj, hFT_union, hS₀_card]
  have htag_ne {u v : DualCubeVertex n} (huS : u ∈ S) (hvS : v ∈ S) (huv : u ≠ v)
      (hcls : u.2.2 = v.2.2) : dualCubeTag u ≠ dualCubeTag v := by
    intro htag
    apply huv
    exact hInj huS hvS (Prod.ext
      (by rw [dualCubeClusterOf_fst, dualCubeClusterOf_fst]; exact hcls)
      (by rw [dualCubeClusterOf_snd, dualCubeClusterOf_snd]; exact htag))
  have hmem_S {v : DualCubeVertex n} (hv : v ∈ S₀) : v ∈ S := hS₀_set ▸ hv
  have hF_cases : F.card = 4 ∨ F.card = 3 ∨ F.card = 2 := by
    have : F.card ≤ 4 := by omega
    omega
  rcases hF_cases with hF4 | hF3 | hF2'
  · obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hF_eq⟩ := Finset.card_eq_four.1 hF4
    have hFS : F = S₀ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hS_eq : S = {x, y, z, w} := by
      rw [← hS₀_set, ← hFS, hF_eq]
      simp
    have hxF : x ∈ F := hF_eq ▸ by simp
    have hyF : y ∈ F := hF_eq ▸ by simp
    have hzF : z ∈ F := hF_eq ▸ by simp
    have hwF : w ∈ F := hF_eq ▸ by simp
    have hxS : x ∈ S := hmem_S (Finset.filter_subset _ _ hxF)
    have hyS : y ∈ S := hmem_S (Finset.filter_subset _ _ hyF)
    have hzS : z ∈ S := hmem_S (Finset.filter_subset _ _ hzF)
    have hwS : w ∈ S := hmem_S (Finset.filter_subset _ _ hwF)
    have hxf : x.2.2 = false := (Finset.mem_filter.1 hxF).2
    have hyf : y.2.2 = false := (Finset.mem_filter.1 hyF).2
    have hzf : z.2.2 = false := (Finset.mem_filter.1 hzF).2
    have hwf : w.2.2 = false := (Finset.mem_filter.1 hwF).2
    have ht_pw : Pairwise fun a b : Fin 4 ↦
        vec4 (dualCubeTag x) (dualCubeTag y) (dualCubeTag z) (dualCubeTag w) a ≠
          vec4 (dualCubeTag x) (dualCubeTag y) (dualCubeTag z) (dualCubeTag w) b := by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals
        first
        | exact (hab rfl).elim
        | exact htag_ne hxS hyS hxy (hxf.trans hyf.symm)
        | exact htag_ne hyS hxS hxy.symm (hyf.trans hxf.symm)
        | exact htag_ne hxS hzS hxz (hxf.trans hzf.symm)
        | exact htag_ne hzS hxS hxz.symm (hzf.trans hxf.symm)
        | exact htag_ne hxS hwS hxw (hxf.trans hwf.symm)
        | exact htag_ne hwS hxS hxw.symm (hwf.trans hxf.symm)
        | exact htag_ne hyS hzS hyz (hyf.trans hzf.symm)
        | exact htag_ne hzS hyS hyz.symm (hzf.trans hyf.symm)
        | exact htag_ne hyS hwS hyw (hyf.trans hwf.symm)
        | exact htag_ne hwS hyS hyw.symm (hwf.trans hyf.symm)
        | exact htag_ne hzS hwS hzw (hzf.trans hwf.symm)
        | exact htag_ne hwS hzS hzw.symm (hwf.trans hzf.symm)
    rw [hS_eq]
    exact four_clusters_case1 hn ht_pw
      (mem_dualCubeCluster.2 ⟨hxf, rfl⟩) (mem_dualCubeCluster.2 ⟨hyf, rfl⟩)
      (mem_dualCubeCluster.2 ⟨hzf, rfl⟩) (mem_dualCubeCluster.2 ⟨hwf, rfl⟩)
  · have hT1 : T.card = 1 := by omega
    obtain ⟨x, y, z, hxy, hxz, hyz, hF_eq⟩ := Finset.card_eq_three.1 hF3
    obtain ⟨w, hT_eq⟩ := Finset.card_eq_one.1 hT1
    have hS_eq : S = {x, y, z, w} := by
      rw [← hS₀_set, ← hFT_union, hF_eq, hT_eq]
      ext v
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hxF : x ∈ F := hF_eq ▸ by simp
    have hyF : y ∈ F := hF_eq ▸ by simp
    have hzF : z ∈ F := hF_eq ▸ by simp
    have hwT : w ∈ T := hT_eq ▸ by simp
    have hxS : x ∈ S := hmem_S (Finset.filter_subset _ _ hxF)
    have hyS : y ∈ S := hmem_S (Finset.filter_subset _ _ hyF)
    have hzS : z ∈ S := hmem_S (Finset.filter_subset _ _ hzF)
    have hxf : x.2.2 = false := (Finset.mem_filter.1 hxF).2
    have hyf : y.2.2 = false := (Finset.mem_filter.1 hyF).2
    have hzf : z.2.2 = false := (Finset.mem_filter.1 hzF).2
    have hwt : w.2.2 = true := (Finset.mem_filter.1 hwT).2
    rw [hS_eq]
    exact four_clusters_case2 hn
      (htag_ne hxS hyS hxy (hxf.trans hyf.symm))
      (htag_ne hxS hzS hxz (hxf.trans hzf.symm))
      (htag_ne hyS hzS hyz (hyf.trans hzf.symm))
      (mem_dualCubeCluster.2 ⟨hxf, rfl⟩) (mem_dualCubeCluster.2 ⟨hyf, rfl⟩)
      (mem_dualCubeCluster.2 ⟨hzf, rfl⟩) (mem_dualCubeCluster.2 ⟨hwt, rfl⟩)
  · have hT2 : T.card = 2 := by omega
    obtain ⟨x, y, hxy, hF_eq⟩ := Finset.card_eq_two.1 hF2'
    obtain ⟨z, w, hzw, hT_eq⟩ := Finset.card_eq_two.1 hT2
    have hS_eq : S = {x, y, z, w} := by
      rw [← hS₀_set, ← hFT_union, hF_eq, hT_eq]
      ext v
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hxF : x ∈ F := hF_eq ▸ by simp
    have hyF : y ∈ F := hF_eq ▸ by simp
    have hzT : z ∈ T := hT_eq ▸ by simp
    have hwT : w ∈ T := hT_eq ▸ by simp
    have hxS : x ∈ S := hmem_S (Finset.filter_subset _ _ hxF)
    have hyS : y ∈ S := hmem_S (Finset.filter_subset _ _ hyF)
    have hzS : z ∈ S := hmem_S (Finset.filter_subset _ _ hzT)
    have hwS : w ∈ S := hmem_S (Finset.filter_subset _ _ hwT)
    have hxf : x.2.2 = false := (Finset.mem_filter.1 hxF).2
    have hyf : y.2.2 = false := (Finset.mem_filter.1 hyF).2
    have hzt : z.2.2 = true := (Finset.mem_filter.1 hzT).2
    have hwt : w.2.2 = true := (Finset.mem_filter.1 hwT).2
    rw [hS_eq]
    exact four_clusters_case3 hn
      (htag_ne hxS hyS hxy (hxf.trans hyf.symm))
      (htag_ne hzS hwS hzw (hzt.trans hwt.symm))
      (mem_dualCubeCluster.2 ⟨hxf, rfl⟩) (mem_dualCubeCluster.2 ⟨hyf, rfl⟩)
      (mem_dualCubeCluster.2 ⟨hzt, rfl⟩) (mem_dualCubeCluster.2 ⟨hwt, rfl⟩)

/-- Any set of four distinct vertices belonging to four distinct clusters of `dualCubeGraph n`
(`4 ≤ n`) admits `n - 1` internally disjoint Steiner trees. -/
theorem thm_four_clusters_steiner {n : ℕ} (hn : 4 ≤ n) (S : Set (DualCubeVertex n))
    (hS_card : S.ncard = 4) (hclusters : (dualCubeClusterOf '' S).ncard = 4) :
    ∃ T : Fin (n - 1) → (dualCubeGraph n).Subgraph,
      (dualCubeGraph n).IsInternallyDisjointSteinerFamily S T := by
  classical
  let S₀ : Finset (DualCubeVertex n) := (Set.toFinite S).toFinset
  let F : Finset (DualCubeVertex n) := S₀.filter fun v ↦ v.2.2 = false
  by_cases hF2 : 2 ≤ F.card
  · exact four_clusters_of_two_le_false hn S hS_card hclusters hF2
  · let S' : Set (DualCubeVertex n) := dualCubeClassSwapIso n '' S
    have hS'_card : S'.ncard = 4 := by
      rw [Set.ncard_image_of_injective S (dualCubeClassSwapIso n).injective, hS_card]
    have hS'_cl : (dualCubeClusterOf '' S').ncard = 4 := by
      rw [ncard_image_dualCubeClusterOf_dualCubeClassSwapIso, hclusters]
    let T : Finset (DualCubeVertex n) := S₀.filter fun v ↦ v.2.2 = true
    have hS₀_card : S₀.card = 4 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hS_card]
    have hFT_disj : Disjoint F T := by
      rw [Finset.disjoint_left]
      intro v hvF hvT
      exact Bool.false_ne_true
        ((Finset.mem_filter.1 hvF).2.symm.trans (Finset.mem_filter.1 hvT).2)
    have hFT_union : F ∪ T = S₀ := by
      ext v
      simp only [F, T, Finset.mem_union, Finset.mem_filter]
      cases v.2.2 <;> simp
    have hT_card : 3 ≤ T.card := by
      have h1 : F.card + T.card = 4 := by
        rw [← Finset.card_union_of_disjoint hFT_disj, hFT_union, hS₀_card]
      omega
    let S₀' : Finset (DualCubeVertex n) := (Set.toFinite S').toFinset
    let F' : Finset (DualCubeVertex n) := S₀'.filter fun v ↦ v.2.2 = false
    have hT_le_F' : T.card ≤ F'.card := by
      refine Finset.card_le_card_of_injOn (dualCubeClassSwapIso n) ?_ ?_
      · intro v hv
        have hvT := Finset.mem_filter.1 hv
        have hvS : v ∈ S := (Set.Finite.mem_toFinset _).1 hvT.1
        refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨v, hvS, rfl⟩, ?_⟩
        simp [hvT.2]
      · exact (dualCubeClassSwapIso n).injective.injOn
    have hF'2 : 2 ≤ F'.card := by omega
    exact (exists_steinerFamily_iff_dualCubeClassSwap S).1
      (four_clusters_of_two_le_false hn S' hS'_card hS'_cl hF'2)

end ClustersFour

end Papers.arxiv_1803_10414
