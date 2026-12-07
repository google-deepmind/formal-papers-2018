module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.Defs
public import Papers.arxiv_1804_07143.FacialWalks
public import Papers.arxiv_1804_07143.LeftRightTreeILP
public import Papers.arxiv_1804_07143.SchnyderILP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Papers.arxiv_1804_07143.LeftRightEmbedding
import Papers.arxiv_1804_07143.LeftRightReduction
import Papers.arxiv_1804_07143.LeftRightTheory

/-!
# Section 5 (LRC ILP Equivalence) and Unified Equivalence of All Four MPS Models

This module completes Section 5 of Chimani, Hedtke, and Wiedera (`arXiv:1804.07143`,
`main.tex:578–684`) and proves the unified optimality equivalence across all four Maximum Planar
Subgraph ILP models:

* `lrc_dfs_unique`: uniqueness of the canonical DFS Trémaux tree under `(3n)`.
* `lrcILP_full_iff_connected_isTopologicallyPlanar` and
  `lrcILP_iff_connected_isTopologicallyPlanar`: exact equivalence between LRC ILP feasibility
  (with `(3l)–(3m)`, and with or without optional `(3j)–(3k)` and `(3n)`) and connected
  topological planarity of `subgraphOf G s`.
* `connected_of_maxPlanarSubgraphWeight`: on a connected graph with strictly positive edge weights,
  every maximum-weight planar subgraph is connected.
* `mps_models_equivalent`: Kuratowski, Connected Facial Walks, Schnyder Orders, and Left-Right
  Coloring ILPs all have the exact same optimal value `maxPlanarSubgraphWeight G w`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-! ### 1. DFS Uniqueness and LRC ILP Equivalence -/

section LRCILPMain

variable {V : Type*}

/-- (`main.tex:620–628`) **Uniqueness of the DFS Trémaux tree under `(3n)`**: for a fixed root
`root`, edge selector `s`, and per-vertex strict total adjacency order `ltAdj`, any two feasible
assignments `(t₁, ℓ₁)` and `(t₂, ℓ₂)` satisfying `LRCTreeCore`, `LRCRootInDeg`, and `LRCDFS`
are identical. -/
theorem lrc_dfs_unique [Finite V] {G : SimpleGraph V} {root : V} {s : G.edgeSet → ℤ}
    {ltAdj : V → V → V → Prop} [∀ u, IsStrictTotalOrder V (ltAdj u)]
    {t₁ t₂ : G.Dart → ℤ} {ℓ₁ ℓ₂ : V → V → ℤ}
    (h1 : LRCTreeCore G s t₁ ℓ₁) (hr1 : LRCRootInDeg G root t₁)
    (hd1 : LRCDFS G s t₁ ℓ₁ ltAdj)
    (h2 : LRCTreeCore G s t₂ ℓ₂) (hr2 : LRCRootInDeg G root t₂)
    (hd2 : LRCDFS G s t₂ ℓ₂ ltAdj) :
    t₁ = t₂ ∧ ℓ₁ = ℓ₂ := by
  classical
  cases nonempty_fintype V
  obtain ⟨T₁, hTr₁, hℓ₁, ht₁⟩ := isTremauxTree_of_lrcTreeCore h1 hr1
  obtain ⟨T₂, hTr₂, hℓ₂, ht₂⟩ := isTremauxTree_of_lrcTreeCore h2 hr2
  set H := subgraphOf G s
  have hT₁ := hTr₁.isTree
  have hT₂ := hTr₂.isTree
  have hsec_eq : ∀ k : ℕ, ∀ u : V, (hT₁.sector root u).ncard = k →
      hT₁.sector root u = hT₂.sector root u →
      (∀ v : V, hT₁.IsChild root u v ↔ hT₂.IsChild root u v) ∧
      (∀ v ∈ hT₁.sector root u, hT₁.sector root v = hT₂.sector root v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hk hsec_u
      have hsec_in_child : ∀ {c₁ c₂ : V}, hT₁.IsChild root u c₁ → hT₂.IsChild root u c₂ →
          c₁ ∈ hT₂.sector root c₂ → hT₁.sector root c₁ ⊆ hT₂.sector root c₂ := by
        intro c₁ c₂ hc₁ hc₂ hc1_in x hx
        have hp_mem : ∀ z ∈ (hT₁.uniquePath c₁ x).support, hT₁.IsAncestor root c₁ z := by
          intro z hz
          have h1' := hT₁.uniquePath_append_of_mem_support (u := root) (v := c₁) (w := x) hx
          let htake := (hT₁.uniquePath c₁ x).takeUntil z hz
          let hcat := (hT₁.uniquePath root c₁).append htake
          have hpath_cat : hcat.IsPath := by
            have hnd_all := (hT₁.uniquePath_isPath root x).support_nodup
            rw [← h1', Walk.support_append] at hnd_all
            rw [Walk.isPath_def, Walk.support_append]
            have hnd_take := ((hT₁.uniquePath_isPath c₁ x).takeUntil hz).support_nodup
            have hsub_tl : htake.support.tail ⊆ (hT₁.uniquePath c₁ x).support.tail := fun y hy ↦ by
              have h1'' : y ∈ htake.support := List.mem_of_mem_tail hy
              have hne : y ≠ c₁ := by
                have haux : ∀ {a b : V} (p : T₁.Walk a b), p.support.Nodup →
                    y ∈ p.support.tail → y ≠ a := by
                  intro a b p hnd hyt hEq; subst hEq
                  cases p with
                  | nil => simp at hyt
                  | cons _ _ =>
                    simp only [Walk.support_cons, List.nodup_cons, List.tail_cons] at hnd hyt
                    exact hnd.1 hyt
                exact haux htake hnd_take hy
              have hmem := Walk.support_takeUntil_subset_support _ hz h1''
              cases hp : hT₁.uniquePath c₁ x with
              | nil =>
                rw [hp] at hmem
                simp only [Walk.support_nil, List.mem_singleton] at hmem
                exact (hne hmem).elim
              | cons _ _ =>
                rw [hp] at hmem
                simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hmem ⊢
                exact hmem.resolve_left hne
            have hnd_1 := (List.nodup_append.mp hnd_all).1
            have hdisj := (List.nodup_append.mp hnd_all).2.2
            exact List.nodup_append.mpr
              ⟨hnd_1, hnd_take.tail, fun a ha b hb ↦ hdisj a ha b (hsub_tl hb)⟩
          have huniq := hT₁.uniquePath_eq_of_isPath hpath_cat
          rw [hT₁.isAncestor_def, ← huniq, Walk.support_append, List.mem_append]
          exact Or.inl (Walk.end_mem_support _)
        have hstep_walk : ∀ {a b : V} (w : T₁.Walk a b),
            (∀ z ∈ w.support, hT₁.IsAncestor root c₁ z) →
            hT₂.IsAncestor root c₂ a → hT₂.IsAncestor root c₂ b := by
          intro a b w
          induction w with
          | nil => intro _ ha; exact ha
          | @cons a b d hab w' ihw =>
            intro hw ha
            have hb_u : b ∈ hT₂.sector root u := hsec_u ▸
              hT₁.isAncestor_trans hc₁.isAncestor (hw b (by simp))
            have hb_ne_u : b ≠ u := fun h ↦
              hc₁.ne (hT₁.isAncestor_antisymm hc₁.isAncestor (h ▸ hw b (by simp)))
            obtain ⟨c₂', ⟨hc₂', hc₂'_b⟩, -⟩ :=
              hT₂.mem_sector_ne_iff_existsUnique_child.mp ⟨hb_u, hb_ne_u⟩
            have hceq : c₂' = c₂ := by
              by_contra hne
              rcases hTr₂.ancestor_or_ancestor (hTr₁.le hab) with h1' | h2'
              · have := hT₂.isAncestor_trans ha h1'
                exact Set.disjoint_left.mp
                  (hT₂.disjoint_sector_of_isChild_ne hc₂ hc₂' (Ne.symm hne)) this hc₂'_b
              · have := hT₂.isAncestor_trans hc₂'_b h2'
                exact Set.disjoint_left.mp
                  (hT₂.disjoint_sector_of_isChild_ne hc₂ hc₂' (Ne.symm hne)) ha this
            exact ihw (fun z hz ↦ hw z (List.mem_cons_of_mem a hz)) (hceq ▸ hc₂'_b)
        exact hstep_walk (hT₁.uniquePath c₁ x) hp_mem hc1_in
      have hch_12 : ∀ c₁ : V, hT₁.IsChild root u c₁ → hT₂.IsChild root u c₁ := by
        intro c₁ hc₁
        have hc1_u2 : c₁ ∈ hT₂.sector root u := hsec_u ▸ hc₁.isAncestor
        obtain ⟨c₂, ⟨hc₂, hc1_in⟩, -⟩ :=
          hT₂.mem_sector_ne_iff_existsUnique_child.mp ⟨hc1_u2, hc₁.ne.symm⟩
        have hc2_u1 : c₂ ∈ hT₁.sector root u := hsec_u.symm ▸ hc₂.isAncestor
        obtain ⟨c₁', ⟨hc₁', hc2_in⟩, -⟩ :=
          hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hc2_u1, hc₂.ne.symm⟩
        have hc2_in_c1 : c₂ ∈ hT₁.sector root c₁ := by
          have hwalk2 : ∀ {a b : V} (w : T₂.Walk a b),
              (∀ z ∈ w.support, hT₂.IsAncestor root c₂ z) →
              hT₁.IsAncestor root c₁' a → hT₁.IsAncestor root c₁' b := by
            intro a b w
            induction w with
            | nil => intro _ ha; exact ha
            | @cons a b d hab w' ihw =>
              intro hw ha
              have hb_u : b ∈ hT₁.sector root u := hsec_u.symm ▸
                hT₂.isAncestor_trans hc₂.isAncestor (hw b (by simp))
              have hb_ne_u : b ≠ u := fun h ↦
                hc₂.ne (hT₂.isAncestor_antisymm hc₂.isAncestor (h ▸ hw b (by simp)))
              obtain ⟨c', ⟨hc', hc'_b⟩, -⟩ :=
                hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hb_u, hb_ne_u⟩
              have hceq : c' = c₁' := by
                by_contra hne
                rcases hTr₁.ancestor_or_ancestor (hTr₂.le hab) with h1' | h2'
                · exact Set.disjoint_left.mp
                    (hT₁.disjoint_sector_of_isChild_ne hc₁' hc' (Ne.symm hne))
                    (hT₁.isAncestor_trans ha h1') hc'_b
                · exact Set.disjoint_left.mp
                    (hT₁.disjoint_sector_of_isChild_ne hc₁' hc' (Ne.symm hne))
                    ha (hT₁.isAncestor_trans hc'_b h2')
              exact ihw (fun z hz ↦ hw z (List.mem_cons_of_mem a hz)) (hceq ▸ hc'_b)
          have hc1_in_c1' : hT₁.IsAncestor root c₁' c₁ := by
            have hp_mem : ∀ z ∈ (hT₂.uniquePath c₂ c₁).support, hT₂.IsAncestor root c₂ z := by
              intro z hz
              have h1' := hT₂.uniquePath_append_of_mem_support (u := root) (v := c₂) (w := c₁)
                hc1_in
              let htake := (hT₂.uniquePath c₂ c₁).takeUntil z hz
              let hcat := (hT₂.uniquePath root c₂).append htake
              have hpath_cat : hcat.IsPath := by
                have hnd_all := (hT₂.uniquePath_isPath root c₁).support_nodup
                rw [← h1', Walk.support_append] at hnd_all
                rw [Walk.isPath_def, Walk.support_append]
                have hnd_take := ((hT₂.uniquePath_isPath c₂ c₁).takeUntil hz).support_nodup
                have hsub_tl : htake.support.tail ⊆ (hT₂.uniquePath c₂ c₁).support.tail :=
                  fun y hy ↦ by
                    have h1'' := List.mem_of_mem_tail hy
                    have hne : y ≠ c₂ := by
                      have haux : ∀ {a b : V} (p : T₂.Walk a b), p.support.Nodup →
                          y ∈ p.support.tail → y ≠ a := by
                        intro a b p hnd hyt hEq; subst hEq
                        cases p with
                        | nil => simp at hyt
                        | cons _ _ =>
                          simp only [Walk.support_cons, List.nodup_cons, List.tail_cons] at hnd hyt
                          exact hnd.1 hyt
                      exact haux htake hnd_take hy
                    have hmem := Walk.support_takeUntil_subset_support _ hz h1''
                    cases hp : hT₂.uniquePath c₂ c₁ with
                    | nil =>
                      rw [hp] at hmem
                      simp only [Walk.support_nil, List.mem_singleton] at hmem
                      exact (hne hmem).elim
                    | cons _ _ =>
                      rw [hp] at hmem
                      simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hmem ⊢
                      exact hmem.resolve_left hne
                exact List.nodup_append.mpr ⟨(List.nodup_append.mp hnd_all).1, hnd_take.tail,
                  fun a ha b hb ↦ (List.nodup_append.mp hnd_all).2.2 a ha b (hsub_tl hb)⟩
              have huniq := hT₂.uniquePath_eq_of_isPath hpath_cat
              rw [hT₂.isAncestor_def, ← huniq, Walk.support_append, List.mem_append]
              exact Or.inl (Walk.end_mem_support _)
            exact hwalk2 (hT₂.uniquePath c₂ c₁) hp_mem hc2_in
          have hceq : c₁' = c₁ := by
            by_contra hne
            exact Set.disjoint_left.mp (hT₁.disjoint_sector_of_isChild_ne hc₁' hc₁ hne)
              hc1_in_c1' (hT₁.isAncestor_refl root c₁)
          exact hceq ▸ hc2_in
        have hc_eq : c₁ = c₂ := by
          let d₁ : G.Dart := ⟨(u, c₁), subgraphOf_le G s (hTr₁.le hc₁.adj)⟩
          let d₂ : G.Dart := ⟨(u, c₂), subgraphOf_le G s (hTr₂.le hc₂.adj)⟩
          have hs1 : s ⟨d₁.edge, d₁.edge_mem⟩ = 1 :=
            ((subgraphOf_adj_iff G s u c₁).mp (hTr₁.le hc₁.adj)).2
          have hs2 : s ⟨d₂.edge, d₂.edge_mem⟩ = 1 :=
            ((subgraphOf_adj_iff G s u c₂).mp (hTr₂.le hc₂.adj)).2
          rcases trichotomous (r := ltAdj u) c₁ c₂ with hlt | heq | hgt
          · have h3n := (lrcDFS_iff G s t₂ ℓ₂ ltAdj).mp hd2 u d₁ d₂ rfl rfl hlt
            have ht2_val : t₂ d₂ = 1 := (ht₂ d₂).mpr hc₂
            have hℓ2_val : ℓ₂ c₂ c₁ = 1 := (hℓ₂ c₂ c₁).mpr hc1_in
            change t₂ d₂ + ℓ₂ c₂ c₁ + s ⟨d₁.edge, d₁.edge_mem⟩ ≤ 2 at h3n
            omega
          · exact heq
          · have h3n := (lrcDFS_iff G s t₁ ℓ₁ ltAdj).mp hd1 u d₂ d₁ rfl rfl hgt
            have ht1_val : t₁ d₁ = 1 := (ht₁ d₁).mpr hc₁
            have hℓ1_val : ℓ₁ c₁ c₂ = 1 := (hℓ₁ c₁ c₂).mpr hc2_in_c1
            change t₁ d₁ + ℓ₁ c₁ c₂ + s ⟨d₂.edge, d₂.edge_mem⟩ ≤ 2 at h3n
            omega
        exact hc_eq ▸ hc₂
      have hch_21 : ∀ c₂ : V, hT₂.IsChild root u c₂ → hT₁.IsChild root u c₂ := by
        intro c₂ hc₂
        have hc2_u1 : c₂ ∈ hT₁.sector root u := hsec_u.symm ▸ hc₂.isAncestor
        obtain ⟨c₁, ⟨hc₁, hc2_in⟩, -⟩ :=
          hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hc2_u1, hc₂.ne.symm⟩
        have hc1_ch2 : hT₂.IsChild root u c₁ := hch_12 c₁ hc₁
        have hc1_sub : hT₁.sector root c₁ ⊆ hT₂.sector root c₁ :=
          hsec_in_child hc₁ hc1_ch2 (hT₂.isAncestor_refl root c₁)
        have hc2_in_c1 : c₂ ∈ hT₂.sector root c₁ := hc1_sub hc2_in
        have hceq : c₁ = c₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hT₂.disjoint_sector_of_isChild_ne hc1_ch2 hc₂ hne)
            hc2_in_c1 (hT₂.isAncestor_refl root c₂)
        exact hceq ▸ hc₁
      have hch_iff : ∀ v : V, hT₁.IsChild root u v ↔ hT₂.IsChild root u v :=
        fun v ↦ ⟨hch_12 v, hch_21 v⟩
      have hch_sec : ∀ c : V, hT₁.IsChild root u c → hT₁.sector root c = hT₂.sector root c := by
        intro c hc
        apply Set.Subset.antisymm
        · exact hsec_in_child hc (hch_12 c hc) (hT₂.isAncestor_refl root c)
        · intro x hx
          have hx_u1 : x ∈ hT₁.sector root u := hsec_u.symm ▸
            hT₂.isAncestor_trans (hch_12 c hc).isAncestor hx
          have hx_ne : x ≠ u := fun h ↦
            (hch_12 c hc).ne (hT₂.isAncestor_antisymm (hch_12 c hc).isAncestor (h ▸ hx))
          obtain ⟨c', ⟨hc', hc'_x⟩, -⟩ :=
            hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hx_u1, hx_ne⟩
          have hx_c'2 : x ∈ hT₂.sector root c' :=
            hsec_in_child hc' (hch_12 c' hc') (hT₂.isAncestor_refl root c') hc'_x
          have hceq : c' = c := by
            by_contra hne
            exact Set.disjoint_left.mp
              (hT₂.disjoint_sector_of_isChild_ne (hch_12 c' hc') (hch_12 c hc) hne) hx_c'2 hx
          exact hceq ▸ hc'_x
      refine ⟨hch_iff, fun v hv ↦ ?_⟩
      by_cases hvu : v = u
      · rw [hvu]; exact hsec_u
      · obtain ⟨c, ⟨hc, hc_v⟩, -⟩ :=
          hT₁.mem_sector_ne_iff_existsUnique_child.mp ⟨hv, hvu⟩
        have hlt : (hT₁.sector root c).ncard < k := by
          rw [← hk]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
            hT₁.isAncestor_trans hc.isAncestor hx, fun hEq ↦
              hT₁.notMem_sector_of_isChild hc (hEq ▸ hT₁.isAncestor_refl root u)⟩)
            (Set.toFinite _)
        exact (ih _ hlt c rfl (hch_sec c hc)).2 v hc_v
  have hall := hsec_eq _ root rfl (by rw [hT₁.sector_root, hT₂.sector_root])
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    ext u v
    have h1' := ((lrcTreeCore_iff G s t₁ ℓ₁).mp h1).2.2.1 u v
    have h2' := ((lrcTreeCore_iff G s t₂ ℓ₂).mp h2).2.2.1 u v
    have hanc : hT₁.IsAncestor root u v ↔ hT₂.IsAncestor root u v := by
      have hsec := hall.2 u (hT₁.isAncestor_root root u)
      change v ∈ hT₁.sector root u ↔ v ∈ hT₂.sector root u
      rw [hsec]
    have hiff : ℓ₁ u v = 1 ↔ ℓ₂ u v = 1 := (hℓ₁ u v).trans (hanc.trans (hℓ₂ u v).symm)
    rcases h1' with ha | ha <;> rcases h2' with hb | hb <;> rw [ha, hb] at hiff ⊢ <;>
      simp at hiff
  have ht_eq : t₁ = t₂ := by
    ext d
    have hb1 := ((lrcTreeCore_iff G s t₁ ℓ₁).mp h1).2.1.eq_zero_or_one d
    have hb2 := ((lrcTreeCore_iff G s t₂ ℓ₂).mp h2).2.1.eq_zero_or_one d
    have hch : hT₁.IsChild root d.fst d.snd ↔ hT₂.IsChild root d.fst d.snd :=
      (hsec_eq _ d.fst rfl (hall.2 d.fst (hT₁.isAncestor_root root d.fst))).1 d.snd
    have hiff : t₁ d = 1 ↔ t₂ d = 1 := (ht₁ d).trans (hch.trans (ht₂ d).symm)
    rcases hb1 with ha | ha <;> rcases hb2 with hb | hb <;> rw [ha, hb] at hiff ⊢ <;>
      simp at hiff
  exact ⟨ht_eq, hℓ_eq⟩

/-- Soundness of the core Left-Right Coloring ILP (with `(3l)–(3m)`): every feasible assignment
`(t, ℓ, rCol)` yields a binary selector `s` whose subgraph `subgraphOf G s` is connected and
topologically planar. -/
private lemma lrcILP_sound [Finite V] {G : SimpleGraph V} {root : V} {s : G.edgeSet → ℤ}
    {t : G.Dart → ℤ} {ℓ : V → V → ℤ} {rCol : G.edgeSet → ℤ}
    (hcore : LRCTreeCore G s t ℓ) (hr : LRCRootInDeg G root t)
    (hcolC : LRCColoringConstraints G s t ℓ rCol) :
    IsBinary s ∧ (subgraphOf G s).Connected ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  classical
  cases nonempty_fintype V
  set H := subgraphOf G s
  have hH_le : H.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono (subgraphOf_le G s)
  obtain ⟨T, hTr, hℓ_anc, ht_ch⟩ := isTremauxTree_of_lrcTreeCore hcore hr
  have hs := ((lrcTreeCore_iff G s t ℓ).mp hcore).1
  have hT := hTr.isTree
  rcases (lrcColoringConstraints_iff G s t ℓ rCol).mp hcolC with ⟨hrBin, h3o, h3p, h3q⟩
  let col : H.edgeSet → Bool := fun e ↦
    decide (rCol ⟨e.1, hH_le e.2⟩ = 1)
  let fwd (e : H.edgeSet) : G.Dart :=
    ⟨(tremauxSrc hTr e, tremauxTgt hTr e), subgraphOf_le G s (tremauxSrc_adj_tgt hTr e)⟩
  have hfwd_edge : ∀ e : H.edgeSet, (fwd e).edge = e.1 := fun e ↦ tremauxSrc_tgt_eq hTr e
  have hfwd_C1 : ∀ e : H.edgeSet, e.1 ∉ T.edgeSet → lrcC1 s t ℓ (fwd e) = 0 := by
    intro e hcot
    refine (lrcC1_eq_zero_iff hcore (fwd e)).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact (hℓ_anc _ _).mpr (tremauxSrc_lt_tgt hTr e).isAncestor
    · exact ((subgraphOf_adj_iff G s _ _).mp (tremauxSrc_adj_tgt hTr e)).2
    · by_contra hne
      have ht1 :=
        (((lrcTreeCore_iff G s t ℓ).mp hcore).2.1.eq_zero_or_one (fwd e)).resolve_left hne
      have hch := (ht_ch (fwd e)).mp ht1
      exact (isCotreeEdge_iff hTr e).mp hcot hch.adj
    · by_contra hne
      have ht1 :=
        (((lrcTreeCore_iff G s t ℓ).mp hcore).2.1.eq_zero_or_one (fwd e).symm).resolve_left hne
      have hch := (ht_ch (fwd e).symm).mp ht1
      exact (isCotreeEdge_iff hTr e).mp hcot hch.adj.symm
  have hvalid : IsValidLRColoring hTr col := by
    refine (isValidLRColoring_iff hTr col).mpr ⟨?_, ?_⟩
    · -- P1 (`T`-alike)
      intro α β halike
      by_cases hαβ : α = β
      · rw [hαβ]
      obtain ⟨hαc, hβc, γ, hγc, hγ_lt_α, hα_le_β, hβ_lt_m3, hm3_lt_m2⟩ :=
        (isTAlike_iff hTr).mp halike
      set u := treeMeet hT root (tremauxTgt hTr α)
        (treeMeet hT root (tremauxTgt hTr β) (tremauxTgt hTr γ))
      set v := treeMeet hT root (tremauxTgt hTr α) (tremauxTgt hTr β)
      have hne_αβ : (fwd α).edge ≠ (fwd β).edge := by
        rw [hfwd_edge, hfwd_edge]; exact fun h ↦ hαβ (Subtype.ext h)
      have hne_αγ : (fwd α).edge ≠ (fwd γ).edge := by
        rw [hfwd_edge, hfwd_edge]; intro h
        exact hγ_lt_α.ne (congrArg (tremauxSrc hTr) (Subtype.ext h).symm)
      have hne_βγ : (fwd β).edge ≠ (fwd γ).edge := by
        rw [hfwd_edge, hfwd_edge]; intro h
        have heq : β = γ := Subtype.ext h
        exact hγ_lt_α.ne (hT.isAncestor_antisymm hγ_lt_α.isAncestor (heq ▸ hα_le_β))
      have hv_not_γ : ℓ v (tremauxTgt hTr γ) = 0 := by
        rcases ((lrcTreeCore_iff G s t ℓ).mp hcore).2.2.1 v (tremauxTgt hTr γ) with h0 | h1
        · exact h0
        · exfalso
          have hv_m3 : hT.IsAncestor root v u :=
            (isAncestor_treeMeet_iff hT).mpr ⟨treeMeet_isAncestor_left hT root _ _,
              (isAncestor_treeMeet_iff hT).mpr ⟨treeMeet_isAncestor_right hT root _ _,
                (hℓ_anc _ _).mp h1⟩⟩
          exact hm3_lt_m2.ne (hT.isAncestor_antisymm hm3_lt_m2.isAncestor hv_m3)
      have hP1 : lrcP1 s t ℓ (fwd α) (fwd β) (fwd γ) u v = 0 :=
        (lrcP1_eq_zero_iff hcore (fwd α) (fwd β) (fwd γ) u v).mpr
          ⟨hfwd_C1 α hαc, hfwd_C1 β hβc, hfwd_C1 γ hγc,
           (hℓ_anc _ _).mpr hγ_lt_α.isAncestor, (hℓ_anc _ _).mpr hm3_lt_m2.isAncestor,
           (hℓ_anc _ _).mpr hα_le_β, (hℓ_anc _ _).mpr hβ_lt_m3.isAncestor,
           (hℓ_anc _ _).mpr (hT.isAncestor_trans (treeMeet_isAncestor_right hT root _ _)
             (treeMeet_isAncestor_right hT root _ _)),
           hv_not_γ, (hℓ_anc _ _).mpr (treeMeet_isAncestor_left hT root _ _),
           (hℓ_anc _ _).mpr (treeMeet_isAncestor_right hT root _ _)⟩
      obtain ⟨h1, h2⟩ := h3o (fwd α) (fwd β) (fwd γ) u v hne_αβ hne_αγ hne_βγ
        hm3_lt_m2.ne hγ_lt_α.ne hβ_lt_m3.ne
      rw [hP1] at h1 h2
      have hEq_r : rCol ⟨α.1, hH_le α.2⟩ = rCol ⟨β.1, hH_le β.2⟩ := by
        have ha : (⟨(fwd α).edge, (fwd α).edge_mem⟩ : G.edgeSet) =
            ⟨α.1, hH_le α.2⟩ := Subtype.ext (hfwd_edge α)
        have hb : (⟨(fwd β).edge, (fwd β).edge_mem⟩ : G.edgeSet) =
            ⟨β.1, hH_le β.2⟩ := Subtype.ext (hfwd_edge β)
        rw [ha, hb] at h1 h2; omega
      simp only [col, hEq_r]
    · -- P2 & P3 (`T`-opposite)
      intro α β hopp
      rcases (isTOpposite_iff hTr).mp hopp with hP2 | hP3
      · obtain ⟨hαc, hβc, γ, hγc, hγ_lt_α, hα_lt_β, hβ_lt_m3, hm3_lt_mβγ⟩ :=
          (isTOppositeP2_iff hTr).mp hP2
        set u := treeMeet hT root (tremauxTgt hTr α)
          (treeMeet hT root (tremauxTgt hTr β) (tremauxTgt hTr γ))
        set v := treeMeet hT root (tremauxTgt hTr β) (tremauxTgt hTr γ)
        have hne_αβ : (fwd α).edge ≠ (fwd β).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact hα_lt_β.ne (congrArg (tremauxSrc hTr) (Subtype.ext h))
        have hne_αγ : (fwd α).edge ≠ (fwd γ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact hγ_lt_α.ne (congrArg (tremauxSrc hTr) (Subtype.ext h).symm)
        have hne_βγ : (fwd β).edge ≠ (fwd γ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact (hγ_lt_α.trans hα_lt_β).ne (congrArg (tremauxSrc hTr) (Subtype.ext h).symm)
        have hv_not_α : ℓ v (tremauxTgt hTr α) = 0 := by
          rcases ((lrcTreeCore_iff G s t ℓ).mp hcore).2.2.1 v (tremauxTgt hTr α) with h0 | h1
          · exact h0
          · exfalso
            have hv_m3 : hT.IsAncestor root v u :=
              (isAncestor_treeMeet_iff hT).mpr ⟨(hℓ_anc _ _).mp h1, hT.isAncestor_refl root v⟩
            exact hm3_lt_mβγ.ne (hT.isAncestor_antisymm hm3_lt_mβγ.isAncestor hv_m3)
        have hP2_eq : lrcP2 s t ℓ (fwd α) (fwd β) (fwd γ) u v = 0 :=
          (lrcP2_eq_zero_iff hcore (fwd α) (fwd β) (fwd γ) u v).mpr
            ⟨hfwd_C1 α hαc, hfwd_C1 β hβc, hfwd_C1 γ hγc,
             (hℓ_anc _ _).mpr hγ_lt_α.isAncestor, (hℓ_anc _ _).mpr hm3_lt_mβγ.isAncestor,
             (hℓ_anc _ _).mpr hα_lt_β.isAncestor, (hℓ_anc _ _).mpr hβ_lt_m3.isAncestor,
             (hℓ_anc _ _).mpr (treeMeet_isAncestor_left hT root _ _),
             hv_not_α, (hℓ_anc _ _).mpr (treeMeet_isAncestor_left hT root _ _),
             (hℓ_anc _ _).mpr (treeMeet_isAncestor_right hT root _ _)⟩
        obtain ⟨h1, h2⟩ := h3p (fwd α) (fwd β) (fwd γ) u v hne_αβ hne_αγ hne_βγ
          hm3_lt_mβγ.ne hγ_lt_α.ne hα_lt_β.ne hβ_lt_m3.ne
        rw [hP2_eq] at h1 h2
        have ha : (⟨(fwd α).edge, (fwd α).edge_mem⟩ : G.edgeSet) =
            ⟨α.1, hH_le α.2⟩ := Subtype.ext (hfwd_edge α)
        have hb : (⟨(fwd β).edge, (fwd β).edge_mem⟩ : G.edgeSet) =
            ⟨β.1, hH_le β.2⟩ := Subtype.ext (hfwd_edge β)
        rw [ha, hb] at h1 h2
        have hba := hrBin.eq_zero_or_one ⟨α.1, hH_le α.2⟩
        have hbb := hrBin.eq_zero_or_one ⟨β.1, hH_le β.2⟩
        simp only [col]
        rcases hba with ha0 | ha1 <;> rcases hbb with hb0 | hb1 <;> simp_all
      · obtain ⟨hαc, hβc, γ, δ, hγc, hδc, hγδ, hγ_lt_α, hαβ, hα_lt_u, hu_lt_v, hu_lt_w⟩ :=
          (isTOppositeP3_iff hTr).mp hP3
        set u := treeMeet hT root (tremauxTgt hTr α) (tremauxTgt hTr β)
        set v := treeMeet hT root (tremauxTgt hTr α) (tremauxTgt hTr γ)
        set w := treeMeet hT root (tremauxTgt hTr β) (tremauxTgt hTr δ)
        have hne_v_β : ¬ hT.IsAncestor root v (tremauxTgt hTr β) := fun hvβ ↦
          hu_lt_v.ne (hT.isAncestor_antisymm hu_lt_v.isAncestor
            ((isAncestor_treeMeet_iff hT).mpr ⟨treeMeet_isAncestor_left hT root _ _, hvβ⟩))
        have hne_w_α : ¬ hT.IsAncestor root w (tremauxTgt hTr α) := fun hwα ↦
          hu_lt_w.ne (hT.isAncestor_antisymm hu_lt_w.isAncestor
            ((isAncestor_treeMeet_iff hT).mpr ⟨hwα, treeMeet_isAncestor_left hT root _ _⟩))
        have hne_vw : v ≠ w := fun hEq ↦
          hne_v_β (hEq ▸ treeMeet_isAncestor_left hT root _ _)
        have hne_v_δ : ¬ hT.IsAncestor root v (tremauxTgt hTr δ) := fun hvδ ↦ by
          rcases isAncestor_total_of_isAncestor hT hvδ (treeMeet_isAncestor_right hT root _ _) with
            h1 | h2
          · exact hne_v_β (hT.isAncestor_trans h1 (treeMeet_isAncestor_left hT root _ _))
          · exact hne_w_α (hT.isAncestor_trans h2 (treeMeet_isAncestor_left hT root _ _))
        have hne_w_γ : ¬ hT.IsAncestor root w (tremauxTgt hTr γ) := fun hwγ ↦ by
          rcases isAncestor_total_of_isAncestor hT hwγ (treeMeet_isAncestor_right hT root _ _) with
            h1 | h2
          · exact hne_w_α (hT.isAncestor_trans h1 (treeMeet_isAncestor_left hT root _ _))
          · exact hne_v_β (hT.isAncestor_trans h2 (treeMeet_isAncestor_left hT root _ _))
        have hne_αβ : (fwd α).edge ≠ (fwd β).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          have hEq : α = β := Subtype.ext h
          exact hne_v_β (hEq ▸ treeMeet_isAncestor_left hT root _ _)
        have hne_γδ : (fwd γ).edge ≠ (fwd δ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          have hEq : γ = δ := Subtype.ext h
          exact hne_v_δ (hEq ▸ treeMeet_isAncestor_right hT root _ _)
        have hne_αγ : (fwd α).edge ≠ (fwd γ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact hγ_lt_α.ne (congrArg (tremauxSrc hTr) (Subtype.ext h).symm)
        have hne_αδ : (fwd α).edge ≠ (fwd δ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact hγ_lt_α.ne (hγδ.trans (congrArg (tremauxSrc hTr) (Subtype.ext h).symm))
        have hne_βγ : (fwd β).edge ≠ (fwd γ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact hγ_lt_α.ne ((congrArg (tremauxSrc hTr) (Subtype.ext h).symm).trans hαβ.symm)
        have hne_βδ : (fwd β).edge ≠ (fwd δ).edge := by
          rw [hfwd_edge, hfwd_edge]; intro h
          exact hγ_lt_α.ne
            (hγδ.trans ((congrArg (tremauxSrc hTr) (Subtype.ext h).symm).trans hαβ.symm))
        have hℓ0 : ∀ x y : V, ¬ hT.IsAncestor root x y → ℓ x y = 0 := fun x y hnot ↦
          (((lrcTreeCore_iff G s t ℓ).mp hcore).2.2.1 x y).resolve_right
            (fun h1 ↦ hnot ((hℓ_anc x y).mp h1))
        have hP3_eq : lrcP3 s t ℓ (fwd α) (fwd β) (fwd γ) (fwd δ) u v w = 0 :=
          (lrcP3_eq_zero_iff hcore (fwd α) (fwd β) (fwd γ) (fwd δ) u v w).mpr
            ⟨hfwd_C1 α hαc, hfwd_C1 β hβc, hfwd_C1 γ hγc, hfwd_C1 δ hδc,
             (hℓ_anc _ _).mpr hγ_lt_α.isAncestor, (hℓ_anc _ _).mpr hu_lt_v.isAncestor,
             (hℓ_anc _ _).mpr hα_lt_u.isAncestor, (hℓ_anc _ _).mpr hu_lt_w.isAncestor,
             (hℓ_anc _ _).mpr (treeMeet_isAncestor_left hT root _ _),
             (hℓ_anc _ _).mpr (treeMeet_isAncestor_right hT root _ _),
             (hℓ_anc _ _).mpr (treeMeet_isAncestor_left hT root _ _),
             hℓ0 v _ hne_v_β, (hℓ_anc _ _).mpr (treeMeet_isAncestor_right hT root _ _),
             hℓ0 v _ hne_v_δ, hℓ0 w _ hne_w_α,
             (hℓ_anc _ _).mpr (treeMeet_isAncestor_left hT root _ _),
             hℓ0 w _ hne_w_γ, (hℓ_anc _ _).mpr (treeMeet_isAncestor_right hT root _ _)⟩
        obtain ⟨h1, h2⟩ := h3q (fwd α) (fwd β) (fwd γ) (fwd δ) u v w
          hne_αβ hne_αγ hne_αδ hne_βγ hne_βδ hne_γδ hne_vw hαβ hγδ hγ_lt_α.ne hα_lt_u.ne
        rw [hP3_eq] at h1 h2
        have ha : (⟨(fwd α).edge, (fwd α).edge_mem⟩ : G.edgeSet) =
            ⟨α.1, hH_le α.2⟩ := Subtype.ext (hfwd_edge α)
        have hb : (⟨(fwd β).edge, (fwd β).edge_mem⟩ : G.edgeSet) =
            ⟨β.1, hH_le β.2⟩ := Subtype.ext (hfwd_edge β)
        rw [ha, hb] at h1 h2
        have hba := hrBin.eq_zero_or_one ⟨α.1, hH_le α.2⟩
        have hbb := hrBin.eq_zero_or_one ⟨β.1, hH_le β.2⟩
        simp only [col]
        rcases hba with ha0 | ha1 <;> rcases hbb with hb0 | hb1 <;> simp_all
  exact ⟨hs, hT.connected.mono hTr.le, isTopologicallyPlanar_of_lrColoring hTr col hvalid⟩

/-- **Left-Right Coloring ILP Equivalence** (`arXiv:1804.07143`, Section 5, `main.tex:578–684`):
for any finite graph `G`, root `root : V`, and edge selector `s : G.edgeSet → ℤ`, the core LRC
ILP (with `(3l)–(3m)`) is feasible if and only if `s` is binary and `subgraphOf G s` is connected
and topologically planar. Moreover, every feasible `s` also admits a solution satisfying the
optional blue symmetry-breaking `(3j)–(3k)` and canonical DFS `(3n)` constraints for any
per-vertex strict total adjacency order `ltAdj` on `V`. -/
theorem lrcILP_full_iff_connected_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) (root : V)
    (s : G.edgeSet → ℤ) (ltAdj : V → V → V → Prop) [∀ u, IsStrictTotalOrder V (ltAdj u)] :
    (∃ (t : G.Dart → ℤ) (ℓ : V → V → ℤ) (rCol : G.edgeSet → ℤ),
      LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t ∧ LRCColoringConstraints G s t ℓ rCol ∧
      LRCBlueSymBreak G s t rCol ∧ LRCDFS G s t ℓ ltAdj) ↔
      IsBinary s ∧ (subgraphOf G s).Connected ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  classical
  cases nonempty_fintype V
  set H := subgraphOf G s
  constructor
  · rintro ⟨t, ℓ, rCol, hcore, hr, hcolC, _, _⟩
    exact lrcILP_sound hcore hr hcolC
  · rintro ⟨hs, hconn, hplan⟩
    obtain ⟨T, hTr, hdfs⟩ := exists_dfs_isTremauxTree hconn root ltAdj
    obtain ⟨col, hcol⟩ := (fraysseix_rosenstiehl_theorem hTr).mp hplan
    have hT := hTr.isTree
    let t : G.Dart → ℤ := fun d ↦ if hT.IsChild root d.fst d.snd then 1 else 0
    let ℓ : V → V → ℤ := fun u v ↦ if hT.IsAncestor root u v then 1 else 0
    let rCol : G.edgeSet → ℤ := fun e ↦
      if h : e.1 ∈ H.edgeSet ∧ e.1 ∉ T.edgeSet then if col ⟨e.1, h.1⟩ then 1 else 0 else 0
    obtain ⟨hcore, hr⟩ := lrcTreeCore_of_isTremauxTree hs hTr t ℓ
      (isBinary_iff.mpr fun d ↦ by dsimp only [t]; split_ifs <;> simp)
      (fun d ↦ by dsimp only [t]; split_ifs with h <;> simp [h])
      (fun u v ↦ by dsimp only [ℓ]; split_ifs <;> simp)
      (fun u v ↦ by dsimp only [ℓ]; split_ifs with h <;> simp [h])
    have hblue : LRCBlueSymBreak G s t rCol := by
      refine (lrcBlueSymBreak_iff G s t rCol).mpr ⟨fun d ↦ ?_, fun e ↦ ?_⟩
      · dsimp only [t, rCol, Dart.symm, Prod.swap]
        by_cases h1 : hT.IsChild root d.fst d.snd
        · have h2 : ¬ hT.IsChild root d.snd d.fst := fun h2 ↦
            h1.ne (hT.isAncestor_antisymm h1.isAncestor h2.isAncestor)
          have h3 : ¬ (d.edge ∈ H.edgeSet ∧ d.edge ∉ T.edgeSet) := fun h3 ↦ h3.2 h1.adj
          simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]; omega
        · by_cases h2 : hT.IsChild root d.snd d.fst
          · have h3 : ¬ (d.edge ∈ H.edgeSet ∧ d.edge ∉ T.edgeSet) := fun h3 ↦ h3.2 h2.adj.symm
            simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]; omega
          · simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      · dsimp only [rCol]; split_ifs with h1 h2
        · have hs1 : s e = 1 := ((mem_edgeSet_subgraphOf_iff G s e.1).mp h1.1).2
          omega
        · exact hs.nonneg e
        · exact hs.nonneg e
    have hdfs_ilp : LRCDFS G s t ℓ ltAdj := by
      refine (lrcDFS_iff G s t ℓ ltAdj).mpr fun u d₁ d₂ h1 h2 hlt ↦ ?_
      dsimp only [t, ℓ]
      rcases hs.eq_zero_or_one ⟨d₁.edge, d₁.edge_mem⟩ with hs0 | hs1
      · rw [hs0]; split_ifs <;> omega
      · rw [hs1]; split_ifs with hc hanc <;> try omega
        have hadjH : H.Adj u d₁.snd :=
          (subgraphOf_adj_iff G s u d₁.snd).mpr ⟨h1 ▸ d₁.adj, h1 ▸ hs1⟩
        exact (hdfs u d₁.snd d₂.snd (h2 ▸ hc) hadjH hlt hanc).elim
    have hC1_zero_data : ∀ d : G.Dart, lrcC1 s t ℓ d = 0 →
        ∃ e : H.edgeSet, e.1 = d.edge ∧ e.1 ∉ T.edgeSet ∧
          tremauxSrc hTr e = d.fst ∧ tremauxTgt hTr e = d.snd := by
      intro d h0
      obtain ⟨hℓ1, hs1, ht1, ht2⟩ := (lrcC1_eq_zero_iff hcore d).mp h0
      have hanc : hT.IsAncestor root d.fst d.snd := by
        dsimp only [ℓ] at hℓ1; split_ifs at hℓ1 with h
        · exact h
        · omega
      have hadjH : H.Adj d.fst d.snd := (subgraphOf_adj_iff G s d.fst d.snd).mpr ⟨d.adj, hs1⟩
      let e : H.edgeSet := ⟨d.edge, hadjH⟩
      have hcot : e.1 ∉ T.edgeSet := by
        intro hTadj
        rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp hTadj with hch | hch
        · dsimp only [t] at ht1
          simp only [hch, ↓reduceIte] at ht1; omega
        · dsimp only [t, Dart.symm, Prod.swap] at ht2
          simp only [hch, ↓reduceIte] at ht2; omega
      obtain ⟨hsrc, htgt⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr (e := e) rfl hanc
      exact ⟨e, rfl, hcot, hsrc, htgt⟩
    have hrCol_bin : IsBinary rCol := isBinary_iff.mpr fun e ↦ by
      dsimp only [rCol]; split_ifs <;> simp
    have hrCol_cot : ∀ (d : G.Dart) (e : H.edgeSet), e.1 = d.edge → e.1 ∉ T.edgeSet →
        rCol ⟨d.edge, d.edge_mem⟩ = if col e then 1 else 0 := by
      intro d e he hcot
      have hEq : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) =
          ⟨e.1, SimpleGraph.edgeSet_mono (subgraphOf_le G s) e.2⟩ := Subtype.ext he.symm
      rw [hEq]; dsimp only [rCol]
      split
      · rfl
      · next h => exact (h ⟨e.2, hcot⟩).elim
    have hℓ_eq1 : ∀ x y : V, ℓ x y = 1 → hT.IsAncestor root x y := fun x y h ↦ by
      dsimp only [ℓ] at h; split_ifs at h with ha
      · exact ha
      · omega
    have hℓ_eq0 : ∀ x y : V, ℓ x y = 0 → ¬ hT.IsAncestor root x y := fun x y h ha ↦ by
      dsimp only [ℓ] at h; simp [ha] at h
    have hcolC : LRCColoringConstraints G s t ℓ rCol := by
      refine (lrcColoringConstraints_iff G s t ℓ rCol).mpr ⟨hrCol_bin, ?_, ?_, ?_⟩
      · -- `(3o)` P1
        intro α β γ u v _ _ _ huv hγα hβu
        have hle := lrcP1_le_zero hcore α β γ u v
        have ha_b := hrCol_bin.eq_zero_or_one ⟨α.edge, α.edge_mem⟩
        have hb_b := hrCol_bin.eq_zero_or_one ⟨β.edge, β.edge_mem⟩
        by_cases h0 : lrcP1 s t ℓ α β γ u v = 0
        · rw [h0]
          obtain ⟨hα0, hβ0, hγ0, hγα1, huv1, hαβ1, hβu1, huγ1, hvγ0, hvα1, hvβ1⟩ :=
            (lrcP1_eq_zero_iff hcore α β γ u v).mp h0
          obtain ⟨eα, heα, hcα', hsα, htα⟩ := hC1_zero_data α hα0
          obtain ⟨eβ, heβ, hcβ', hsβ, htβ⟩ := hC1_zero_data β hβ0
          obtain ⟨eγ, heγ, hcγ', hsγ, htγ⟩ := hC1_zero_data γ hγ0
          set m2 := treeMeet hT root (tremauxTgt hTr eα) (tremauxTgt hTr eβ)
          set m3 := treeMeet hT root (tremauxTgt hTr eα)
            (treeMeet hT root (tremauxTgt hTr eβ) (tremauxTgt hTr eγ))
          have hv_m2 : hT.IsAncestor root v m2 := (isAncestor_treeMeet_iff hT).mpr
            ⟨htα.symm ▸ hℓ_eq1 v α.snd hvα1, htβ.symm ▸ hℓ_eq1 v β.snd hvβ1⟩
          have hu_m3 : hT.IsAncestor root u m3 := (isAncestor_treeMeet_iff hT).mpr
            ⟨hT.isAncestor_trans (hℓ_eq1 u v huv1) (htα.symm ▸ hℓ_eq1 v α.snd hvα1),
             (isAncestor_treeMeet_iff hT).mpr
               ⟨hT.isAncestor_trans (hℓ_eq1 u v huv1) (htβ.symm ▸ hℓ_eq1 v β.snd hvβ1),
                htγ.symm ▸ hℓ_eq1 u γ.snd huγ1⟩⟩
          have hβ_lt_m3 : TreeLt hT root (tremauxSrc hTr eβ) m3 :=
            (treeLt_iff hT).mpr ⟨hsβ.symm ▸ hT.isAncestor_trans (hℓ_eq1 β.fst u hβu1) hu_m3,
              fun h ↦ hβu (hT.isAncestor_antisymm (hℓ_eq1 β.fst u hβu1)
                (by rw [← hsβ, h]; exact hu_m3))⟩
          have hm3_lt_m2 : TreeLt hT root m3 m2 := by
            have hnot : ¬ hT.IsAncestor root m2 m3 := fun hle' ↦
              hℓ_eq0 v γ.snd hvγ0 (htγ ▸ hT.isAncestor_trans hv_m2
                (hT.isAncestor_trans hle'
                  (hT.isAncestor_trans (treeMeet_isAncestor_right hT root _ _)
                    (treeMeet_isAncestor_right hT root _ _))))
            rcases isAncestor_total_of_isAncestor hT (treeMeet_isAncestor_left hT root _ _)
              (treeMeet_isAncestor_left hT root _ _) with h1 | h2
            · exact (treeLt_iff hT).mpr ⟨h1, fun h ↦ hnot (h ▸ hT.isAncestor_refl root m3)⟩
            · exact (hnot h2).elim
          have halike : IsTAlike hTr eα eβ := (isTAlike_iff hTr).mpr
            ⟨hcα', hcβ', eγ, hcγ',
             (treeLt_iff hT).mpr ⟨hsγ.symm ▸ hsα.symm ▸ hℓ_eq1 γ.fst α.fst hγα1,
               by rw [hsγ, hsα]; exact hγα⟩,
             hsα.symm ▸ hsβ.symm ▸ hℓ_eq1 α.fst β.fst hαβ1, hβ_lt_m3, hm3_lt_m2⟩
          have hceq := ((isValidLRColoring_iff hTr col).mp hcol).1 eα eβ halike
          rw [hrCol_cot α eα heα hcα', hrCol_cot β eβ heβ hcβ', hceq]
          constructor <;> omega
        · constructor <;> omega
      · -- `(3p)` P2
        intro α β γ u v _ _ _ huv hγα hαβ hβu
        have hle := lrcP2_le_zero hcore α β γ u v
        have ha_b := hrCol_bin.eq_zero_or_one ⟨α.edge, α.edge_mem⟩
        have hb_b := hrCol_bin.eq_zero_or_one ⟨β.edge, β.edge_mem⟩
        by_cases h0 : lrcP2 s t ℓ α β γ u v = 0
        · rw [h0]
          obtain ⟨hα0, hβ0, hγ0, hγα1, huv1, hαβ1, hβu1, huα1, hvα0, hvβ1, hvγ1⟩ :=
            (lrcP2_eq_zero_iff hcore α β γ u v).mp h0
          obtain ⟨eα, heα, hcα', hsα, htα⟩ := hC1_zero_data α hα0
          obtain ⟨eβ, heβ, hcβ', hsβ, htβ⟩ := hC1_zero_data β hβ0
          obtain ⟨eγ, heγ, hcγ', hsγ, htγ⟩ := hC1_zero_data γ hγ0
          set mβγ := treeMeet hT root (tremauxTgt hTr eβ) (tremauxTgt hTr eγ)
          set m3 := treeMeet hT root (tremauxTgt hTr eα) mβγ
          have hv_mβγ : hT.IsAncestor root v mβγ := (isAncestor_treeMeet_iff hT).mpr
            ⟨htβ.symm ▸ hℓ_eq1 v β.snd hvβ1, htγ.symm ▸ hℓ_eq1 v γ.snd hvγ1⟩
          have hu_m3 : hT.IsAncestor root u m3 := (isAncestor_treeMeet_iff hT).mpr
            ⟨htα.symm ▸ hℓ_eq1 u α.snd huα1,
             hT.isAncestor_trans (hℓ_eq1 u v huv1) hv_mβγ⟩
          have hβ_lt_m3 : TreeLt hT root (tremauxSrc hTr eβ) m3 :=
            (treeLt_iff hT).mpr ⟨hsβ.symm ▸ hT.isAncestor_trans (hℓ_eq1 β.fst u hβu1) hu_m3,
              fun h ↦ hβu (hT.isAncestor_antisymm (hℓ_eq1 β.fst u hβu1)
                (by rw [← hsβ, h]; exact hu_m3))⟩
          have hm3_lt_mβγ : TreeLt hT root m3 mβγ := by
            have hnot : ¬ hT.IsAncestor root mβγ m3 := fun hle' ↦
              hℓ_eq0 v α.snd hvα0 (htα ▸ hT.isAncestor_trans hv_mβγ
                (hT.isAncestor_trans hle' (treeMeet_isAncestor_left hT root _ _)))
            exact (treeLt_iff hT).mpr ⟨treeMeet_isAncestor_right hT root _ _,
              fun h ↦ hnot (h ▸ hT.isAncestor_refl root m3)⟩
          have hopp : IsTOpposite hTr eα eβ := (isTOpposite_iff hTr).mpr (Or.inl
            ((isTOppositeP2_iff hTr).mpr ⟨hcα', hcβ', eγ, hcγ',
              (treeLt_iff hT).mpr ⟨hsγ.symm ▸ hsα.symm ▸ hℓ_eq1 γ.fst α.fst hγα1,
                by rw [hsγ, hsα]; exact hγα⟩,
              (treeLt_iff hT).mpr ⟨hsα.symm ▸ hsβ.symm ▸ hℓ_eq1 α.fst β.fst hαβ1,
                by rw [hsα, hsβ]; exact hαβ⟩, hβ_lt_m3, hm3_lt_mβγ⟩))
          have hcne := ((isValidLRColoring_iff hTr col).mp hcol).2 eα eβ hopp
          rw [hrCol_cot α eα heα hcα', hrCol_cot β eβ heβ hcβ']
          cases hca : col eα <;> cases hcb : col eβ <;> simp_all
        · constructor <;> omega
      · -- `(3q)` P3
        intro α β γ δ u v w _ _ _ _ _ _ _ hαβ hγδ hγα hαu
        have hle := lrcP3_le_zero hcore α β γ δ u v w
        have ha_b := hrCol_bin.eq_zero_or_one ⟨α.edge, α.edge_mem⟩
        have hb_b := hrCol_bin.eq_zero_or_one ⟨β.edge, β.edge_mem⟩
        by_cases h0 : lrcP3 s t ℓ α β γ δ u v w = 0
        · rw [h0]
          obtain ⟨hα0, hβ0, hγ0, hδ0, hγα1, _, hαu1, _, huα1, huβ1, hvα1, hvβ0, hvγ1, _,
            hwα0, hwβ1, _, hwδ1⟩ := (lrcP3_eq_zero_iff hcore α β γ δ u v w).mp h0
          obtain ⟨eα, heα, hcα', hsα, htα⟩ := hC1_zero_data α hα0
          obtain ⟨eβ, heβ, hcβ', hsβ, htβ⟩ := hC1_zero_data β hβ0
          obtain ⟨eγ, heγ, hcγ', hsγ, htγ⟩ := hC1_zero_data γ hγ0
          obtain ⟨eδ, heδ, hcδ', hsδ, htδ⟩ := hC1_zero_data δ hδ0
          set mαβ := treeMeet hT root (tremauxTgt hTr eα) (tremauxTgt hTr eβ)
          set mαγ := treeMeet hT root (tremauxTgt hTr eα) (tremauxTgt hTr eγ)
          set mβδ := treeMeet hT root (tremauxTgt hTr eβ) (tremauxTgt hTr eδ)
          have hu_mαβ : hT.IsAncestor root u mαβ := (isAncestor_treeMeet_iff hT).mpr
            ⟨htα.symm ▸ hℓ_eq1 u α.snd huα1, htβ.symm ▸ hℓ_eq1 u β.snd huβ1⟩
          have hv_mαγ : hT.IsAncestor root v mαγ := (isAncestor_treeMeet_iff hT).mpr
            ⟨htα.symm ▸ hℓ_eq1 v α.snd hvα1, htγ.symm ▸ hℓ_eq1 v γ.snd hvγ1⟩
          have hw_mβδ : hT.IsAncestor root w mβδ := (isAncestor_treeMeet_iff hT).mpr
            ⟨htβ.symm ▸ hℓ_eq1 w β.snd hwβ1, htδ.symm ▸ hℓ_eq1 w δ.snd hwδ1⟩
          have hα_lt_mαβ : TreeLt hT root (tremauxSrc hTr eα) mαβ :=
            (treeLt_iff hT).mpr ⟨hsα.symm ▸ hT.isAncestor_trans (hℓ_eq1 α.fst u hαu1) hu_mαβ,
              fun h ↦ hαu (hT.isAncestor_antisymm (hℓ_eq1 α.fst u hαu1)
                (by rw [← hsα, h]; exact hu_mαβ))⟩
          have hmαβ_lt_mαγ : TreeLt hT root mαβ mαγ := by
            have hnot : ¬ hT.IsAncestor root mαγ mαβ := fun hle' ↦
              hℓ_eq0 v β.snd hvβ0 (htβ ▸ hT.isAncestor_trans hv_mαγ
                (hT.isAncestor_trans hle' (treeMeet_isAncestor_right hT root _ _)))
            rcases isAncestor_total_of_isAncestor hT (treeMeet_isAncestor_left hT root _ _)
              (treeMeet_isAncestor_left hT root _ _) with h1 | h2
            · exact (treeLt_iff hT).mpr ⟨h1, fun h ↦ hnot (h ▸ hT.isAncestor_refl root mαβ)⟩
            · exact (hnot h2).elim
          have hmαβ_lt_mβδ : TreeLt hT root mαβ mβδ := by
            have hnot : ¬ hT.IsAncestor root mβδ mαβ := fun hle' ↦
              hℓ_eq0 w α.snd hwα0 (htα ▸ hT.isAncestor_trans hw_mβδ
                (hT.isAncestor_trans hle' (treeMeet_isAncestor_left hT root _ _)))
            rcases isAncestor_total_of_isAncestor hT (treeMeet_isAncestor_right hT root _ _)
              (treeMeet_isAncestor_left hT root _ _) with h1 | h2
            · exact (treeLt_iff hT).mpr ⟨h1, fun h ↦ hnot (h ▸ hT.isAncestor_refl root mαβ)⟩
            · exact (hnot h2).elim
          have hopp : IsTOpposite hTr eα eβ := (isTOpposite_iff hTr).mpr (Or.inr
            ((isTOppositeP3_iff hTr).mpr ⟨hcα', hcβ', eγ, eδ, hcγ', hcδ',
              by rw [hsγ, hsδ]; exact hγδ,
              (treeLt_iff hT).mpr ⟨hsγ.symm ▸ hsα.symm ▸ hℓ_eq1 γ.fst α.fst hγα1,
                by rw [hsγ, hsα]; exact hγα⟩,
              by rw [hsα, hsβ]; exact hαβ, hα_lt_mαβ, hmαβ_lt_mαγ, hmαβ_lt_mβδ⟩))
          have hcne := ((isValidLRColoring_iff hTr col).mp hcol).2 eα eβ hopp
          rw [hrCol_cot α eα heα hcα', hrCol_cot β eβ heβ hcβ']
          cases hca : col eα <;> cases hcb : col eβ <;> simp_all
        · constructor <;> omega
    exact ⟨t, ℓ, rCol, hcore, hr, hcolC, hblue, hdfs_ilp⟩

/-- Core LRC ILP equivalence without the optional `(3j)–(3k)` and `(3n)` constraints. -/
theorem lrcILP_iff_connected_isTopologicallyPlanar [Finite V] (G : SimpleGraph V) (root : V)
    (s : G.edgeSet → ℤ) :
    (∃ (t : G.Dart → ℤ) (ℓ : V → V → ℤ) (rCol : G.edgeSet → ℤ),
      LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t ∧ LRCColoringConstraints G s t ℓ rCol) ↔
      IsBinary s ∧ (subgraphOf G s).Connected ∧ (subgraphOf G s).IsTopologicallyPlanar := by
  classical
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let lt : V → V → Prop := fun a b ↦ (e a).1 < (e b).1
  have : IsStrictTotalOrder V lt :=
    { irrefl := fun _ ↦ Nat.lt_irrefl _
      trans := fun _ _ _ ↦ Nat.lt_trans
      trichotomous := fun a b h1 h2 ↦
        e.injective (Fin.ext (le_antisymm (not_lt.mp h2) (not_lt.mp h1))) }
  constructor
  · rintro ⟨t, ℓ, rCol, hcore, hr, hcolC⟩
    exact lrcILP_sound hcore hr hcolC
  · intro h
    obtain ⟨t, ℓ, rCol, hcore, hr, hcolC, _, _⟩ :=
      (lrcILP_full_iff_connected_isTopologicallyPlanar G root s (fun _ ↦ lt)).mpr h
    exact ⟨t, ℓ, rCol, hcore, hr, hcolC⟩

end LRCILPMain

/-! ### 2. Unified Optimality Equivalence Across All Four MPS Models -/

section UnifiedMPS

variable {V : Type*}

/-- Adding a bridge edge between two distinct connected components of a topologically planar graph
preserves topological planarity. -/
private lemma isTopologicallyPlanar_sup_bridge [Finite V] {H : SimpleGraph V}
    (hpl : H.IsTopologicallyPlanar) {u v : V} (hnot : ¬ H.Reachable u v) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsTopologicallyPlanar := by
  classical
  have huv : u ≠ v := fun h ↦ hnot (h ▸ Reachable.refl u)
  let C : Set V := { x : V | H.Reachable u x }
  let S1 : Set V := insert v C
  let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have h1_pl : (H'.induce S1).IsTopologicallyPlanar := by
    let V₁ : Set S1 := { x | x.1 ∈ C }
    let V₂ : Set S1 := { x | x.1 = u ∨ x.1 = v }
    have hu_C : u ∈ C := Reachable.refl u
    have hv_notC : v ∉ C := hnot
    refine isTopologicallyPlanar_of_cutVertex_split (H := H'.induce S1)
      (V₁ := V₁) (V₂ := V₂) (x := ⟨u, Or.inr hu_C⟩) ?_ ?_ ?_ ?_ ?_
    · ext a; simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases a.2 with ha_v | haC
      · exact Or.inr (Or.inr ha_v)
      · exact Or.inl haC
    · ext a; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨haC, ha_eq | ha_eq⟩
        · exact Subtype.ext ha_eq
        · exact (hv_notC (ha_eq ▸ haC)).elim
      · rintro rfl; exact ⟨hu_C, Or.inl rfl⟩
    · intro a b hab ha ha_ne
      rcases hab with hH | hE
      · exact ha.trans hH.reachable
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
        rcases hE.1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (ha_ne (Subtype.ext h1)).elim
        · exact (hv_notC (h1 ▸ ha)).elim
    · refine isTopologicallyPlanar_of_hom_injective
        ({ toFun := fun a : V₁ ↦ a.1.1
           map_rel' := fun {a b} hab ↦ by
             rcases hab with hH | hE
             · exact hH
             · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
               rcases hE.1 with ⟨_, h2⟩ | ⟨h1, _⟩
               · exact (hv_notC (h2 ▸ b.2)).elim
               · exact (hv_notC (h1 ▸ a.2)).elim } : (H'.induce S1).induce V₁ →g H)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) hpl
    · refine isTopologicallyPlanar_of_card_le_four ?_
      cases nonempty_fintype V
      let _ : Fintype V₂ := Fintype.ofFinite V₂
      rw [Nat.card_eq_fintype_card]
      have hcard : Fintype.card V₂ ≤ Fintype.card (Fin 2) := by
        refine Fintype.card_le_of_injective
          (fun a : V₂ ↦ if a.1.1 = u then (0 : Fin 2) else 1) ?_
        intro a b hab
        apply Subtype.ext; apply Subtype.ext
        rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;>
          simp [ha, hb, huv.symm] at hab ⊢
      simpa using le_trans hcard (by decide : 2 ≤ 4)
  have h2_pl : (H'.induce Cᶜ).IsTopologicallyPlanar :=
    isTopologicallyPlanar_of_hom_injective
      ({ toFun := fun a : (Cᶜ : Set V) ↦ a.1
         map_rel' := fun {a b} hab ↦ by
           rcases hab with hH | hE
           · exact hH
           · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
             rcases hE.1 with ⟨h1, _⟩ | ⟨_, h2⟩
             · change a.1 = u at h1
               exact (a.2 (h1.symm ▸ Reachable.refl u)).elim
             · change b.1 = u at h2
               exact (b.2 (h2.symm ▸ Reachable.refl u)).elim } : H'.induce Cᶜ →g H)
      (fun _ _ h ↦ Subtype.ext h) hpl
  refine isTopologicallyPlanar_of_cutVertex_split (H := H') (V₁ := S1) (V₂ := Cᶜ) (x := v)
    ?_ ?_ ?_ h1_pl h2_pl
  · ext a
    simp only [S1, Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  · ext a
    simp only [S1, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha_v | haC, haN⟩
      · exact ha_v
      · exact (haN haC).elim
    · rintro rfl; exact ⟨Or.inl rfl, hnot⟩
  · intro a b hab ha ha_ne
    have haC : a ∈ C := ha.resolve_left ha_ne
    rcases hab with hH | hE
    · exact Or.inr (haC.trans hH.reachable)
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE.1 with ⟨_, hbv⟩ | ⟨hau, _⟩
      · exact Or.inl hbv
      · exact (hnot (hau ▸ haC)).elim

/-- On a connected finite graph `G` with strictly positive edge weights (`∀ e, 1 ≤ w e`), every
maximum-weight planar subgraph `H ≤ G` is automatically connected (`main.tex:341, 455`). -/
theorem connected_of_maxPlanarSubgraphWeight [Finite V] {G H : SimpleGraph V}
    {w : G.edgeSet → ℕ} (hG : G.Connected) (hw : ∀ e : G.edgeSet, 1 ≤ w e)
    (hHG : H ≤ G) (hpl : H.IsTopologicallyPlanar)
    (hopt : subgraphWeight G w H = maxPlanarSubgraphWeight G w) :
    H.Connected := by
  classical
  cases nonempty_fintype V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine @Connected.mk _ H (fun a b ↦ ?_) hG.nonempty
  by_contra hnot
  obtain ⟨p⟩ := hG a b
  have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Reachable u v := by
    have haux : ∀ {x y : V} (q : G.Walk x y), ¬ H.Reachable x y →
        ∃ u v : V, G.Adj u v ∧ ¬ H.Reachable u v := by
      intro x y q
      induction q with
      | nil => intro h; exact (h (Reachable.refl _)).elim
      | @cons x y z hxy q' ihq =>
        intro hnot'
        by_cases hreach : H.Reachable x y
        · exact ihq (fun hyz ↦ hnot' (hreach.trans hyz))
        · exact ⟨x, y, hxy, hreach⟩
    exact haux p hnot
  obtain ⟨u, v, huvG, hnot_uv⟩ := hex
  let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hH'_le : H' ≤ G := by
    intro x y hxy
    rcases hxy with hH | hE
    · exact hHG hH
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huvG
      · exact huvG.symm
  have hH'_pl : H'.IsTopologicallyPlanar := isTopologicallyPlanar_sup_bridge hpl hnot_uv
  have hle_max := subgraphWeight_le_maxPlanarSubgraphWeight w hH'_le hH'_pl
  have huv_notH : ¬ H.Adj u v := fun h ↦ hnot_uv h.reachable
  let e₀ : G.edgeSet := ⟨s(u, v), huvG⟩
  have hlt_w : subgraphWeight G w H < subgraphWeight G w H' := by
    have h1 := edgeWeightSum_eq_subgraphWeight G w (edgeSelectorOf_isBinary (G := G) H)
    have h2 := edgeWeightSum_eq_subgraphWeight G w (edgeSelectorOf_isBinary (G := G) H')
    rw [subgraphOf_edgeSelectorOf hHG] at h1
    rw [subgraphOf_edgeSelectorOf hH'_le] at h2
    have hlt_int :
        edgeWeightSum G w (edgeSelectorOf H) < edgeWeightSum G w (edgeSelectorOf H') := by
      rw [edgeWeightSum_eq_finsum, edgeWeightSum_eq_finsum, finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype]
      refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ _, ?_⟩
      · have hle_sel : edgeSelectorOf (G := G) H e ≤ edgeSelectorOf (G := G) H' e := by
          rcases (edgeSelectorOf_isBinary (G := G) H).eq_zero_or_one e with h0 | h1'
          · rw [h0]; exact (edgeSelectorOf_isBinary (G := G) H').nonneg e
          · have hmemH : e.1 ∈ H.edgeSet := (edgeSelectorOf_eq_one_iff H e).mp h1'
            have hmemH' : e.1 ∈ H'.edgeSet := by
              rcases e with ⟨e', he'⟩
              induction e' using Sym2.ind with
              | _ x y => exact Or.inl hmemH
            rw [h1', (edgeSelectorOf_eq_one_iff H' e).mpr hmemH']
        nlinarith [hw e]
      · have h0 : edgeSelectorOf (G := G) H e₀ = 0 :=
          (edgeSelectorOf_eq_zero_iff H e₀).mpr huv_notH
        have h1' : edgeSelectorOf (G := G) H' e₀ = 1 :=
          (edgeSelectorOf_eq_one_iff H' e₀).mpr (Or.inr ⟨Set.mem_singleton _, huvG.ne⟩)
        rw [h0, h1']; have := hw e₀; omega
    omega
  omega

/-- On a connected finite graph `G` with nonnegative edge weights `w : G.edgeSet → ℕ`, there
exists a connected maximum-weight planar subgraph `H ≤ G` achieving
`maxPlanarSubgraphWeight G w`. -/
private lemma exists_connected_planar_subgraph_eq_maxPlanarSubgraphWeight [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (w : G.edgeSet → ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Connected ∧ H.IsTopologicallyPlanar ∧
      subgraphWeight G w H = maxPlanarSubgraphWeight G w := by
  classical
  cases nonempty_fintype V
  have haux : ∀ k : ℕ, ∀ H : SimpleGraph V, H ≤ G → H.IsTopologicallyPlanar →
      subgraphWeight G w H = maxPlanarSubgraphWeight G w →
      G.edgeSet.ncard - H.edgeSet.ncard = k →
      ∃ H' : SimpleGraph V, H' ≤ G ∧ H'.Connected ∧ H'.IsTopologicallyPlanar ∧
        subgraphWeight G w H' = maxPlanarSubgraphWeight G w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro H hHG hpl hopt hk
      by_cases hconn : H.Connected
      · exact ⟨H, hHG, hconn, hpl, hopt⟩
      · have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Reachable u v := by
          have hex_uv : ∃ a b : V, ¬ H.Reachable a b := by
            by_contra hall
            push Not at hall
            exact hconn (@Connected.mk _ H hall hG.nonempty)
          obtain ⟨a, b, hab⟩ := hex_uv
          obtain ⟨p⟩ := hG a b
          have hwalk : ∀ {x y : V} (q : G.Walk x y), ¬ H.Reachable x y →
              ∃ u v : V, G.Adj u v ∧ ¬ H.Reachable u v := by
            intro x y q
            induction q with
            | nil => intro h; exact (h (Reachable.refl _)).elim
            | @cons x y z hxy q' ihq =>
              intro hnot'
              by_cases hreach : H.Reachable x y
              · exact ihq (fun hyz ↦ hnot' (hreach.trans hyz))
              · exact ⟨x, y, hxy, hreach⟩
          exact hwalk p hab
        obtain ⟨u, v, huvG, hnot_uv⟩ := hex
        let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hH'_le : H' ≤ G := by
          intro x y hxy
          rcases hxy with hH | hE
          · exact hHG hH
          · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
            rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huvG
            · exact huvG.symm
        have hH'_pl : H'.IsTopologicallyPlanar := isTopologicallyPlanar_sup_bridge hpl hnot_uv
        have hH'_opt : subgraphWeight G w H' = maxPlanarSubgraphWeight G w := by
          apply le_antisymm (subgraphWeight_le_maxPlanarSubgraphWeight w hH'_le hH'_pl)
          rw [← hopt]
          exact subgraphWeight_mono w le_sup_left
        have hsub : H.edgeSet ⊂ H'.edgeSet := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono le_sup_left, fun hEq ↦ ?_⟩
          have hmem : s(u, v) ∈ H'.edgeSet := Or.inr ⟨Set.mem_singleton _, huvG.ne⟩
          rw [← hEq] at hmem
          exact hnot_uv (show H.Adj u v from hmem).reachable
        have hlt_card : H.edgeSet.ncard < H'.edgeSet.ncard :=
          Set.ncard_lt_ncard hsub (Set.toFinite _)
        have hle_card : H'.edgeSet.ncard ≤ G.edgeSet.ncard :=
          Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hH'_le) (Set.toFinite _)
        have hk' : G.edgeSet.ncard - H'.edgeSet.ncard < k := by omega
        exact ih _ hk' H' hH'_le hH'_pl hH'_opt rfl
  obtain ⟨H, hHG, hpl, hopt⟩ := exists_planar_subgraph_eq_maxPlanarSubgraphWeight G w
  exact haux _ H hHG hpl hopt rfl

/-- **Unified Maximum Planar Subgraph Equivalence Across All Four Models** (`arXiv:1804.07143`,
Sections 2–5): for any connected finite graph `G` on `|V| ≥ 3` vertices with edge weights
`w : G.edgeSet → ℕ`, root `root : V`, face budget `fBar ≥ 2|V| - 4`, and per-vertex strict total
adjacency order `ltAdj` on `V`, all four ILP formulations — Kuratowski, Connected Facial Walks,
Schnyder Orders (with or without `(2c)`), and Left-Right Coloring (with `(3l)–(3m)`, and with or
without optional `(3j)–(3k)` and `(3n)`) — have the exact same upper bound
`maxPlanarSubgraphWeight G w` and each attains `maxPlanarSubgraphWeight G w`. -/
theorem mps_models_equivalent [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℕ)
    (hG : G.Connected) (hV : 3 ≤ Nat.card V)
    (root : V) (fBar : ℕ) (hfBar : 2 * Nat.card V - 4 ≤ fBar)
    (ltAdj : V → V → V → Prop) [∀ u, IsStrictTotalOrder V (ltAdj u)] :
    (∀ s, KuratowskiILPFeasible G s → edgeWeightSum G w s ≤ maxPlanarSubgraphWeight G w) ∧
    (∀ s x c p, FacialWalksCore G fBar s x c p → (subgraphOf G s).Connected →
      edgeWeightSum G w s ≤ maxPlanarSubgraphWeight G w) ∧
    (∀ s t a, SchnyderILPCore G s t a → edgeWeightSum G w s ≤ maxPlanarSubgraphWeight G w) ∧
    (∀ s t ℓ rCol, LRCTreeCore G s t ℓ → LRCRootInDeg G root t →
      LRCColoringConstraints G s t ℓ rCol →
      edgeWeightSum G w s ≤ maxPlanarSubgraphWeight G w) ∧
    (∃ s : G.edgeSet → ℤ,
      edgeWeightSum G w s = maxPlanarSubgraphWeight G w ∧
      KuratowskiILPFeasible G s ∧
      (∃ x c p, FacialWalksCore G fBar s x c p ∧ (subgraphOf G s).Connected ∧
        FacialWalksFacesDesc x) ∧
      (∃ t a, SchnyderILPCore G s t a ∧ SchnyderILPIntersect t) ∧
      (∃ t ℓ rCol, LRCTreeCore G s t ℓ ∧ LRCRootInDeg G root t ∧
        LRCColoringConstraints G s t ℓ rCol ∧ LRCBlueSymBreak G s t rCol ∧
        LRCDFS G s t ℓ ltAdj)) := by
  refine ⟨(kuratowskiILP_maxWeight_eq G w).1, ?_, ?_, ?_, ?_⟩
  · intro s x c p hfw hconn
    have hs : IsBinary s := hfw.isBinary_s
    have hpl := facialWalks_sound_of_connected hfw hconn hV
    rw [edgeWeightSum_eq_subgraphWeight G w hs]
    exact_mod_cast subgraphWeight_le_maxPlanarSubgraphWeight w (subgraphOf_le G s) hpl
  · intro s t a hsch
    obtain ⟨hs, hpl⟩ := (schnyderILP_iff_isTopologicallyPlanar G s).mp ⟨t, a, hsch⟩
    rw [edgeWeightSum_eq_subgraphWeight G w hs]
    exact_mod_cast subgraphWeight_le_maxPlanarSubgraphWeight w (subgraphOf_le G s) hpl
  · intro s t ℓ rCol hcore hr hcolC
    obtain ⟨hs, _, hpl⟩ := (lrcILP_iff_connected_isTopologicallyPlanar G root s).mp
      ⟨t, ℓ, rCol, hcore, hr, hcolC⟩
    rw [edgeWeightSum_eq_subgraphWeight G w hs]
    exact_mod_cast subgraphWeight_le_maxPlanarSubgraphWeight w (subgraphOf_le G s) hpl
  · obtain ⟨H, hHG, hconn, hpl, hopt⟩ :=
      exists_connected_planar_subgraph_eq_maxPlanarSubgraphWeight hG w
    let s := edgeSelectorOf (G := G) H
    have hs : IsBinary s := edgeSelectorOf_isBinary H
    have hsub : subgraphOf G s = H := subgraphOf_edgeSelectorOf hHG
    have hconn_s : (subgraphOf G s).Connected := hsub ▸ hconn
    have hpl_s : (subgraphOf G s).IsTopologicallyPlanar := hsub ▸ hpl
    refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
    · rw [edgeWeightSum_eq_subgraphWeight G w hs, hsub, hopt]
    · exact (kuratowskiILP_iff_isTopologicallyPlanar hs).mpr hpl_s
    · obtain ⟨x, c, p, hfw, hdesc, _⟩ :=
        facialWalks_complete_of_connected hs hconn_s hpl_s hV hfBar
      exact ⟨x, c, p, hfw, hconn_s, hdesc⟩
    · exact (schnyderILP_with_intersect_iff_isTopologicallyPlanar G s).mpr ⟨hs, hpl_s⟩
    · exact (lrcILP_full_iff_connected_isTopologicallyPlanar G root s ltAdj).mpr
        ⟨hs, hconn_s, hpl_s⟩

end UnifiedMPS

end Papers.arxiv_1804_07143
