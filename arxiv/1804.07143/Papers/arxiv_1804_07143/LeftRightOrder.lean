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
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_1804_07143.LeftRightReduction
public import Papers.arxiv_1804_07143.LeftRightTheory

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 5 (Item Ordering): Vertex Item Ranking for 2-Connected LR Colorings

This module develops the local item-ranking machinery at each non-root vertex `v ≠ r` of a
2-connected Trémaux tree (`IsTwoConnTremaux`) equipped with a valid Left-Right `2`-coloring
(`IsValidLRColoring`), used to construct a noncrossing planar Euler tour in
`LeftRightEmbedding.lean`:

* `LRTopEdge`, `LRChildOf`, `LRItem`: the items ordered around a non-root vertex `v ≠ r` (top darts
  terminating at `v` and child subtrees of `v`).
* `lrRetFinset`: return cotree edges associated with each item (always nonempty by 2-connectivity).
* `lrItemRank`: an explicit `ℕ`-valued 3-class rank function `(Left, Middle, Right)` satisfying
  every local noncrossing requirement (`lrItemRank_lt_of_sameSrc`, `lrItemRank_lt_of_ltSrc_left`,
  `lrItemRank_lt_of_ltSrc_right`) derived directly from P1, P2, P3, and 2-connectivity.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

section ItemRanking

variable {V : Type*}

/-- Cotree edges terminating at `v` (`tgt e = v`). -/
abbrev LRTopEdge {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) (v : V) :=
  { e : H.edgeSet // e.1 ∉ T.edgeSet ∧ tremauxTgt hTr e = v }

/-- Children of `v` in the rooted tree `(T, r)`. -/
abbrev LRChildOf {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :=
  { c : V // hT.IsChild r v c }

/-- Items ordered around a non-root vertex `v ≠ r`: top darts at `v` and children of `v`. -/
abbrev LRItem {H T : SimpleGraph V} {r : V} (hTr : IsTremauxTree H r T) (v : V) :=
  LRTopEdge hTr v ⊕ LRChildOf hTr.isTree r v

/-- In a finite rooted tree `(T, r)`, every vertex has `T.dist r u < Fintype.card V`. -/
theorem treeDist_lt_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r u : V) :
    T.dist r u < Fintype.card V := by
  have hlen : (hT.uniquePath r u).support.length = T.dist r u + 1 := by
    rw [Walk.length_support, hT.uniquePath_length_eq_dist]
  have hle : (hT.uniquePath r u).support.length ≤ Fintype.card V :=
    (hT.uniquePath_isPath r u).support_nodup.length_le_card
  omega

/-- On the ancestor chain of a vertex `v`, strict ancestor order is equivalent to strict root
distance inequality. -/
theorem treeLt_iff_dist_lt_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {r u w v : V}
    (hu : hT.IsAncestor r u v) (hw : hT.IsAncestor r w v) :
    TreeLt hT r u w ↔ T.dist r u < T.dist r w := by
  constructor
  · intro hlt
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hlt.isAncestor
    have hpos : 0 < T.dist u w := by
      by_contra h0
      have hd0 : T.dist u w = 0 := by omega
      exact hlt.ne ((T.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
        (not_not.mpr (hT.connected u w)))
    omega
  · intro hlt
    rcases isAncestor_total_of_isAncestor hT hu hw with h1 | h2
    · exact (treeLt_iff hT).mpr ⟨h1, fun hEq ↦ by subst hEq; omega⟩
    · have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp h2
      omega

/-- On the ancestor chain of `v`, equal root distance implies vertex equality. -/
theorem eq_of_dist_eq_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {r u w v : V}
    (hu : hT.IsAncestor r u v) (hw : hT.IsAncestor r w v) (hd : T.dist r u = T.dist r w) :
    u = w := by
  rcases isAncestor_total_of_isAncestor hT hu hw with h1 | h2
  · by_contra hne
    have := (treeLt_iff_dist_lt_of_isAncestor hT hu hw).mp ((treeLt_iff hT).mpr ⟨h1, hne⟩)
    omega
  · by_contra hne
    have := (treeLt_iff_dist_lt_of_isAncestor hT hw hu).mp ((treeLt_iff hT).mpr ⟨h2, Ne.symm hne⟩)
    omega

/-- The finite set of return cotree edges associated with an item `X : LRItem hTr v`. -/
noncomputable def lrRetFinset [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (v : V) (X : LRItem hTr v) : Finset H.edgeSet := by
  classical
  have : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  exact match X with
  | Sum.inl e => {e.1}
  | Sum.inr c =>
    Finset.univ.filter fun e ↦
      e.1 ∉ T.edgeSet ∧ hTr.isTree.IsAncestor r c.1 (tremauxTgt hTr e) ∧
        TreeLt hTr.isTree r (tremauxSrc hTr e) v

theorem mem_lrRetFinset_inl [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {v : V} (e : LRTopEdge hTr v) (f : H.edgeSet) :
    f ∈ lrRetFinset hTr v (Sum.inl e) ↔ f = e.1 := by
  classical
  simp only [lrRetFinset, Finset.mem_singleton]

theorem mem_lrRetFinset_inr [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {v : V} (c : LRChildOf hTr.isTree r v) (f : H.edgeSet) :
    f ∈ lrRetFinset hTr v (Sum.inr c) ↔
      f.1 ∉ T.edgeSet ∧ hTr.isTree.IsAncestor r c.1 (tremauxTgt hTr f) ∧
        TreeLt hTr.isTree r (tremauxSrc hTr f) v := by
  classical
  simp only [lrRetFinset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem lrRetFinset_cotree [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {v : V} {X : LRItem hTr v} {e : H.edgeSet}
    (he : e ∈ lrRetFinset hTr v X) : e.1 ∉ T.edgeSet := by
  cases X with
  | inl f => rw [(mem_lrRetFinset_inl hTr f e).mp he]; exact f.2.1
  | inr c => exact ((mem_lrRetFinset_inr hTr c e).mp he).1

theorem lrRetFinset_src_lt [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {v : V} {X : LRItem hTr v} {e : H.edgeSet}
    (he : e ∈ lrRetFinset hTr v X) : TreeLt hTr.isTree r (tremauxSrc hTr e) v := by
  cases X with
  | inl f =>
    rw [(mem_lrRetFinset_inl hTr f e).mp he]
    have h := tremauxSrc_lt_tgt hTr f.1
    rwa [f.2.2] at h
  | inr c => exact ((mem_lrRetFinset_inr hTr c e).mp he).2.2

theorem lrRetFinset_tgt_anc [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {v : V} {X : LRItem hTr v} {e : H.edgeSet}
    (he : e ∈ lrRetFinset hTr v X) : hTr.isTree.IsAncestor r v (tremauxTgt hTr e) := by
  cases X with
  | inl f =>
    rw [(mem_lrRetFinset_inl hTr f e).mp he, f.2.2]
    exact hTr.isTree.isAncestor_refl r v
  | inr c =>
    exact hTr.isTree.isAncestor_trans c.2.isAncestor ((mem_lrRetFinset_inr hTr c e).mp he).2.1

theorem lrRetFinset_nonempty [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : (lrRetFinset hTr v X).Nonempty := by
  cases X with
  | inl f => exact ⟨f.1, (mem_lrRetFinset_inl hTr f f.1).mpr rfl⟩
  | inr c =>
    obtain ⟨e, hcot, hanc, hlt⟩ := ((isTwoConnTremaux_iff hTr).mp h2c).2 v c.1 hv c.2
    exact ⟨e, (mem_lrRetFinset_inr hTr c e).mpr ⟨hcot, hanc, hlt⟩⟩

theorem treeMeet_of_lrRetFinset_ne [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {v : V} {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e f : H.edgeSet} (he : e ∈ lrRetFinset hTr v X) (hf : f ∈ lrRetFinset hTr v Y) :
    treeMeet hTr.isTree r (tremauxTgt hTr e) (tremauxTgt hTr f) = v := by
  have hT := hTr.isTree
  apply hT.isAncestor_antisymm
  · cases X with
    | inl ex =>
      rw [(mem_lrRetFinset_inl hTr ex e).mp he, ex.2.2]
      exact treeMeet_isAncestor_left hT r v _
    | inr cx =>
      cases Y with
      | inl ey =>
        rw [(mem_lrRetFinset_inl hTr ey f).mp hf, ey.2.2]
        exact treeMeet_isAncestor_right hT r _ v
      | inr cy =>
        have hcne : cx.1 ≠ cy.1 := fun h ↦ hXY (congrArg Sum.inr (Subtype.ext h))
        set m := treeMeet hT r (tremauxTgt hTr e) (tremauxTgt hTr f)
        have hvm : hT.IsAncestor r v m :=
          (isAncestor_treeMeet_iff hT).mpr
            ⟨lrRetFinset_tgt_anc hTr he, lrRetFinset_tgt_anc hTr hf⟩
        by_contra hnot
        have hmv_ne : m ≠ v := fun h ↦ hnot (h ▸ hT.isAncestor_refl r v)
        obtain ⟨c', ⟨hc', hc'm⟩, -⟩ :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hvm, hmv_ne⟩
        have hcx_e := ((mem_lrRetFinset_inr hTr cx e).mp he).2.1
        have hcy_f := ((mem_lrRetFinset_inr hTr cy f).mp hf).2.1
        have hc'_e : hT.IsAncestor r c' (tremauxTgt hTr e) :=
          hT.isAncestor_trans hc'm (treeMeet_isAncestor_left hT r _ _)
        have hc'_f : hT.IsAncestor r c' (tremauxTgt hTr f) :=
          hT.isAncestor_trans hc'm (treeMeet_isAncestor_right hT r _ _)
        have huniq_e := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hT.isAncestor_trans cx.2.isAncestor hcx_e,
           fun h ↦ cx.2.ne (hT.isAncestor_antisymm cx.2.isAncestor (h ▸ hcx_e))⟩
        have huniq_f := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hT.isAncestor_trans cy.2.isAncestor hcy_f,
           fun h ↦ cy.2.ne (hT.isAncestor_antisymm cy.2.isAncestor (h ▸ hcy_f))⟩
        have heq1 : c' = cx.1 := by
          obtain ⟨u, _, hu⟩ := huniq_e
          exact (hu c' ⟨hc', hc'_e⟩).trans (hu cx.1 ⟨cx.2, hcx_e⟩).symm
        have heq2 : c' = cy.1 := by
          obtain ⟨u, _, hu⟩ := huniq_f
          exact (hu c' ⟨hc', hc'_f⟩).trans (hu cy.1 ⟨cy.2, hcy_f⟩).symm
        exact hcne (heq1.symm.trans heq2)
  · exact (isAncestor_treeMeet_iff hT).mpr
      ⟨lrRetFinset_tgt_anc hTr he, lrRetFinset_tgt_anc hTr hf⟩

/-- Minimum root-distance of return sources in `lrRetFinset hTr v X`. -/
noncomputable def lrLowOf [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : ℕ := by
  classical
  exact ((lrRetFinset hTr v X).image fun e ↦ T.dist r (tremauxSrc hTr e)).min'
    ((lrRetFinset_nonempty h2c hv X).image _)

/-- Maximum root-distance of return sources in `lrRetFinset hTr v X`. -/
noncomputable def lrHighOf [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : ℕ := by
  classical
  exact ((lrRetFinset hTr v X).image fun e ↦ T.dist r (tremauxSrc hTr e)).max'
    ((lrRetFinset_nonempty h2c hv X).image _)

private lemma lrLowOf_le [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    {X : LRItem hTr v} {e : H.edgeSet} (he : e ∈ lrRetFinset hTr v X) :
    lrLowOf h2c hv X ≤ T.dist r (tremauxSrc hTr e) := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)

private lemma exists_mem_lrRetFinset_eq_low [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) :
    ∃ e ∈ lrRetFinset hTr v X, T.dist r (tremauxSrc hTr e) = lrLowOf h2c hv X := by
  classical
  have hmem := Finset.min'_mem ((lrRetFinset hTr v X).image fun e ↦ T.dist r (tremauxSrc hTr e))
    ((lrRetFinset_nonempty h2c hv X).image _)
  exact Finset.mem_image.mp hmem

private lemma le_lrHighOf [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    {X : LRItem hTr v} {e : H.edgeSet} (he : e ∈ lrRetFinset hTr v X) :
    T.dist r (tremauxSrc hTr e) ≤ lrHighOf h2c hv X := by
  classical
  exact Finset.le_max' ((lrRetFinset hTr v X).image fun f ↦ T.dist r (tremauxSrc hTr f)) _
    (Finset.mem_image_of_mem _ he)

private lemma exists_mem_lrRetFinset_eq_high [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) :
    ∃ e ∈ lrRetFinset hTr v X, T.dist r (tremauxSrc hTr e) = lrHighOf h2c hv X := by
  classical
  have hmem := Finset.max'_mem ((lrRetFinset hTr v X).image fun e ↦ T.dist r (tremauxSrc hTr e))
    ((lrRetFinset_nonempty h2c hv X).image _)
  exact Finset.mem_image.mp hmem

private lemma lrLowOf_lt_card [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : lrLowOf h2c hv X < Fintype.card V := by
  obtain ⟨e, _, he⟩ := exists_mem_lrRetFinset_eq_low h2c hv X
  rw [← he]; exact treeDist_lt_card hTr.isTree r _

private lemma lrHighOf_lt_card [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : lrHighOf h2c hv X < Fintype.card V := by
  obtain ⟨e, _, he⟩ := exists_mem_lrRetFinset_eq_high h2c hv X
  rw [← he]; exact treeDist_lt_card hTr.isTree r _

/-- **(L-P1)** For distinct items `X ≠ Y`, any two returns of `X` strictly above a return `f` of `Y`
receive the same color. -/
private lemma col_eq_of_ret_above_other [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e₁ e₂ f : H.edgeSet} (he₁ : e₁ ∈ lrRetFinset hTr v X) (he₂ : e₂ ∈ lrRetFinset hTr v X)
    (hf : f ∈ lrRetFinset hTr v Y)
    (hd1 : T.dist r (tremauxSrc hTr f) < T.dist r (tremauxSrc hTr e₁))
    (hd2 : T.dist r (tremauxSrc hTr f) < T.dist r (tremauxSrc hTr e₂)) :
    col e₁ = col e₂ := by
  have hT := hTr.isTree
  cases X with
  | inl ex =>
    rw [(mem_lrRetFinset_inl hTr ex e₁).mp he₁, (mem_lrRetFinset_inl hTr ex e₂).mp he₂]
  | inr cx =>
    have hP1_ord : ∀ a b : H.edgeSet, a ∈ lrRetFinset hTr v (Sum.inr cx) →
        b ∈ lrRetFinset hTr v (Sum.inr cx) →
        T.dist r (tremauxSrc hTr f) < T.dist r (tremauxSrc hTr a) →
        T.dist r (tremauxSrc hTr a) ≤ T.dist r (tremauxSrc hTr b) → col a = col b := by
      intro a b ha hb hfa hab
      have hsf_a : TreeLt hT r (tremauxSrc hTr f) (tremauxSrc hTr a) :=
        (treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr hf).isAncestor
          (lrRetFinset_src_lt hTr ha).isAncestor).mpr hfa
      have hsa_b : hT.IsAncestor r (tremauxSrc hTr a) (tremauxSrc hTr b) := by
        by_cases heq : T.dist r (tremauxSrc hTr a) = T.dist r (tremauxSrc hTr b)
        · rw [eq_of_dist_eq_of_isAncestor hT (lrRetFinset_src_lt hTr ha).isAncestor
            (lrRetFinset_src_lt hTr hb).isAncestor heq]
          exact hT.isAncestor_refl r _
        · exact ((treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr ha).isAncestor
            (lrRetFinset_src_lt hTr hb).isAncestor).mpr (by omega)).isAncestor
      have hm2_anc : hT.IsAncestor r cx.1 (treeMeet hT r (tremauxTgt hTr a) (tremauxTgt hTr b)) :=
        (isAncestor_treeMeet_iff hT).mpr
          ⟨((mem_lrRetFinset_inr hTr cx a).mp ha).2.1, ((mem_lrRetFinset_inr hTr cx b).mp hb).2.1⟩
      have hm3_eq : treeMeet hT r (tremauxTgt hTr a)
          (treeMeet hT r (tremauxTgt hTr b) (tremauxTgt hTr f)) = v := by
        rw [treeMeet_of_lrRetFinset_ne hTr hXY hb hf]
        exact hT.isAncestor_antisymm (treeMeet_isAncestor_right hT r _ v)
          ((isAncestor_treeMeet_iff hT).mpr ⟨lrRetFinset_tgt_anc hTr ha, hT.isAncestor_refl r v⟩)
      have hv_lt_m2 : TreeLt hT r v (treeMeet hT r (tremauxTgt hTr a) (tremauxTgt hTr b)) :=
        (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cx.2.isAncestor hm2_anc,
          fun h ↦ cx.2.ne (hT.isAncestor_antisymm cx.2.isAncestor (h ▸ hm2_anc))⟩
      refine ((isValidLRColoring_iff hTr col).mp hcol).1 a b ((isTAlike_iff hTr).mpr
        ⟨lrRetFinset_cotree hTr ha, lrRetFinset_cotree hTr hb, f, lrRetFinset_cotree hTr hf,
          hsf_a, hsa_b, ?_, ?_⟩)
      · rw [hm3_eq]; exact lrRetFinset_src_lt hTr hb
      · rw [hm3_eq]; exact hv_lt_m2
    rcases le_total (T.dist r (tremauxSrc hTr e₁)) (T.dist r (tremauxSrc hTr e₂)) with hle | hle
    · exact hP1_ord e₁ e₂ he₁ he₂ hd1 hle
    · exact (hP1_ord e₂ e₁ he₂ he₁ hd2 hle).symm

/-- **(L-P2)** If `f₁, f₂ ∈ Ret(Y)` straddle `e ∈ Ret(X)` (`depth(src f₁) < depth(src e) <
depth(src f₂)`), then `col e ≠ col f₂`. -/
private lemma col_ne_of_straddle [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e f₁ f₂ : H.edgeSet} (he : e ∈ lrRetFinset hTr v X)
    (hf₁ : f₁ ∈ lrRetFinset hTr v Y) (hf₂ : f₂ ∈ lrRetFinset hTr v Y)
    (hd1 : T.dist r (tremauxSrc hTr f₁) < T.dist r (tremauxSrc hTr e))
    (hd2 : T.dist r (tremauxSrc hTr e) < T.dist r (tremauxSrc hTr f₂)) :
    col e ≠ col f₂ := by
  have hT := hTr.isTree
  cases Y with
  | inl ey =>
    have h1 := (mem_lrRetFinset_inl hTr ey f₁).mp hf₁
    have h2 := (mem_lrRetFinset_inl hTr ey f₂).mp hf₂
    rw [h1] at hd1; rw [h2] at hd2; omega
  | inr cy =>
    have hsf1_e : TreeLt hT r (tremauxSrc hTr f₁) (tremauxSrc hTr e) :=
      (treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr hf₁).isAncestor
        (lrRetFinset_src_lt hTr he).isAncestor).mpr hd1
    have hse_f2 : TreeLt hT r (tremauxSrc hTr e) (tremauxSrc hTr f₂) :=
      (treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr he).isAncestor
        (lrRetFinset_src_lt hTr hf₂).isAncestor).mpr hd2
    have hm_f2f1 : hT.IsAncestor r cy.1
        (treeMeet hT r (tremauxTgt hTr f₂) (tremauxTgt hTr f₁)) :=
      (isAncestor_treeMeet_iff hT).mpr
        ⟨((mem_lrRetFinset_inr hTr cy f₂).mp hf₂).2.1,
         ((mem_lrRetFinset_inr hTr cy f₁).mp hf₁).2.1⟩
    have hm3_eq : treeMeet hT r (tremauxTgt hTr e)
        (treeMeet hT r (tremauxTgt hTr f₂) (tremauxTgt hTr f₁)) = v := by
      rw [← treeMeet_assoc, treeMeet_of_lrRetFinset_ne hTr hXY he hf₂]
      exact hT.isAncestor_antisymm (treeMeet_isAncestor_left hT r v _)
        ((isAncestor_treeMeet_iff hT).mpr ⟨hT.isAncestor_refl r v, lrRetFinset_tgt_anc hTr hf₁⟩)
    have hv_lt_m : TreeLt hT r v (treeMeet hT r (tremauxTgt hTr f₂) (tremauxTgt hTr f₁)) :=
      (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cy.2.isAncestor hm_f2f1,
        fun h ↦ cy.2.ne (hT.isAncestor_antisymm cy.2.isAncestor (h ▸ hm_f2f1))⟩
    refine ((isValidLRColoring_iff hTr col).mp hcol).2 e f₂
      ((isTOpposite_iff hTr).mpr (Or.inl ((isTOppositeP2_iff hTr).mpr
        ⟨lrRetFinset_cotree hTr he, lrRetFinset_cotree hTr hf₂, f₁, lrRetFinset_cotree hTr hf₁,
          hsf1_e, hse_f2, ?_, ?_⟩)))
    · rw [hm3_eq]; exact lrRetFinset_src_lt hTr hf₂
    · rw [hm3_eq]; exact hv_lt_m

/-- **(L-P3)** If `e₁, e₂ ∈ Ret(X)` and `f₁, f₂ ∈ Ret(Y)` satisfy `depth(src e₁) = depth(src f₁) <
depth(src e₂) = depth(src f₂)`, then `col e₂ ≠ col f₂`. -/
private lemma col_ne_of_double_equal [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e₁ e₂ f₁ f₂ : H.edgeSet} (he₁ : e₁ ∈ lrRetFinset hTr v X) (he₂ : e₂ ∈ lrRetFinset hTr v X)
    (hf₁ : f₁ ∈ lrRetFinset hTr v Y) (hf₂ : f₂ ∈ lrRetFinset hTr v Y)
    (h1 : T.dist r (tremauxSrc hTr e₁) = T.dist r (tremauxSrc hTr f₁))
    (h2 : T.dist r (tremauxSrc hTr e₂) = T.dist r (tremauxSrc hTr f₂))
    (hlt : T.dist r (tremauxSrc hTr e₁) < T.dist r (tremauxSrc hTr e₂)) :
    col e₂ ≠ col f₂ := by
  have hT := hTr.isTree
  cases X with
  | inl ex =>
    rw [(mem_lrRetFinset_inl hTr ex e₁).mp he₁, (mem_lrRetFinset_inl hTr ex e₂).mp he₂] at hlt
    omega
  | inr cx =>
    cases Y with
    | inl ey =>
      rw [(mem_lrRetFinset_inl hTr ey f₁).mp hf₁] at h1
      rw [(mem_lrRetFinset_inl hTr ey f₂).mp hf₂] at h2
      omega
    | inr cy =>
      have hsrc1 : tremauxSrc hTr e₁ = tremauxSrc hTr f₁ :=
        eq_of_dist_eq_of_isAncestor hT (lrRetFinset_src_lt hTr he₁).isAncestor
          (lrRetFinset_src_lt hTr hf₁).isAncestor h1
      have hsrc2 : tremauxSrc hTr e₂ = tremauxSrc hTr f₂ :=
        eq_of_dist_eq_of_isAncestor hT (lrRetFinset_src_lt hTr he₂).isAncestor
          (lrRetFinset_src_lt hTr hf₂).isAncestor h2
      have hsrc_lt : TreeLt hT r (tremauxSrc hTr e₁) (tremauxSrc hTr e₂) :=
        (treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr he₁).isAncestor
          (lrRetFinset_src_lt hTr he₂).isAncestor).mpr hlt
      have hm2 : treeMeet hT r (tremauxTgt hTr e₂) (tremauxTgt hTr f₂) = v :=
        treeMeet_of_lrRetFinset_ne hTr hXY he₂ hf₂
      have hm_e : hT.IsAncestor r cx.1 (treeMeet hT r (tremauxTgt hTr e₂) (tremauxTgt hTr e₁)) :=
        (isAncestor_treeMeet_iff hT).mpr
          ⟨((mem_lrRetFinset_inr hTr cx e₂).mp he₂).2.1,
           ((mem_lrRetFinset_inr hTr cx e₁).mp he₁).2.1⟩
      have hm_f : hT.IsAncestor r cy.1 (treeMeet hT r (tremauxTgt hTr f₂) (tremauxTgt hTr f₁)) :=
        (isAncestor_treeMeet_iff hT).mpr
          ⟨((mem_lrRetFinset_inr hTr cy f₂).mp hf₂).2.1,
           ((mem_lrRetFinset_inr hTr cy f₁).mp hf₁).2.1⟩
      refine ((isValidLRColoring_iff hTr col).mp hcol).2 e₂ f₂
        ((isTOpposite_iff hTr).mpr (Or.inr ((isTOppositeP3_iff hTr).mpr
          ⟨lrRetFinset_cotree hTr he₂, lrRetFinset_cotree hTr hf₂, e₁, f₁,
            lrRetFinset_cotree hTr he₁, lrRetFinset_cotree hTr hf₁, hsrc1, hsrc_lt, hsrc2,
            ?_, ?_, ?_⟩)))
      · rw [hm2]; exact lrRetFinset_src_lt hTr he₂
      · rw [hm2]
        exact (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cx.2.isAncestor hm_e,
          fun h ↦ cx.2.ne (hT.isAncestor_antisymm cx.2.isAncestor (h ▸ hm_e))⟩
      · rw [hm2]
        exact (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cy.2.isAncestor hm_f,
          fun h ↦ cy.2.ne (hT.isAncestor_antisymm cy.2.isAncestor (h ▸ hm_f))⟩

/-- **(L-C2)** If `dMin > 0` is a lower bound on the return depth over all items at `v`, then any
two return edges (from the same or distinct items at `v`) whose sources both lie at depth `dMin`
receive the same color. -/
private lemma col_eq_at_dMin_of_dMin_pos [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} {dMin : ℕ} (hdMin_pos : 0 < dMin)
    (hdMin_le : ∀ Z : LRItem hTr v, ∀ f ∈ lrRetFinset hTr v Z,
      dMin ≤ T.dist r (tremauxSrc hTr f))
    {X Y : LRItem hTr v} {a b : H.edgeSet}
    (ha : a ∈ lrRetFinset hTr v X) (hb : b ∈ lrRetFinset hTr v Y)
    (ha_d : T.dist r (tremauxSrc hTr a) = dMin)
    (hb_d : T.dist r (tremauxSrc hTr b) = dMin) :
    col a = col b := by
  have hT := hTr.isTree
  set s := tremauxSrc hTr a
  have hsb : tremauxSrc hTr b = s :=
    eq_of_dist_eq_of_isAncestor hT (lrRetFinset_src_lt hTr hb).isAncestor
      (lrRetFinset_src_lt hTr ha).isAncestor (hb_d.trans ha_d.symm)
  have hs_ne_r : s ≠ r := fun hr ↦ by rw [hr, T.dist_self] at ha_d; omega
  have hs_lt_v : TreeLt hT r s v := lrRetFinset_src_lt hTr ha
  obtain ⟨c_m, ⟨hc_m, hc_m_v⟩, -⟩ :=
    hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hs_lt_v.isAncestor, hs_lt_v.ne.symm⟩
  obtain ⟨gm, hgm_cot, hgm_anc, hgm_lt⟩ :=
    ((isTwoConnTremaux_iff hTr).mp h2c).2 s c_m hs_ne_r hc_m
  have hgm_not_v : ¬ hT.IsAncestor r v (tremauxTgt hTr gm) := by
    intro hanc
    have hgm_lt_v : TreeLt hT r (tremauxSrc hTr gm) v := hgm_lt.trans hs_lt_v
    have hle : dMin ≤ T.dist r (tremauxSrc hTr gm) := by
      by_cases heq : tremauxTgt hTr gm = v
      · exact hdMin_le (Sum.inl ⟨gm, hgm_cot, heq⟩) gm
          ((mem_lrRetFinset_inl hTr ⟨gm, hgm_cot, heq⟩ gm).mpr rfl)
      · obtain ⟨c, ⟨hc, hc_gm⟩, -⟩ :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hanc, heq⟩
        exact hdMin_le (Sum.inr ⟨c, hc⟩) gm
          ((mem_lrRetFinset_inr hTr ⟨c, hc⟩ gm).mpr ⟨hgm_cot, hc_gm, hgm_lt_v⟩)
    have hlt := (treeLt_iff_dist_lt_of_isAncestor hT hgm_lt_v.isAncestor hs_lt_v.isAncestor).mp
      hgm_lt
    omega
  set m2 := treeMeet hT r (tremauxTgt hTr a) (tremauxTgt hTr b)
  set m3 := treeMeet hT r (tremauxTgt hTr a) (treeMeet hT r (tremauxTgt hTr b) (tremauxTgt hTr gm))
  have hv_m2 : hT.IsAncestor r v m2 :=
    (isAncestor_treeMeet_iff hT).mpr ⟨lrRetFinset_tgt_anc hTr ha, lrRetFinset_tgt_anc hTr hb⟩
  have hcm_m3 : hT.IsAncestor r c_m m3 :=
    (isAncestor_treeMeet_iff hT).mpr
      ⟨hT.isAncestor_trans hc_m_v (lrRetFinset_tgt_anc hTr ha),
       (isAncestor_treeMeet_iff hT).mpr
         ⟨hT.isAncestor_trans hc_m_v (lrRetFinset_tgt_anc hTr hb), hgm_anc⟩⟩
  have hsb_lt_m3 : TreeLt hT r (tremauxSrc hTr b) m3 := by
    rw [hsb]
    exact (treeLt_iff hT).mpr ⟨hT.isAncestor_trans hc_m.isAncestor hcm_m3,
      fun h ↦ hc_m.ne (hT.isAncestor_antisymm hc_m.isAncestor (h ▸ hcm_m3))⟩
  have hm3_lt_m2 : TreeLt hT r m3 m2 := by
    have hm3_a : hT.IsAncestor r m3 (tremauxTgt hTr a) := treeMeet_isAncestor_left hT r _ _
    have hm2_a : hT.IsAncestor r m2 (tremauxTgt hTr a) := treeMeet_isAncestor_left hT r _ _
    have hnot_m2_m3 : ¬ hT.IsAncestor r m2 m3 := by
      intro hle
      have hm3_gm : hT.IsAncestor r m3 (tremauxTgt hTr gm) :=
        hT.isAncestor_trans (treeMeet_isAncestor_right hT r _ _)
          (treeMeet_isAncestor_right hT r _ _)
      exact hgm_not_v (hT.isAncestor_trans hv_m2 (hT.isAncestor_trans hle hm3_gm))
    rcases isAncestor_total_of_isAncestor hT hm3_a hm2_a with h1 | h2
    · exact (treeLt_iff hT).mpr ⟨h1, fun h ↦ hnot_m2_m3 (h ▸ hT.isAncestor_refl r m3)⟩
    · exact False.elim (hnot_m2_m3 h2)
  exact ((isValidLRColoring_iff hTr col).mp hcol).1 a b ((isTAlike_iff hTr).mpr
    ⟨lrRetFinset_cotree hTr ha, lrRetFinset_cotree hTr hb, gm, hgm_cot,
      hgm_lt, by rw [hsb]; exact hT.isAncestor_refl r s, hsb_lt_m3, hm3_lt_m2⟩)

/-- Global minimum return depth across all items at a non-root vertex `v ≠ r` (or `0` if empty). -/
noncomputable def lrDMin [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r) : ℕ := by
  classical
  have : Fintype (LRItem hTr v) := Fintype.ofFinite (LRItem hTr v)
  exact if hne : (Finset.univ : Finset (LRItem hTr v)).Nonempty then
    (Finset.univ.image (lrLowOf h2c hv)).min' (hne.image _)
  else 0

private lemma lrDMin_le_low [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : lrDMin h2c hv ≤ lrLowOf h2c hv X := by
  classical
  let : Fintype (LRItem hTr v) := Fintype.ofFinite (LRItem hTr v)
  have hne : (Finset.univ : Finset (LRItem hTr v)).Nonempty := ⟨X, Finset.mem_univ X⟩
  simp only [lrDMin, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ X))

private lemma lrDMin_le_ret [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (Z : LRItem hTr v) {f : H.edgeSet} (hf : f ∈ lrRetFinset hTr v Z) :
    lrDMin h2c hv ≤ T.dist r (tremauxSrc hTr f) :=
  le_trans (lrDMin_le_low h2c hv Z) (lrLowOf_le h2c hv hf)

private lemma exists_lrLowOf_eq_lrDMin [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X₀ : LRItem hTr v) : ∃ Z : LRItem hTr v, lrLowOf h2c hv Z = lrDMin h2c hv := by
  classical
  let : Fintype (LRItem hTr v) := Fintype.ofFinite (LRItem hTr v)
  have hne : (Finset.univ : Finset (LRItem hTr v)).Nonempty := ⟨X₀, Finset.mem_univ X₀⟩
  have hmem := Finset.min'_mem (Finset.univ.image (lrLowOf h2c hv)) (hne.image _)
  obtain ⟨Z, _, hZ⟩ := Finset.mem_image.mp hmem
  refine ⟨Z, ?_⟩
  simp only [lrDMin, hne, ↓reduceDIte]
  exact hZ

private def LRIsUniqueMin [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : Prop :=
  ∀ Z : LRItem hTr v, Z ≠ X → lrDMin h2c hv < lrLowOf h2c hv Z

private def LRIsAllDMin [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    (X : LRItem hTr v) : Prop :=
  ∀ e ∈ lrRetFinset hTr v X, T.dist r (tremauxSrc hTr e) = lrDMin h2c hv

private lemma exists_other_at_lrDMin [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr) {v : V} (hv : v ≠ r)
    {X : LRItem hTr v} (hnot : ¬ LRIsUniqueMin h2c hv X) :
    ∃ Z : LRItem hTr v, Z ≠ X ∧ ∃ f ∈ lrRetFinset hTr v Z,
      T.dist r (tremauxSrc hTr f) = lrDMin h2c hv := by
  unfold LRIsUniqueMin at hnot
  push Not at hnot
  obtain ⟨Z, hZX, hle⟩ := hnot
  have heq : lrLowOf h2c hv Z = lrDMin h2c hv :=
    le_antisymm hle (lrDMin_le_low h2c hv Z)
  obtain ⟨f, hf, hfd⟩ := exists_mem_lrRetFinset_eq_low h2c hv Z
  exact ⟨Z, hZX, f, hf, hfd.trans heq⟩

private lemma col_eq_above_lrDMin [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} (hv : v ≠ r) {X : LRItem hTr v} (hnot : ¬ LRIsUniqueMin h2c hv X)
    {e₁ e₂ : H.edgeSet} (he₁ : e₁ ∈ lrRetFinset hTr v X) (he₂ : e₂ ∈ lrRetFinset hTr v X)
    (h1 : lrDMin h2c hv < T.dist r (tremauxSrc hTr e₁))
    (h2 : lrDMin h2c hv < T.dist r (tremauxSrc hTr e₂)) :
    col e₁ = col e₂ := by
  obtain ⟨Z, hZX, f, hf, hfd⟩ := exists_other_at_lrDMin h2c hv hnot
  exact col_eq_of_ret_above_other hcol (Ne.symm hZX) he₁ he₂ hf (hfd ▸ h1) (hfd ▸ h2)

/-- Explicit `ℕ`-valued 3-class item rank at a non-root vertex `v ≠ r` of a 2-connected Trémaux
tree with valid LR coloring `col`:
* **Left** (`< M²`): non-unique-min items having a `false`-colored return strictly above `dMin`,
  ordered by decreasing `(lrLowOf, lrHighOf)`.
* **Middle** (`= M²`): unique-min items and items whose returns all sit at `dMin`.
* **Right** (`> M²`): non-unique-min items having a `true`-colored return strictly above `dMin`,
  ordered by increasing `(lrLowOf, lrHighOf)`. -/
noncomputable def lrItemRank [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) (X : LRItem hTr v) : ℕ := by
  classical
  let M := Fintype.card V
  let lo := lrLowOf h2c hv X
  let hi := lrHighOf h2c hv X
  exact if LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X then
    M * M
  else if ∃ e ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr e) ∧
      col e = false then
    (M - 1 - lo) * M + (M - 1 - hi)
  else
    M * M + 1 + lo * M + hi

private lemma lrItemRank_eq_mid [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) {X : LRItem hTr v}
    (hmid : LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X) :
    lrItemRank h2c col hv X = Fintype.card V * Fintype.card V := by
  classical
  simp only [lrItemRank, hmid, ↓reduceIte]

private lemma lrItemRank_eq_left [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) {X : LRItem hTr v}
    (hnotMid : ¬ (LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X))
    (hL : ∃ e ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr e) ∧
      col e = false) :
    lrItemRank h2c col hv X =
      (Fintype.card V - 1 - lrLowOf h2c hv X) * Fintype.card V +
        (Fintype.card V - 1 - lrHighOf h2c hv X) := by
  classical
  simp only [lrItemRank, hnotMid, hL, ↓reduceIte]

private lemma lrItemRank_eq_right [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) {X : LRItem hTr v}
    (hnotMid : ¬ (LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X))
    (hnotL : ¬ ∃ e ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr e) ∧
      col e = false) :
    lrItemRank h2c col hv X =
      Fintype.card V * Fintype.card V + 1 +
        lrLowOf h2c hv X * Fintype.card V + lrHighOf h2c hv X := by
  classical
  simp only [lrItemRank, hnotMid, hnotL, ↓reduceIte]

private lemma lrItemRank_left_lt_sq [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) {X : LRItem hTr v}
    (hnotMid : ¬ (LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X))
    (hL : ∃ e ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr e) ∧
      col e = false) :
    lrItemRank h2c col hv X < Fintype.card V * Fintype.card V := by
  rw [lrItemRank_eq_left h2c col hv hnotMid hL]
  set M := Fintype.card V
  have hlo : lrLowOf h2c hv X < M := lrLowOf_lt_card h2c hv X
  have hhi : lrHighOf h2c hv X < M := lrHighOf_lt_card h2c hv X
  have h1 : M - 1 - lrLowOf h2c hv X ≤ M - 1 := by omega
  have h2 : M - 1 - lrHighOf h2c hv X < M := by omega
  have h3 : (M - 1 - lrLowOf h2c hv X) * M ≤ (M - 1) * M := Nat.mul_le_mul_right M h1
  have h4 : (M - 1) * M + M = M * M := by
    cases M with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  omega

private lemma sq_lt_lrItemRank_right [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {v : V} (hv : v ≠ r) {X : LRItem hTr v}
    (hnotMid : ¬ (LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X))
    (hnotL : ¬ ∃ e ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr e) ∧
      col e = false) :
    Fintype.card V * Fintype.card V < lrItemRank h2c col hv X := by
  rw [lrItemRank_eq_right h2c col hv hnotMid hnotL]
  omega

private lemma lrItemRank_left_lt_left {M a1 b1 a2 b2 : ℕ}
    (ha1 : a1 < M) (hb1 : b1 < M) (ha2 : a2 < M) (hb2 : b2 < M)
    (h : a2 < a1 ∨ (a2 = a1 ∧ b2 < b1)) :
    (M - 1 - a1) * M + (M - 1 - b1) < (M - 1 - a2) * M + (M - 1 - b2) := by
  rcases h with hlt | ⟨heq, hlt⟩
  · have h1 : M - 1 - a1 + 1 ≤ M - 1 - a2 := by omega
    have h2 : (M - 1 - a1 + 1) * M ≤ (M - 1 - a2) * M := Nat.mul_le_mul_right M h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  · subst heq; omega

private lemma lrItemRank_right_lt_right {M a1 b1 a2 b2 : ℕ}
    (hb1 : b1 < M) (h : a1 < a2 ∨ (a1 = a2 ∧ b1 < b2)) :
    M * M + 1 + a1 * M + b1 < M * M + 1 + a2 * M + b2 := by
  rcases h with hlt | ⟨heq, hlt⟩
  · have h1 : a1 + 1 ≤ a2 := hlt
    have h2 : (a1 + 1) * M ≤ a2 * M := Nat.mul_le_mul_right M h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  · subst heq; omega

/-- **(R1)** For distinct items `X ≠ Y` at `v ≠ r` with returns `e ∈ Ret(X)` and `f ∈ Ret(Y)`
sharing the same non-root source (`0 < dist r (src e)`), if `col e = false` and `col f = true` then
`lrItemRank X < lrItemRank Y`. -/
theorem lrItemRank_lt_of_sameSrc [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} (hv : v ≠ r) {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e f : H.edgeSet} (he : e ∈ lrRetFinset hTr v X) (hf : f ∈ lrRetFinset hTr v Y)
    (hpos : 0 < T.dist r (tremauxSrc hTr e)) (hsrc : tremauxSrc hTr e = tremauxSrc hTr f)
    (hce : col e = false) (hcf : col f = true) :
    lrItemRank h2c col hv X < lrItemRank h2c col hv Y := by
  have hd_le : lrDMin h2c hv ≤ T.dist r (tremauxSrc hTr e) := lrDMin_le_ret h2c hv X he
  have hd_lt : lrDMin h2c hv < T.dist r (tremauxSrc hTr e) := by
    by_contra hnot
    have heq : T.dist r (tremauxSrc hTr e) = lrDMin h2c hv := by omega
    have hfeq : T.dist r (tremauxSrc hTr f) = lrDMin h2c hv := by rw [← hsrc, heq]
    have hcol_eq := col_eq_at_dMin_of_dMin_pos h2c hcol (by omega)
      (fun Z g hg ↦ lrDMin_le_ret h2c hv Z hg) he hf heq hfeq
    rw [hce, hcf] at hcol_eq
    exact Bool.noConfusion hcol_eq
  have hd_lt_f : lrDMin h2c hv < T.dist r (tremauxSrc hTr f) := by rw [← hsrc]; exact hd_lt
  have hnotAllX : ¬ LRIsAllDMin h2c hv X := fun h ↦ by have := h e he; omega
  have hnotAllY : ¬ LRIsAllDMin h2c hv Y := fun h ↦ by have := h f hf; omega
  have hX_L : ∃ g ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧
      col g = false := ⟨e, he, hd_lt, hce⟩
  have hY_notL : ¬ LRIsUniqueMin h2c hv Y →
      ¬ ∃ g ∈ lrRetFinset hTr v Y, lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧
        col g = false := by
    intro hnotU ⟨g, hg, hgd, hgc⟩
    have := col_eq_above_lrDMin h2c hcol hv hnotU hg hf hgd hd_lt_f
    rw [hgc, hcf] at this; exact Bool.noConfusion this
  by_cases hUX : LRIsUniqueMin h2c hv X
  · have hnotUY : ¬ LRIsUniqueMin h2c hv Y := by
      intro hUY
      have h1 := hUX Y (Ne.symm hXY)
      have h2 := hUY X hXY
      obtain ⟨Z, hZ⟩ := exists_lrLowOf_eq_lrDMin h2c hv X
      by_cases hZX : Z = X
      · subst hZX; omega
      · have := hUX Z hZX; omega
    rw [lrItemRank_eq_mid h2c col hv (Or.inl hUX)]
    exact sq_lt_lrItemRank_right h2c col hv (not_or.mpr ⟨hnotUY, hnotAllY⟩) (hY_notL hnotUY)
  · by_cases hUY : LRIsUniqueMin h2c hv Y
    · rw [lrItemRank_eq_mid h2c col hv (Or.inl hUY)]
      exact lrItemRank_left_lt_sq h2c col hv (not_or.mpr ⟨hUX, hnotAllX⟩) hX_L
    · exact lt_trans
        (lrItemRank_left_lt_sq h2c col hv (not_or.mpr ⟨hUX, hnotAllX⟩) hX_L)
        (sq_lt_lrItemRank_right h2c col hv (not_or.mpr ⟨hUY, hnotAllY⟩) (hY_notL hUY))

/-- **(R2-Left)** For distinct items `X ≠ Y` at `v ≠ r` with returns `e ∈ Ret(X)` and `f ∈ Ret(Y)`,
if `src f ≺ src e` and `col e = false` then `lrItemRank X < lrItemRank Y`. -/
theorem lrItemRank_lt_of_ltSrc_left [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} (hv : v ≠ r) {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e f : H.edgeSet} (he : e ∈ lrRetFinset hTr v X) (hf : f ∈ lrRetFinset hTr v Y)
    (hlt : TreeLt hTr.isTree r (tremauxSrc hTr f) (tremauxSrc hTr e))
    (hce : col e = false) :
    lrItemRank h2c col hv X < lrItemRank h2c col hv Y := by
  have hT := hTr.isTree
  have hdist_fe : T.dist r (tremauxSrc hTr f) < T.dist r (tremauxSrc hTr e) :=
    (treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr hf).isAncestor
      (lrRetFinset_src_lt hTr he).isAncestor).mp hlt
  have hd_lt_e : lrDMin h2c hv < T.dist r (tremauxSrc hTr e) :=
    lt_of_le_of_lt (lrDMin_le_ret h2c hv Y hf) hdist_fe
  have hnotAllX : ¬ LRIsAllDMin h2c hv X := fun h ↦ by have := h e he; omega
  have hX_L : ∃ g ∈ lrRetFinset hTr v X, lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧
      col g = false := ⟨e, he, hd_lt_e, hce⟩
  by_cases hUY : LRIsUniqueMin h2c hv Y
  · have hnotUX : ¬ LRIsUniqueMin h2c hv X := by
      intro hUX
      obtain ⟨Z, hZ⟩ := exists_lrLowOf_eq_lrDMin h2c hv X
      by_cases hZX : Z = X
      · subst hZX; have := hUY Z hXY; omega
      · have := hUX Z hZX; omega
    rw [lrItemRank_eq_mid h2c col hv (Or.inl hUY)]
    exact lrItemRank_left_lt_sq h2c col hv (not_or.mpr ⟨hnotUX, hnotAllX⟩) hX_L
  · by_cases hUX : LRIsUniqueMin h2c hv X
    · -- `X` is Middle; `eMin, e ∈ Ret(X)` straddle `f ∈ Ret(Y)`, forcing `col f = true`.
      have hlowX : lrLowOf h2c hv X = lrDMin h2c hv := by
        obtain ⟨Z, hZ⟩ := exists_lrLowOf_eq_lrDMin h2c hv X
        by_cases hZX : Z = X
        · rwa [← hZX]
        · have := hUX Z hZX; omega
      obtain ⟨eMin, heMin, heMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv X
      have hd_lt_f : lrDMin h2c hv < T.dist r (tremauxSrc hTr f) :=
        lt_of_lt_of_le (hUX Y (Ne.symm hXY)) (lrLowOf_le h2c hv hf)
      have hne_col : col f ≠ col e :=
        col_ne_of_straddle hcol (Ne.symm hXY) hf heMin he (by omega) hdist_fe
      have hcf : col f = true := by rw [hce] at hne_col; cases h : col f <;> simp_all
      have hnotAllY : ¬ LRIsAllDMin h2c hv Y := fun h ↦ by have := h f hf; omega
      have hY_notL : ¬ ∃ g ∈ lrRetFinset hTr v Y, lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧
          col g = false := by
        intro ⟨g, hg, hgd, hgc⟩
        have := col_eq_above_lrDMin h2c hcol hv hUY hg hf hgd hd_lt_f
        rw [hgc, hcf] at this; exact Bool.noConfusion this
      rw [lrItemRank_eq_mid h2c col hv (Or.inl hUX)]
      exact sq_lt_lrItemRank_right h2c col hv (not_or.mpr ⟨hUY, hnotAllY⟩) hY_notL
    · -- `X` is Left (`< M²`).
      have hX_notMid : ¬ (LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X) :=
        not_or.mpr ⟨hUX, hnotAllX⟩
      by_cases hAllY : LRIsAllDMin h2c hv Y
      · rw [lrItemRank_eq_mid h2c col hv (Or.inr hAllY)]
        exact lrItemRank_left_lt_sq h2c col hv hX_notMid hX_L
      · have hY_notMid : ¬ (LRIsUniqueMin h2c hv Y ∨ LRIsAllDMin h2c hv Y) :=
          not_or.mpr ⟨hUY, hAllY⟩
        by_cases hY_L : ∃ g ∈ lrRetFinset hTr v Y,
            lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧ col g = false
        · -- Both `X` and `Y` are Left: prove `low Y < low X ∨ (low Y = low X ∧ high Y < high X)`.
          obtain ⟨gY, hgY, hgYd, hgYc⟩ := hY_L
          have hcolX_false : ∀ g ∈ lrRetFinset hTr v X,
              lrDMin h2c hv < T.dist r (tremauxSrc hTr g) → col g = false := fun g hg hgd ↦
            (col_eq_above_lrDMin h2c hcol hv hUX hg he hgd hd_lt_e).trans hce
          have hcolY_false : ∀ g ∈ lrRetFinset hTr v Y,
              lrDMin h2c hv < T.dist r (tremauxSrc hTr g) → col g = false := fun g hg hgd ↦
            (col_eq_above_lrDMin h2c hcol hv hUY hg hgY hgd hgYd).trans hgYc
          have hlowY_le : lrLowOf h2c hv Y ≤ lrLowOf h2c hv X := by
            by_contra hgt
            push Not at hgt
            obtain ⟨eMin, heMin, heMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv X
            have h1 : T.dist r (tremauxSrc hTr eMin) < T.dist r (tremauxSrc hTr f) :=
              lt_of_lt_of_le (heMin_d ▸ hgt) (lrLowOf_le h2c hv hf)
            have hne := col_ne_of_straddle hcol (Ne.symm hXY) hf heMin he h1 hdist_fe
            have hdf : lrDMin h2c hv < T.dist r (tremauxSrc hTr f) :=
              lt_of_le_of_lt (lrDMin_le_low h2c hv X) (heMin_d ▸ h1)
            rw [hcolY_false f hf hdf, hce] at hne
            exact hne rfl
          have hord : lrLowOf h2c hv Y < lrLowOf h2c hv X ∨
              (lrLowOf h2c hv Y = lrLowOf h2c hv X ∧ lrHighOf h2c hv Y < lrHighOf h2c hv X) := by
            rcases lt_or_eq_of_le hlowY_le with hlt_lo | heq_lo
            · exact Or.inl hlt_lo
            · refine Or.inr ⟨heq_lo, ?_⟩
              by_contra hge_hi
              push Not at hge_hi
              obtain ⟨eMin, heMin, heMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv X
              obtain ⟨eMax, heMax, heMax_d⟩ := exists_mem_lrRetFinset_eq_high h2c hv X
              obtain ⟨fMin, hfMin, hfMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv Y
              obtain ⟨fMax, hfMax, hfMax_d⟩ := exists_mem_lrRetFinset_eq_high h2c hv Y
              have hlo_lt_hiX : lrLowOf h2c hv X < lrHighOf h2c hv X := by
                have hf_ge := lrLowOf_le h2c hv hf
                have he_le := le_lrHighOf h2c hv he
                omega
              have hd_eMax : lrDMin h2c hv < T.dist r (tremauxSrc hTr eMax) := by
                have := lrDMin_le_low h2c hv X; omega
              have hd_fMax : lrDMin h2c hv < T.dist r (tremauxSrc hTr fMax) := by
                have := lrDMin_le_low h2c hv X; omega
              rcases lt_or_eq_of_le hge_hi with hlt_hi | heq_hi
              · have hne := col_ne_of_straddle hcol hXY heMax hfMin hfMax (by omega) (by omega)
                rw [hcolX_false eMax heMax hd_eMax, hcolY_false fMax hfMax hd_fMax] at hne
                exact hne rfl
              · have hne := col_ne_of_double_equal hcol hXY heMin heMax hfMin hfMax
                  (by omega) (by omega) (by omega)
                rw [hcolX_false eMax heMax hd_eMax, hcolY_false fMax hfMax hd_fMax] at hne
                exact hne rfl
          rw [lrItemRank_eq_left h2c col hv hX_notMid hX_L,
            lrItemRank_eq_left h2c col hv hY_notMid ⟨gY, hgY, hgYd, hgYc⟩]
          exact lrItemRank_left_lt_left (lrLowOf_lt_card h2c hv X) (lrHighOf_lt_card h2c hv X)
            (lrLowOf_lt_card h2c hv Y) (lrHighOf_lt_card h2c hv Y) hord
        · exact lt_trans (lrItemRank_left_lt_sq h2c col hv hX_notMid hX_L)
            (sq_lt_lrItemRank_right h2c col hv hY_notMid hY_L)

/-- **(R2-Right)** For distinct items `X ≠ Y` at `v ≠ r` with returns `e ∈ Ret(X)` and `f ∈ Ret(Y)`,
if `src e ≺ src f` and `col f = true` then `lrItemRank X < lrItemRank Y`. -/
theorem lrItemRank_lt_of_ltSrc_right [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    {col : H.edgeSet → Bool} (hcol : IsValidLRColoring hTr col)
    {v : V} (hv : v ≠ r) {X Y : LRItem hTr v} (hXY : X ≠ Y)
    {e f : H.edgeSet} (he : e ∈ lrRetFinset hTr v X) (hf : f ∈ lrRetFinset hTr v Y)
    (hlt : TreeLt hTr.isTree r (tremauxSrc hTr e) (tremauxSrc hTr f))
    (hcf : col f = true) :
    lrItemRank h2c col hv X < lrItemRank h2c col hv Y := by
  have hT := hTr.isTree
  have hdist_ef : T.dist r (tremauxSrc hTr e) < T.dist r (tremauxSrc hTr f) :=
    (treeLt_iff_dist_lt_of_isAncestor hT (lrRetFinset_src_lt hTr he).isAncestor
      (lrRetFinset_src_lt hTr hf).isAncestor).mp hlt
  have hd_lt_f : lrDMin h2c hv < T.dist r (tremauxSrc hTr f) :=
    lt_of_le_of_lt (lrDMin_le_ret h2c hv X he) hdist_ef
  have hnotAllY : ¬ LRIsAllDMin h2c hv Y := fun h ↦ by have := h f hf; omega
  have hY_notL : ¬ LRIsUniqueMin h2c hv Y →
      ¬ ∃ g ∈ lrRetFinset hTr v Y, lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧
        col g = false := by
    intro hnotU ⟨g, hg, hgd, hgc⟩
    have := col_eq_above_lrDMin h2c hcol hv hnotU hg hf hgd hd_lt_f
    rw [hgc, hcf] at this; exact Bool.noConfusion this
  by_cases hUX : LRIsUniqueMin h2c hv X
  · have hnotUY : ¬ LRIsUniqueMin h2c hv Y := by
      intro hUY
      obtain ⟨Z, hZ⟩ := exists_lrLowOf_eq_lrDMin h2c hv X
      by_cases hZX : Z = X
      · subst hZX; have := hUY Z hXY; omega
      · have := hUX Z hZX; omega
    rw [lrItemRank_eq_mid h2c col hv (Or.inl hUX)]
    exact sq_lt_lrItemRank_right h2c col hv (not_or.mpr ⟨hnotUY, hnotAllY⟩) (hY_notL hnotUY)
  · by_cases hUY : LRIsUniqueMin h2c hv Y
    · -- `Y` is Middle; `fMin, f ∈ Ret(Y)` straddle `e ∈ Ret(X)`, forcing `col e = false`.
      have hlowY : lrLowOf h2c hv Y = lrDMin h2c hv := by
        obtain ⟨Z, hZ⟩ := exists_lrLowOf_eq_lrDMin h2c hv X
        by_cases hZY : Z = Y
        · rwa [← hZY]
        · have := hUY Z hZY; omega
      obtain ⟨fMin, hfMin, hfMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv Y
      have hd_lt_e : lrDMin h2c hv < T.dist r (tremauxSrc hTr e) :=
        lt_of_lt_of_le (hUY X hXY) (lrLowOf_le h2c hv he)
      have hne_col : col e ≠ col f :=
        col_ne_of_straddle hcol hXY he hfMin hf (by omega) hdist_ef
      have hce : col e = false := by rw [hcf] at hne_col; cases h : col e <;> simp_all
      have hnotAllX : ¬ LRIsAllDMin h2c hv X := fun h ↦ by have := h e he; omega
      rw [lrItemRank_eq_mid h2c col hv (Or.inl hUY)]
      exact lrItemRank_left_lt_sq h2c col hv (not_or.mpr ⟨hUX, hnotAllX⟩) ⟨e, he, hd_lt_e, hce⟩
    · -- `Y` is Right (`> M²`).
      have hY_notMid : ¬ (LRIsUniqueMin h2c hv Y ∨ LRIsAllDMin h2c hv Y) :=
        not_or.mpr ⟨hUY, hnotAllY⟩
      by_cases hAllX : LRIsAllDMin h2c hv X
      · rw [lrItemRank_eq_mid h2c col hv (Or.inr hAllX)]
        exact sq_lt_lrItemRank_right h2c col hv hY_notMid (hY_notL hUY)
      · have hX_notMid : ¬ (LRIsUniqueMin h2c hv X ∨ LRIsAllDMin h2c hv X) :=
          not_or.mpr ⟨hUX, hAllX⟩
        by_cases hX_L : ∃ g ∈ lrRetFinset hTr v X,
            lrDMin h2c hv < T.dist r (tremauxSrc hTr g) ∧ col g = false
        · exact lt_trans (lrItemRank_left_lt_sq h2c col hv hX_notMid hX_L)
            (sq_lt_lrItemRank_right h2c col hv hY_notMid (hY_notL hUY))
        · -- Both `X` and `Y` are Right: prove `low X < low Y ∨ (low X = low Y ∧ high X < high Y)`.
          have hcolX_true : ∀ g ∈ lrRetFinset hTr v X,
              lrDMin h2c hv < T.dist r (tremauxSrc hTr g) → col g = true := by
            intro g hg hgd
            cases h : col g
            · exact False.elim (hX_L ⟨g, hg, hgd, h⟩)
            · rfl
          have hcolY_true : ∀ g ∈ lrRetFinset hTr v Y,
              lrDMin h2c hv < T.dist r (tremauxSrc hTr g) → col g = true := fun g hg hgd ↦
            (col_eq_above_lrDMin h2c hcol hv hUY hg hf hgd hd_lt_f).trans hcf
          have hlowX_le : lrLowOf h2c hv X ≤ lrLowOf h2c hv Y := by
            by_contra hgt
            push Not at hgt
            obtain ⟨fMin, hfMin, hfMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv Y
            have h1 : T.dist r (tremauxSrc hTr fMin) < T.dist r (tremauxSrc hTr e) :=
              lt_of_lt_of_le (hfMin_d ▸ hgt) (lrLowOf_le h2c hv he)
            have hne := col_ne_of_straddle hcol hXY he hfMin hf h1 hdist_ef
            have hde : lrDMin h2c hv < T.dist r (tremauxSrc hTr e) :=
              lt_of_le_of_lt (lrDMin_le_low h2c hv Y) (hfMin_d ▸ h1)
            rw [hcolX_true e he hde, hcf] at hne
            exact hne rfl
          have hord : lrLowOf h2c hv X < lrLowOf h2c hv Y ∨
              (lrLowOf h2c hv X = lrLowOf h2c hv Y ∧ lrHighOf h2c hv X < lrHighOf h2c hv Y) := by
            rcases lt_or_eq_of_le hlowX_le with hlt_lo | heq_lo
            · exact Or.inl hlt_lo
            · refine Or.inr ⟨heq_lo, ?_⟩
              by_contra hge_hi
              push Not at hge_hi
              obtain ⟨eMin, heMin, heMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv X
              obtain ⟨eMax, heMax, heMax_d⟩ := exists_mem_lrRetFinset_eq_high h2c hv X
              obtain ⟨fMin, hfMin, hfMin_d⟩ := exists_mem_lrRetFinset_eq_low h2c hv Y
              obtain ⟨fMax, hfMax, hfMax_d⟩ := exists_mem_lrRetFinset_eq_high h2c hv Y
              have hlo_lt_hiY : lrLowOf h2c hv Y < lrHighOf h2c hv Y := by
                have he_ge := lrLowOf_le h2c hv he
                have hf_le := le_lrHighOf h2c hv hf
                omega
              have hd_eMax : lrDMin h2c hv < T.dist r (tremauxSrc hTr eMax) := by
                have := lrDMin_le_low h2c hv Y; omega
              have hd_fMax : lrDMin h2c hv < T.dist r (tremauxSrc hTr fMax) := by
                have := lrDMin_le_low h2c hv Y; omega
              rcases lt_or_eq_of_le hge_hi with hlt_hi | heq_hi
              · have hne := col_ne_of_straddle hcol (Ne.symm hXY) hfMax heMin heMax
                  (by omega) (by omega)
                rw [hcolY_true fMax hfMax hd_fMax, hcolX_true eMax heMax hd_eMax] at hne
                exact hne rfl
              · have hne := col_ne_of_double_equal hcol hXY heMin heMax hfMin hfMax
                  (by omega) (by omega) (by omega)
                rw [hcolX_true eMax heMax hd_eMax, hcolY_true fMax hfMax hd_fMax] at hne
                exact hne rfl
          rw [lrItemRank_eq_right h2c col hv hX_notMid hX_L,
            lrItemRank_eq_right h2c col hv hY_notMid (hY_notL hUY)]
          exact lrItemRank_right_lt_right (lrHighOf_lt_card h2c hv X) hord

end ItemRanking

end Papers.arxiv_1804_07143
