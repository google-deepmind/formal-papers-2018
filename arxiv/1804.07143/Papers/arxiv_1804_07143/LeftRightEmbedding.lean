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
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.LeftRightTheory

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.List
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import Papers.arxiv_1804_07143.LeftRightContraction
import Papers.arxiv_1804_07143.LeftRightOrder
import Papers.arxiv_1804_07143.LeftRightReduction
import Papers.arxiv_1804_07143.LeftRightTour
import TauCeti.Combinatorics.ChordDiagram
import TauCeti.Combinatorics.RibbonGraph.Contraction
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Section 5 (Embedding and Sufficiency): de Fraysseix–Rosenstiehl Sufficiency & Full Theorem

This module completes the proof of de Fraysseix–Rosenstiehl's Left-Right Planarity Criterion
(`arXiv:1804.07143`, Section 5, `main.tex:573–576`):

* Verifies that the cotree chord matching along `lrFullTour` (built in `LeftRightTour.lean` using
  the 3-class item rank `lrItemRank` from `LeftRightOrder.lean`) is noncrossing.
* Deduces via `exists_spanningTreeContraction_of_tree` and
  `TauCeti.SpanningTreeContraction.isNoncrossingMatching_permCongr_matching_iff` that `lrRot`
  defines a genus-zero `PlanarRotation H`, hence `H.IsTopologicallyPlanar`.
* Combines with the cut-vertex reduction (`isTopologicallyPlanar_of_lrColoring_of_twoConn_base`)
  and the necessity direction (`exists_lrColoring_of_isTopologicallyPlanar`) to establish:
  - `isTopologicallyPlanar_of_lrColoring`
  - `fraysseix_rosenstiehl_theorem`: `H.IsTopologicallyPlanar ↔ ∃ col, IsValidLRColoring hTr col`.
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_1804_07143

section LeftRightSufficiency

variable {V : Type*}

/-- Helper: for any cotree edge `α` with `src α ≺ m ≼ tgt α`, extract the unique item
`X : LRItem hTr m` containing `α` in its return set and `lrTopDart hTr α` in `lrItemTour X`. -/
private lemma exists_lrItem_of_anc [Fintype V] {H T : SimpleGraph V} {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {m : V} {α : H.edgeSet} (hcot : α.1 ∉ T.edgeSet)
    (hsrc_lt : TreeLt hTr.isTree r (tremauxSrc hTr α) m)
    (hm_tgt : hTr.isTree.IsAncestor r m (tremauxTgt hTr α)) :
    ∃ X : LRItem hTr m, α ∈ lrRetFinset hTr m X ∧ lrTopDart hTr α ∈ lrItemTour h2c col X := by
  have hT := hTr.isTree
  by_cases heq : tremauxTgt hTr α = m
  · refine ⟨Sum.inl ⟨α, hcot, heq⟩, (mem_lrRetFinset_inl hTr ⟨α, hcot, heq⟩ α).mpr rfl, ?_⟩
    rw [lrItemTour_inl]; exact List.mem_singleton.mpr rfl
  · obtain ⟨c, ⟨hc, hc_tgt⟩, -⟩ :=
      hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hm_tgt, heq⟩
    refine ⟨Sum.inr ⟨c, hc⟩, (mem_lrRetFinset_inr hTr ⟨c, hc⟩ α).mpr ⟨hcot, hc_tgt, hsrc_lt⟩, ?_⟩
    rw [lrItemTour_inr]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr ((mem_lrSubtreeTour_iff h2c col hc.ne_root _).mpr
      (by rw [lrTopDart_fst]; exact hc_tgt))))

/-- Helper: if `m = treeMeet (tgt α) (tgt β)`, the items `X_α` and `X_β` at `m` for distinct cotree
edges `α ≠ β` with `src α, src β ≺ m` are distinct. -/
private lemma lrItem_ne_of_treeMeet [Fintype V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) {m : V} {α β : H.edgeSet} (hne : α ≠ β)
    (hmeet : treeMeet hTr.isTree r (tremauxTgt hTr α) (tremauxTgt hTr β) = m)
    {X Y : LRItem hTr m} (hX : α ∈ lrRetFinset hTr m X) (hY : β ∈ lrRetFinset hTr m Y) :
    X ≠ Y := by
  intro hEq; subst hEq
  have hT := hTr.isTree
  cases X with
  | inl e =>
    exact hne (((mem_lrRetFinset_inl hTr e α).mp hX).trans
      ((mem_lrRetFinset_inl hTr e β).mp hY).symm)
  | inr c =>
    have ha := ((mem_lrRetFinset_inr hTr c α).mp hX).2.1
    have hb := ((mem_lrRetFinset_inr hTr c β).mp hY).2.1
    have hm_anc : hT.IsAncestor r c.1
        (treeMeet hT r (tremauxTgt hTr α) (tremauxTgt hTr β)) :=
      (isAncestor_treeMeet_iff hT).mpr ⟨ha, hb⟩
    rw [hmeet] at hm_anc
    exact c.2.ne (hT.isAncestor_antisymm c.2.isAncestor hm_anc)

private lemma finRotate_val_eq (n : ℕ) (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    by_cases hlast : i = Fin.last m
    · simp only [hlast, ↓reduceIte, Fin.val_last, Nat.mod_self]
    · have hlt : i.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
        (fun h ↦ hlast (Fin.ext h))
      simp only [hlast, ↓reduceIte, Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + 1)]

private lemma idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i :=
  (List.Nodup.getElem_inj_iff hnd).mp
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem hi)))

/-- Helper: ordering items by `lrItemRank` at `m ≠ r` orders their darts in `lrFullTour`. -/
private lemma topIdx_lt_of_rank_lt [Fintype V] {H T : SimpleGraph V} [DecidableEq H.Dart] {r : V}
    {hTr : IsTremauxTree H r T} (h2c : IsTwoConnTremaux H T r hTr)
    (col : H.edgeSet → Bool) {m : V} (hm : m ≠ r) {X Y : LRItem hTr m}
    (hrank : lrItemRank h2c col hm X < lrItemRank h2c col hm Y)
    {a b : H.Dart} (ha : a ∈ lrItemTour h2c col X) (hb : b ∈ lrItemTour h2c col Y) :
    (lrFullTour h2c col).idxOf a < (lrFullTour h2c col).idxOf b := by
  classical
  have hnd_full := (lrFullTour_spec h2c col).2.1
  have hsub_m := lrSubtreeTour_contiguous h2c col _ m hm rfl
  have ha_m : a ∈ lrSubtreeTour h2c col m hm := by
    rw [lrSubtreeTour_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨X, lrItemsList_mem h2c col hm X, ha⟩)
  have hb_m : b ∈ lrSubtreeTour h2c col m hm := by
    rw [lrSubtreeTour_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Y, lrItemsList_mem h2c col hm Y, hb⟩)
  rw [hsub_m.idxOf_lt_iff hnd_full ha_m hb_m]
  have hnd_m := nodup_lrSubtreeTour h2c col hm
  rw [lrSubtreeTour_eq] at hnd_m ⊢
  have hnd_fm : ((lrItemsList h2c col hm).flatMap (lrItemTour h2c col)).Nodup :=
    (List.nodup_cons.mp hnd_m).2
  have ha_fm : a ∈ (lrItemsList h2c col hm).flatMap (lrItemTour h2c col) :=
    List.mem_flatMap.mpr ⟨X, lrItemsList_mem h2c col hm X, ha⟩
  have hb_fm : b ∈ (lrItemsList h2c col hm).flatMap (lrItemTour h2c col) :=
    List.mem_flatMap.mpr ⟨Y, lrItemsList_mem h2c col hm Y, hb⟩
  have hsub_cons := ContiguousSublist.cons (lrParentDart hTr.isTree hTr.le hm)
    ((lrItemsList h2c col hm).flatMap (lrItemTour h2c col))
  rw [hsub_cons.idxOf_lt_iff hnd_m ha_fm hb_fm]
  exact idxOf_flatMap_lt_of_idxOf_lt hnd_fm (lrItemsList_mem h2c col hm X)
    (lrItemsList_mem h2c col hm Y) (lrItemsList_idxOf_lt h2c col hm hrank) ha hb

/-- **2-Connected Base Case of de Fraysseix–Rosenstiehl Sufficiency**: every finite 2-connected
Trémaux graph on `≥ 4` vertices with a valid Left-Right coloring is topologically planar. -/
private theorem isTopologicallyPlanar_of_twoConn_lrColoring [Finite V] {H T : SimpleGraph V}
    {r : V} (hTr : IsTremauxTree H r T) (col : H.edgeSet → Bool)
    (_hV4 : 4 ≤ Nat.card V) (h2c : IsTwoConnTremaux H T r hTr)
    (hcol : IsValidLRColoring hTr col) :
    H.IsTopologicallyPlanar := by
  classical
  cases nonempty_fintype V
  have hT := hTr.isTree
  have hTH := hTr.le
  have hconn : H.Connected := hT.connected.mono hTH
  set c₀ := lrRootChild h2c
  have hc₀ : hT.IsChild r r c₀ := (lrRootChild_spec h2c).1
  have hne_dart : Nonempty H.Dart := ⟨lrChildDart hTH hc₀⟩
  set ρ := lrRot h2c col
  set τ := treeEdgeSwap H T hTH * ρ
  set F := lrFullTour h2c col
  obtain ⟨hmem_F, hnd_F, hstep_F⟩ := lrFullTour_spec h2c col
  obtain ⟨c, hc_rot, hc_mat⟩ :=
    exists_spanningTreeContraction_of_tree hT hTH (lrRot_fst h2c col)
      (fun _ _ h ↦ lrRot_sameCycle h2c col h)
  -- Tour bijection `e : H.Dart ≃ Fin F.length` conjugating `τ` to `finRotate`.
  let e : H.Dart ≃ Fin F.length :=
    { toFun := fun d ↦ ⟨F.idxOf d, List.idxOf_lt_length_of_mem (hmem_F d)⟩
      invFun := fun i ↦ F[i.1]'i.2
      left_inv := fun d ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_F d))
      right_inv := fun i ↦ Fin.ext (idxOf_getElem_of_nodup hnd_F i.1 i.2) }
  have he_rot : e.permCongr c.rotation = finRotate F.length := by
    rw [hc_rot]
    ext i
    simp only [Equiv.permCongr_apply]
    have hstep := hstep_F i.1 i.2
    change F.idxOf (τ (F[i.1]'i.2)) = (finRotate F.length i).1
    rw [hstep, idxOf_getElem_of_nodup hnd_F _ (Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)),
      finRotate_val_eq]
  let pos : H.Dart → ℕ := fun d ↦ F.idxOf d
  -- Main noncrossing proof for `e.permCongr c.matching`.
  have hnc : (e.permCongr c.matching).IsNoncrossingMatching := by
    rw [Perm.isNoncrossingMatching_iff]
    intro i j hij hj_si hcross
    set di := F[i.1]'i.2
    set dj := F[j.1]'j.2
    have hmat_apply : ∀ d : H.Dart, c.matching d =
        if T.Adj d.fst d.snd then d else d.symm := by
      intro d
      rw [hc_mat, Perm.mul_apply, dartRev_apply]
      by_cases h : T.Adj d.fst d.snd
      · rw [treeEdgeSwap_apply_of_adj hTH h.symm, Dart.symm_symm]
        simp only [h, ↓reduceIte]
      · have h' : ¬ T.Adj d.symm.fst d.symm.snd := fun hs ↦ h hs.symm
        rw [treeEdgeSwap_apply_of_not_adj hTH h']
        simp only [h, ↓reduceIte]
    have hsi_val : (e.permCongr c.matching i).1 = pos (c.matching di) := rfl
    have hsj_val : (e.permCongr c.matching j).1 = pos (c.matching dj) := rfl
    have hi_val : i.1 = pos di := (idxOf_getElem_of_nodup hnd_F i.1 i.2).symm
    have hj_val : j.1 = pos dj := (idxOf_getElem_of_nodup hnd_F j.1 j.2).symm
    have hcot_i : ¬ T.Adj di.fst di.snd := by
      intro hTadj
      have hfix : c.matching di = di := by rw [hmat_apply]; simp only [hTadj, ↓reduceIte]
      have : (e.permCongr c.matching i).1 = i.1 := by rw [hsi_val, hfix, ← hi_val]
      have h1 : i.1 < j.1 := hij
      have h2 : j.1 < (e.permCongr c.matching i).1 := hj_si
      omega
    have hcot_j : ¬ T.Adj dj.fst dj.snd := by
      intro hTadj
      have hfix : c.matching dj = dj := by rw [hmat_apply]; simp only [hTadj, ↓reduceIte]
      have : (e.permCongr c.matching j).1 = j.1 := by rw [hsj_val, hfix, ← hj_val]
      have h2 : j.1 < (e.permCongr c.matching i).1 := hj_si
      have h3 : (e.permCongr c.matching i).1 < (e.permCongr c.matching j).1 := hcross
      omega
    have hsi_symm : c.matching di = di.symm := by rw [hmat_apply]; simp only [hcot_i, ↓reduceIte]
    have hsj_symm : c.matching dj = dj.symm := by rw [hmat_apply]; simp only [hcot_j, ↓reduceIte]
    set α : H.edgeSet := ⟨di.edge, di.edge_mem⟩
    set β : H.edgeSet := ⟨dj.edge, dj.edge_mem⟩
    have hα_cot : α.1 ∉ T.edgeSet := hcot_i
    have hβ_cot : β.1 ∉ T.edgeSet := hcot_j
    have hα_ne_β : α ≠ β := by
      intro hEq
      have hedge : di.edge = dj.edge := congrArg Subtype.val hEq
      have hpair : dj = di ∨ dj = di.symm := by
        rcases Sym2.eq_iff.mp hedge.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
        · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))
      have h1 : pos di < pos dj := by rw [← hi_val, ← hj_val]; exact hij
      have h2 : pos dj < pos di.symm := by rw [← hj_val, ← hsi_symm, ← hsi_val]; exact hj_si
      rcases hpair with h | h <;> rw [h] at h1 h2 <;> omega
    have ha1_lt_b1 : pos di < pos dj := by rw [← hi_val, ← hj_val]; exact hij
    have hb1_lt_a2 : pos dj < pos di.symm := by rw [← hj_val, ← hsi_symm, ← hsi_val]; exact hj_si
    have ha2_lt_b2 : pos di.symm < pos dj.symm := by
      rw [← hsi_symm, ← hsj_symm, ← hsi_val, ← hsj_val]; exact hcross
    have hdart_pair : ∀ (d : H.Dart) (γ : H.edgeSet), γ = ⟨d.edge, d.edge_mem⟩ →
        (d = lrBotDart hTr γ ∧ d.symm = lrTopDart hTr γ) ∨
        (d = lrTopDart hTr γ ∧ d.symm = lrBotDart hTr γ) := by
      intro d γ hγ
      have hedge : γ.1 = s(d.fst, d.snd) := congrArg Subtype.val hγ
      rcases hTr.ancestor_or_ancestor d.adj with h1 | h2
      · obtain ⟨hsrc, htgt⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr hedge h1
        exact Or.inl ⟨Dart.ext _ _ (Prod.ext (hsrc.symm.trans (lrBotDart_fst hTr γ).symm)
            (htgt.symm.trans (lrBotDart_snd hTr γ).symm)),
          Dart.ext _ _ (Prod.ext (htgt.symm.trans (lrTopDart_fst hTr γ).symm)
            (hsrc.symm.trans (lrTopDart_snd hTr γ).symm))⟩
      · obtain ⟨hsrc, htgt⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr (hedge.trans Sym2.eq_swap) h2
        exact Or.inr ⟨Dart.ext _ _ (Prod.ext (htgt.symm.trans (lrTopDart_fst hTr γ).symm)
            (hsrc.symm.trans (lrTopDart_snd hTr γ).symm)),
          Dart.ext _ _ (Prod.ext (hsrc.symm.trans (lrBotDart_fst hTr γ).symm)
            (htgt.symm.trans (lrBotDart_snd hTr γ).symm))⟩
    have hedge_ord : ∀ (γ : H.edgeSet) (hγ_cot : γ.1 ∉ T.edgeSet),
        (tremauxSrc hTr γ = r → pos (lrTopDart hTr γ) < pos (lrBotDart hTr γ)) ∧
        (∀ hs : tremauxSrc hTr γ ≠ r,
          ∃ c : LRChildOf hT r (tremauxSrc hTr γ),
            hT.IsAncestor r c.1 (tremauxTgt hTr γ) ∧
            lrTopDart hTr γ ∈ lrSubtreeTour h2c col c.1 c.2.ne_root ∧
            lrTopDart hTr γ ∈ lrItemTour h2c col (Sum.inr c) ∧
            lrBotDart hTr γ ∈ lrItemTour h2c col (Sum.inr c) ∧
            (col γ = false → lrBotDart hTr γ ∈ lrLeftBotList h2c col c ∧
              pos (lrBotDart hTr γ) < pos (lrTopDart hTr γ)) ∧
            (col γ = true → lrBotDart hTr γ ∈ lrRightBotList h2c col c ∧
              pos (lrTopDart hTr γ) < pos (lrBotDart hTr γ))) := by
      intro γ hγ_cot
      constructor
      · intro hsr
        have htop_mem : lrTopDart hTr γ ∈ lrSubtreeTour h2c col c₀ hc₀.ne_root := by
          have htgt_ne : tremauxTgt hTr γ ≠ r := by
            have := tremauxSrc_lt_tgt hTr γ; rw [hsr] at this; exact this.ne.symm
          obtain ⟨c, ⟨hc, hc_t⟩, -⟩ :=
            hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root r _, htgt_ne⟩
          have hceq : c = c₀ := (lrRootChild_spec h2c).2 c hc
          exact (mem_lrSubtreeTour_iff h2c col hc₀.ne_root _).mpr
            (by rw [lrTopDart_fst]; exact hceq ▸ hc_t)
        have hbot_mem : lrBotDart hTr γ ∈ lrChildDart hTH hc₀ :: lrRootBotList h2c col :=
          List.mem_cons_of_mem _ ((mem_lrRootBotList_iff h2c col _).mpr
            ((mem_lrRootBotFinset hTr _).mpr ⟨by rw [lrBotDart_edge]; exact hγ_cot,
              by rw [lrBotDart_fst]; exact hsr⟩))
        have hF_eq : F = lrSubtreeTour h2c col c₀ hc₀.ne_root ++
            (lrChildDart hTH hc₀ :: lrRootBotList h2c col) := lrFullTour_eq h2c col
        change F.idxOf (lrTopDart hTr γ) < F.idxOf (lrBotDart hTr γ)
        rw [hF_eq]
        exact idxOf_lt_of_append (hF_eq ▸ hnd_F) htop_mem hbot_mem
      · intro hs
        have hlt := tremauxSrc_lt_tgt hTr γ
        obtain ⟨c, ⟨hc, hc_t⟩, -⟩ :=
          hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hlt.isAncestor, hlt.ne.symm⟩
        let ch : LRChildOf hT r (tremauxSrc hTr γ) := ⟨c, hc⟩
        have htop_sub : lrTopDart hTr γ ∈ lrSubtreeTour h2c col c hc.ne_root :=
          (mem_lrSubtreeTour_iff h2c col hc.ne_root _).mpr (by rw [lrTopDart_fst]; exact hc_t)
        have htop_it : lrTopDart hTr γ ∈ lrItemTour h2c col (Sum.inr ch) := by
          rw [lrItemTour_inr]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr htop_sub))
        have hbot_L : col γ = false → lrBotDart hTr γ ∈ lrLeftBotList h2c col ch := fun hcb ↦ by
          refine (mem_lrLeftBotList_iff h2c col ch _).mpr ((mem_lrBotFinset hTr col _ c false _).mpr
            ⟨by rw [lrBotDart_edge]; exact hγ_cot, lrBotDart_fst hTr γ,
             by rw [lrBotDart_snd]; exact hc_t, ?_⟩)
          have hEq : (⟨(lrBotDart hTr γ).edge, (lrBotDart hTr γ).edge_mem⟩ : H.edgeSet) = γ :=
            Subtype.ext (lrBotDart_edge hTr γ)
          rwa [hEq]
        have hbot_R : col γ = true → lrBotDart hTr γ ∈ lrRightBotList h2c col ch := fun hcb ↦ by
          refine (mem_lrRightBotList_iff h2c col ch _).mpr ((mem_lrBotFinset hTr col _ c true _).mpr
            ⟨by rw [lrBotDart_edge]; exact hγ_cot, lrBotDart_fst hTr γ,
             by rw [lrBotDart_snd]; exact hc_t, ?_⟩)
          have hEq : (⟨(lrBotDart hTr γ).edge, (lrBotDart hTr γ).edge_mem⟩ : H.edgeSet) = γ :=
            Subtype.ext (lrBotDart_edge hTr γ)
          rwa [hEq]
        have hbot_it : lrBotDart hTr γ ∈ lrItemTour h2c col (Sum.inr ch) := by
          rw [lrItemTour_inr]; simp only [List.mem_append]
          cases hcb : col γ
          · exact Or.inl (Or.inl (Or.inl (hbot_L hcb)))
          · exact Or.inr (hbot_R hcb)
        have hsub_it := lrItemTour_contiguous h2c col hs (Sum.inr ch)
        have hnd_it : (lrItemTour h2c col (Sum.inr ch)).Nodup := hsub_it.nodup hnd_F
        refine ⟨ch, hc_t, htop_sub, htop_it, hbot_it, ?_, ?_⟩
        · intro hcb
          refine ⟨hbot_L hcb, ?_⟩
          change F.idxOf _ < F.idxOf _
          rw [hsub_it.idxOf_lt_iff hnd_F hbot_it htop_it]
          rw [lrItemTour_inr] at hnd_it ⊢
          have hnd_LR : (lrLeftBotList h2c col ch ++ lrSubtreeTour h2c col c hc.ne_root).Nodup :=
            (List.nodup_append.mp (List.nodup_append.mp hnd_it).1).1
          rw [idxOf_append_left (List.mem_append_left _ (List.mem_append_left _ (hbot_L hcb)))
            (List.mem_append_left _ (List.mem_append_right _ htop_sub)),
            idxOf_append_left (List.mem_append_left _ (hbot_L hcb))
              (List.mem_append_right _ htop_sub)]
          exact idxOf_lt_of_append hnd_LR (hbot_L hcb) htop_sub
        · intro hcb
          refine ⟨hbot_R hcb, ?_⟩
          change F.idxOf _ < F.idxOf _
          rw [hsub_it.idxOf_lt_iff hnd_F htop_it hbot_it]
          rw [lrItemTour_inr] at hnd_it ⊢
          exact idxOf_lt_of_append hnd_it
            (List.mem_append_left _ (List.mem_append_right _ htop_sub)) (hbot_R hcb)
    have horient : ∀ (d : H.Dart) (γ : H.edgeSet), γ = ⟨d.edge, d.edge_mem⟩ →
        γ.1 ∉ T.edgeSet → pos d < pos d.symm →
        (tremauxSrc hTr γ = r → d = lrTopDart hTr γ ∧ d.symm = lrBotDart hTr γ) ∧
        (tremauxSrc hTr γ ≠ r → col γ = false → d = lrBotDart hTr γ ∧ d.symm = lrTopDart hTr γ) ∧
        (tremauxSrc hTr γ ≠ r → col γ = true → d = lrTopDart hTr γ ∧ d.symm = lrBotDart hTr γ) := by
      intro d γ hγ hγ_cot hlt
      refine ⟨?_, ?_, ?_⟩
      · intro hsr
        have hord := (hedge_ord γ hγ_cot).1 hsr
        rcases hdart_pair d γ hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt' : pos (lrBotDart hTr γ) < pos (lrTopDart hTr γ) :=
            calc pos (lrBotDart hTr γ) = pos d := congrArg pos h1.symm
              _ < pos d.symm := hlt
              _ = pos (lrTopDart hTr γ) := congrArg pos h2
          omega
        · exact ⟨h1, h2⟩
      · intro hs hcb
        obtain ⟨_, _, _, _, _, hL, _⟩ := (hedge_ord γ hγ_cot).2 hs
        have hord := (hL hcb).2
        rcases hdart_pair d γ hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · have hlt' : pos (lrTopDart hTr γ) < pos (lrBotDart hTr γ) :=
            calc pos (lrTopDart hTr γ) = pos d := congrArg pos h1.symm
              _ < pos d.symm := hlt
              _ = pos (lrBotDart hTr γ) := congrArg pos h2
          omega
      · intro hs hcb
        obtain ⟨_, _, _, _, _, _, hR⟩ := (hedge_ord γ hγ_cot).2 hs
        have hord := (hR hcb).2
        rcases hdart_pair d γ hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt' : pos (lrBotDart hTr γ) < pos (lrTopDart hTr γ) :=
            calc pos (lrBotDart hTr γ) = pos d := congrArg pos h1.symm
              _ < pos d.symm := hlt
              _ = pos (lrTopDart hTr γ) := congrArg pos h2
          omega
        · exact ⟨h1, h2⟩
    have hdi_lt : pos di < pos di.symm := lt_trans ha1_lt_b1 hb1_lt_a2
    have hdj_lt : pos dj < pos dj.symm := lt_trans hb1_lt_a2 ha2_lt_b2
    have hmem_src_sub : ∀ (γ : H.edgeSet) (hs : tremauxSrc hTr γ ≠ r),
        lrBotDart hTr γ ∈ lrSubtreeTour h2c col (tremauxSrc hTr γ) hs ∧
        lrTopDart hTr γ ∈ lrSubtreeTour h2c col (tremauxSrc hTr γ) hs := fun γ hs ↦
      ⟨(mem_lrSubtreeTour_iff h2c col hs _).mpr
         (by rw [lrBotDart_fst]; exact hT.isAncestor_refl r _),
       (mem_lrSubtreeTour_iff h2c col hs _).mpr
         (by rw [lrTopDart_fst]; exact (tremauxSrc_lt_tgt hTr γ).isAncestor)⟩
    have hboth_in : ∀ (d : H.Dart) (γ : H.edgeSet), γ = ⟨d.edge, d.edge_mem⟩ →
        ∀ hs : tremauxSrc hTr γ ≠ r,
        d ∈ lrSubtreeTour h2c col (tremauxSrc hTr γ) hs ∧
        d.symm ∈ lrSubtreeTour h2c col (tremauxSrc hTr γ) hs := by
      intro d γ hγ hs
      rcases hdart_pair d γ hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [h1]; exact (hmem_src_sub γ hs).1, by rw [h2]; exact (hmem_src_sub γ hs).2⟩
      · exact ⟨by rw [h1]; exact (hmem_src_sub γ hs).2, by rw [h2]; exact (hmem_src_sub γ hs).1⟩
    set uα := tremauxSrc hTr α
    set uβ := tremauxSrc hTr β
    by_cases hαβ : hT.IsAncestor r uα uβ
    · by_cases heq_u : uα = uβ
      · -- **Case 1: `src α = src β`**.
        by_cases hu_r : uα = r
        · -- **Subcase 1a: `src α = src β = r`**.
          have huβ_r : uβ = r := heq_u.symm.trans hu_r
          obtain ⟨hdi1, hdi2⟩ := (horient di α rfl hα_cot hdi_lt).1 hu_r
          obtain ⟨hdj1, hdj2⟩ := (horient dj β rfl hβ_cot hdj_lt).1 huβ_r
          rw [hdi1, hdj1] at ha1_lt_b1; rw [hdi2, hdj2] at ha2_lt_b2
          have hsub_c0 := lrSubtreeTour_contiguous h2c col _ c₀ hc₀.ne_root rfl
          have htα_c0 : lrTopDart hTr α ∈ lrSubtreeTour h2c col c₀ hc₀.ne_root := by
            have hne : tremauxTgt hTr α ≠ r := by
              have hlt := tremauxSrc_lt_tgt hTr α
              change TreeLt hT r uα (tremauxTgt hTr α) at hlt
              rw [hu_r] at hlt; exact hlt.ne.symm
            obtain ⟨c, ⟨hc, hc_t⟩, -⟩ :=
              hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root r _, hne⟩
            have hceq : c = c₀ := (lrRootChild_spec h2c).2 c hc
            exact (mem_lrSubtreeTour_iff h2c col hc₀.ne_root _).mpr
              (by rw [lrTopDart_fst, ← hceq]; exact hc_t)
          have htβ_c0 : lrTopDart hTr β ∈ lrSubtreeTour h2c col c₀ hc₀.ne_root := by
            have hne : tremauxTgt hTr β ≠ r := by
              have hlt := tremauxSrc_lt_tgt hTr β
              change TreeLt hT r uβ (tremauxTgt hTr β) at hlt
              rw [huβ_r] at hlt; exact hlt.ne.symm
            obtain ⟨c, ⟨hc, hc_t⟩, -⟩ :=
              hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root r _, hne⟩
            have hceq : c = c₀ := (lrRootChild_spec h2c).2 c hc
            exact (mem_lrSubtreeTour_iff h2c col hc₀.ne_root _).mpr
              (by rw [lrTopDart_fst, ← hceq]; exact hc_t)
          have htop_lt_c0 : (lrSubtreeTour h2c col c₀ hc₀.ne_root).idxOf (lrTopDart hTr α) <
              (lrSubtreeTour h2c col c₀ hc₀.ne_root).idxOf (lrTopDart hTr β) :=
            (hsub_c0.idxOf_lt_iff hnd_F htα_c0 htβ_c0).mp ha1_lt_b1
          have hbα_R : lrBotDart hTr α ∈ lrRootBotList h2c col :=
            (mem_lrRootBotList_iff h2c col _).mpr ((mem_lrRootBotFinset hTr _).mpr
              ⟨by rw [lrBotDart_edge]; exact hα_cot, by rw [lrBotDart_fst]; exact hu_r⟩)
          have hbβ_R : lrBotDart hTr β ∈ lrRootBotList h2c col :=
            (mem_lrRootBotList_iff h2c col _).mpr ((mem_lrRootBotFinset hTr _).mpr
              ⟨by rw [lrBotDart_edge]; exact hβ_cot, by rw [lrBotDart_fst]; exact huβ_r⟩)
          have hbot_lt_R := idxOf_lt_lrRootBotList h2c col hbβ_R hbα_R
            (by rw [lrBotDart_symm]; exact htβ_c0)
            (by rw [lrBotDart_symm, lrBotDart_symm]; exact htop_lt_c0)
          have hbot_lt_F : pos (lrBotDart hTr β) < pos (lrBotDart hTr α) :=
            ((lrRootBotList_contiguous h2c col).idxOf_lt_iff hnd_F hbβ_R hbα_R).mpr hbot_lt_R
          omega
        · -- **Subcase 1b/1c: `src α = src β ≠ r`**.
          have huβ_ne : uβ ≠ r := heq_u ▸ hu_r
          obtain ⟨cα, hcα_t, htα_sub, htα_it, hbα_it, hαL, hαR⟩ := (hedge_ord α hα_cot).2 hu_r
          obtain ⟨cβ, hcβ_t, _, htβ_it, hbβ_it, _, _⟩ := (hedge_ord β hβ_cot).2 huβ_ne
          have hdi_it : di ∈ lrItemTour h2c col (Sum.inr cα) ∧
              di.symm ∈ lrItemTour h2c col (Sum.inr cα) := by
            rcases hdart_pair di α rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1.symm ▸ hbα_it, h2.symm ▸ htα_it⟩
            · exact ⟨h1.symm ▸ htα_it, h2.symm ▸ hbα_it⟩
          by_cases hc_eq : cα.1 = cβ.1
          · -- **Subcase 1c: Same child `cα = cβ`**.
            cases hcα_col : col α <;> cases hcβ_col : col β
            · -- Both `false`: decreasing-`top` sort on `leftBotList`.
              obtain ⟨hdi1, hdi2⟩ := (horient di α rfl hα_cot hdi_lt).2.1 hu_r hcα_col
              obtain ⟨hdj1, hdj2⟩ := (horient dj β rfl hβ_cot hdj_lt).2.1 huβ_ne hcβ_col
              rw [hdi1, hdj1] at ha1_lt_b1; rw [hdi2, hdj2] at ha2_lt_b2
              have hbotβ_L : lrBotDart hTr β ∈ lrLeftBotList h2c col cα := by
                refine (mem_lrLeftBotList_iff h2c col cα _).mpr
                  ((mem_lrBotFinset hTr col uα cα.1 false _).mpr
                    ⟨by rw [lrBotDart_edge]; exact hβ_cot, by rw [lrBotDart_fst]; exact heq_u.symm,
                     by rw [lrBotDart_snd]; exact hc_eq ▸ hcβ_t, ?_⟩)
                have hEq : (⟨(lrBotDart hTr β).edge, (lrBotDart hTr β).edge_mem⟩ : H.edgeSet) = β :=
                  Subtype.ext (lrBotDart_edge hTr β)
                rwa [hEq]
              have htβ_sub' : lrTopDart hTr β ∈ lrSubtreeTour h2c col cα.1 cα.2.ne_root :=
                (mem_lrSubtreeTour_iff h2c col cα.2.ne_root _).mpr
                  (by rw [lrTopDart_fst]; exact hc_eq ▸ hcβ_t)
              have hsub_c := lrSubtreeTour_contiguous h2c col _ cα.1 cα.2.ne_root rfl
              have htop_lt_c := (hsub_c.idxOf_lt_iff hnd_F htα_sub htβ_sub').mp ha2_lt_b2
              have hbot_lt_L := idxOf_lt_lrLeftBotList h2c col cα hbotβ_L (hαL hcα_col).1
                (by rw [lrBotDart_symm]; exact htβ_sub')
                (by rw [lrBotDart_symm, lrBotDart_symm]; exact htop_lt_c)
              have hbot_lt_F : pos (lrBotDart hTr β) < pos (lrBotDart hTr α) :=
                ((lrLeftBotList_contiguous h2c col hu_r cα).idxOf_lt_iff hnd_F
                  hbotβ_L (hαL hcα_col).1).mpr hbot_lt_L
              omega
            · -- `col α = false, col β = true`: apply `(R1)` `lrItemRank_lt_of_sameSrc` at `m`!
              obtain ⟨_, hdi2⟩ := (horient di α rfl hα_cot hdi_lt).2.1 hu_r hcα_col
              obtain ⟨hdj1, _⟩ := (horient dj β rfl hβ_cot hdj_lt).2.2 huβ_ne hcβ_col
              rw [hdi2, hdj1] at hb1_lt_a2
              set m := treeMeet hT r (tremauxTgt hTr α) (tremauxTgt hTr β)
              have hcα_m : hT.IsAncestor r cα.1 m :=
                (isAncestor_treeMeet_iff hT).mpr ⟨hcα_t, hc_eq ▸ hcβ_t⟩
              have hm_ne_r : m ≠ r := by
                intro hr; rw [hr] at hcα_m
                exact cα.2.ne_root (hT.isAncestor_root_iff.mp hcα_m)
              have huα_lt_m : TreeLt hT r uα m :=
                (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cα.2.isAncestor hcα_m,
                  fun h ↦ cα.2.ne (hT.isAncestor_antisymm cα.2.isAncestor
                    (show hT.IsAncestor r cα.1 uα from h.symm ▸ hcα_m))⟩
              obtain ⟨Xα, hXα_ret, hXα_top⟩ := exists_lrItem_of_anc h2c col hα_cot huα_lt_m
                (treeMeet_isAncestor_left hT r _ _)
              obtain ⟨Xβ, hXβ_ret, hXβ_top⟩ := exists_lrItem_of_anc h2c col hβ_cot
                (heq_u ▸ huα_lt_m) (treeMeet_isAncestor_right hT r _ _)
              have hXY : Xα ≠ Xβ := lrItem_ne_of_treeMeet hTr hα_ne_β rfl hXα_ret hXβ_ret
              have hpos_u : 0 < T.dist r uα := by
                by_contra h0
                have hd0 : T.dist r uα = 0 := by omega
                exact hu_r ((T.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
                  (not_not.mpr (hT.connected r uα))).symm
              have hrank := lrItemRank_lt_of_sameSrc h2c hcol hm_ne_r hXY hXα_ret hXβ_ret
                hpos_u heq_u hcα_col hcβ_col
              have htop_lt : pos (lrTopDart hTr α) < pos (lrTopDart hTr β) :=
                topIdx_lt_of_rank_lt h2c col hm_ne_r hrank hXα_top hXβ_top
              omega
            · -- `col α = true, col β = false`: `bot β` precedes `top α` inside `itemTour cα`.
              obtain ⟨hdi1, _⟩ := (horient di α rfl hα_cot hdi_lt).2.2 hu_r hcα_col
              obtain ⟨hdj1, _⟩ := (horient dj β rfl hβ_cot hdj_lt).2.1 huβ_ne hcβ_col
              rw [hdi1, hdj1] at ha1_lt_b1
              have hbotβ_L : lrBotDart hTr β ∈ lrLeftBotList h2c col cα := by
                refine (mem_lrLeftBotList_iff h2c col cα _).mpr
                  ((mem_lrBotFinset hTr col uα cα.1 false _).mpr
                    ⟨by rw [lrBotDart_edge]; exact hβ_cot, by rw [lrBotDart_fst]; exact heq_u.symm,
                     by rw [lrBotDart_snd]; exact hc_eq ▸ hcβ_t, ?_⟩)
                have hEq : (⟨(lrBotDart hTr β).edge, (lrBotDart hTr β).edge_mem⟩ : H.edgeSet) = β :=
                  Subtype.ext (lrBotDart_edge hTr β)
                rwa [hEq]
              have hsub_it := lrItemTour_contiguous h2c col hu_r (Sum.inr cα)
              have hnd_it : (lrItemTour h2c col (Sum.inr cα)).Nodup := hsub_it.nodup hnd_F
              have hbotβ_it : lrBotDart hTr β ∈ lrItemTour h2c col (Sum.inr cα) := by
                rw [lrItemTour_inr]; simp only [List.mem_append]
                exact Or.inl (Or.inl (Or.inl hbotβ_L))
              have hlt_it : (lrItemTour h2c col (Sum.inr cα)).idxOf (lrBotDart hTr β) <
                  (lrItemTour h2c col (Sum.inr cα)).idxOf (lrTopDart hTr α) := by
                rw [lrItemTour_inr] at hnd_it ⊢
                have hnd_LR : (lrLeftBotList h2c col cα ++
                    lrSubtreeTour h2c col cα.1 cα.2.ne_root).Nodup :=
                  (List.nodup_append.mp (List.nodup_append.mp hnd_it).1).1
                rw [idxOf_append_left (List.mem_append_left _ (List.mem_append_left _ hbotβ_L))
                  (List.mem_append_left _ (List.mem_append_right _ htα_sub)),
                  idxOf_append_left (List.mem_append_left _ hbotβ_L)
                    (List.mem_append_right _ htα_sub)]
                exact idxOf_lt_of_append hnd_LR hbotβ_L htα_sub
              have hlt_F : pos (lrBotDart hTr β) < pos (lrTopDart hTr α) :=
                (hsub_it.idxOf_lt_iff hnd_F hbotβ_it htα_it).mpr hlt_it
              omega
            · -- Both `true`: decreasing-`top` sort on `rightBotList`.
              obtain ⟨hdi1, hdi2⟩ := (horient di α rfl hα_cot hdi_lt).2.2 hu_r hcα_col
              obtain ⟨hdj1, hdj2⟩ := (horient dj β rfl hβ_cot hdj_lt).2.2 huβ_ne hcβ_col
              rw [hdi1, hdj1] at ha1_lt_b1; rw [hdi2, hdj2] at ha2_lt_b2
              have hbotβ_R : lrBotDart hTr β ∈ lrRightBotList h2c col cα := by
                refine (mem_lrRightBotList_iff h2c col cα _).mpr
                  ((mem_lrBotFinset hTr col uα cα.1 true _).mpr
                    ⟨by rw [lrBotDart_edge]; exact hβ_cot, by rw [lrBotDart_fst]; exact heq_u.symm,
                     by rw [lrBotDart_snd]; exact hc_eq ▸ hcβ_t, ?_⟩)
                have hEq : (⟨(lrBotDart hTr β).edge, (lrBotDart hTr β).edge_mem⟩ : H.edgeSet) = β :=
                  Subtype.ext (lrBotDart_edge hTr β)
                rwa [hEq]
              have htβ_sub' : lrTopDart hTr β ∈ lrSubtreeTour h2c col cα.1 cα.2.ne_root :=
                (mem_lrSubtreeTour_iff h2c col cα.2.ne_root _).mpr
                  (by rw [lrTopDart_fst]; exact hc_eq ▸ hcβ_t)
              have hsub_c := lrSubtreeTour_contiguous h2c col _ cα.1 cα.2.ne_root rfl
              have htop_lt_c := (hsub_c.idxOf_lt_iff hnd_F htα_sub htβ_sub').mp ha1_lt_b1
              have hbot_lt_R := idxOf_lt_lrRightBotList h2c col cα hbotβ_R (hαR hcα_col).1
                (by rw [lrBotDart_symm]; exact htβ_sub')
                (by rw [lrBotDart_symm, lrBotDart_symm]; exact htop_lt_c)
              have hbot_lt_F : pos (lrBotDart hTr β) < pos (lrBotDart hTr α) :=
                ((lrRightBotList_contiguous h2c col hu_r cα).idxOf_lt_iff hnd_F
                  hbotβ_R (hαR hcα_col).1).mpr hbot_lt_R
              omega
          · -- **Subcase 1b: Distinct children `cα ≠ cβ` of `uα`**: disjoint item blocks!
            have hdj_in_cα : dj ∈ lrItemTour h2c col (Sum.inr cα) :=
              (lrItemTour_contiguous h2c col hu_r (Sum.inr cα)).mem_of_idxOf_between hnd_F
                hdi_it.1 hdi_it.2 (hmem_F dj) (le_of_lt ha1_lt_b1) (le_of_lt hb1_lt_a2)
            have hdj_cα : hT.IsAncestor r cα.1 dj.fst ∨ hT.IsAncestor r cα.1 dj.snd := by
              rw [lrItemTour_inr] at hdj_in_cα
              simp only [List.mem_append, List.mem_singleton] at hdj_in_cα
              rcases hdj_in_cα with ((hL | hsub) | hEq) | hR
              · exact Or.inr ((mem_lrBotFinset hTr col uα cα.1 false dj).mp
                  ((mem_lrLeftBotList_iff h2c col cα dj).mp hL)).2.2.1
              · exact Or.inl ((mem_lrSubtreeTour_iff h2c col cα.2.ne_root dj).mp hsub)
              · exact Or.inr (by rw [hEq, lrChildDart_snd]; exact hT.isAncestor_refl r cα.1)
              · exact Or.inr ((mem_lrBotFinset hTr col uα cα.1 true dj).mp
                  ((mem_lrRightBotList_iff h2c col cα dj).mp hR)).2.2.1
            have hdj_endpoints : (dj.fst = uβ ∧ hT.IsAncestor r cβ.1 dj.snd) ∨
                (dj.snd = uβ ∧ hT.IsAncestor r cβ.1 dj.fst) := by
              rcases hdart_pair dj β rfl with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1, lrBotDart_fst, lrBotDart_snd]; exact Or.inl ⟨rfl, hcβ_t⟩
              · rw [h1, lrTopDart_fst, lrTopDart_snd]; exact Or.inr ⟨rfl, hcβ_t⟩
            have hcβ_ch : hT.IsChild r uα cβ.1 := heq_u ▸ cβ.2
            rcases hdj_endpoints with ⟨hfst, hsnd⟩ | ⟨hsnd, hfst⟩
            · rcases hdj_cα with h1 | h2
              · rw [hfst, ← heq_u] at h1
                exact cα.2.ne (hT.isAncestor_antisymm cα.2.isAncestor h1)
              · exact Set.disjoint_left.mp
                  (hT.disjoint_sector_of_isChild_ne cα.2 hcβ_ch hc_eq) h2 hsnd
            · rcases hdj_cα with h1 | h2
              · exact Set.disjoint_left.mp
                  (hT.disjoint_sector_of_isChild_ne cα.2 hcβ_ch hc_eq) h1 hfst
              · rw [hsnd, ← heq_u] at h2
                exact cα.2.ne (hT.isAncestor_antisymm cα.2.isAncestor h2)
      · -- **Case 2: `uα ≺ uβ`** (so `uβ ≠ r`).
        have huα_lt_uβ : TreeLt hT r uα uβ := (treeLt_iff hT).mpr ⟨hαβ, heq_u⟩
        have huβ_ne : uβ ≠ r := fun hr ↦
          heq_u ((hT.isAncestor_root_iff.mp (hr ▸ hαβ)).trans hr.symm)
        obtain ⟨cβ, hcβ_t, _, htβ_it, hbβ_it, _, _⟩ := (hedge_ord β hβ_cot).2 huβ_ne
        have hdj_it : dj ∈ lrItemTour h2c col (Sum.inr cβ) ∧
            dj.symm ∈ lrItemTour h2c col (Sum.inr cβ) := by
          rcases hdart_pair dj β rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm ▸ hbβ_it, h2.symm ▸ htβ_it⟩
          · exact ⟨h1.symm ▸ htβ_it, h2.symm ▸ hbβ_it⟩
        have hdis_it : di.symm ∈ lrItemTour h2c col (Sum.inr cβ) :=
          (lrItemTour_contiguous h2c col huβ_ne (Sum.inr cβ)).mem_of_idxOf_between hnd_F
            hdj_it.1 hdj_it.2 (hmem_F di.symm) (le_of_lt hb1_lt_a2) (le_of_lt ha2_lt_b2)
        have hdis_sub : di.symm ∈ lrSubtreeTour h2c col cβ.1 cβ.2.ne_root := by
          rw [lrItemTour_inr] at hdis_it
          simp only [List.mem_append, List.mem_singleton] at hdis_it
          rcases hdis_it with ((hL | hsub) | hEq) | hR
          · have hmem := (mem_lrBotFinset hTr col uβ cβ.1 false _).mp
              ((mem_lrLeftBotList_iff h2c col cβ _).mp hL)
            have hanc_s : hT.IsAncestor r di.symm.fst di.symm.snd :=
              hmem.2.1.symm ▸ hT.isAncestor_trans cβ.2.isAncestor hmem.2.2.1
            have hsym : α.1 = s(di.symm.fst, di.symm.snd) := (Dart.edge_symm di).symm
            obtain ⟨hsrc, _⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr hsym hanc_s
            exact (heq_u (hsrc.trans hmem.2.1)).elim
          · exact hsub
          · have h1 : di.symm.fst = uβ := by rw [hEq, lrChildDart_fst]
            have h2 : di.symm.snd = cβ.1 := by rw [hEq, lrChildDart_snd]
            have hadj : T.Adj di.symm.fst di.symm.snd := by rw [h1, h2]; exact cβ.2.adj
            exact (hcot_i hadj.symm).elim
          · have hmem := (mem_lrBotFinset hTr col uβ cβ.1 true _).mp
              ((mem_lrRightBotList_iff h2c col cβ _).mp hR)
            have hanc_s : hT.IsAncestor r di.symm.fst di.symm.snd :=
              hmem.2.1.symm ▸ hT.isAncestor_trans cβ.2.isAncestor hmem.2.2.1
            have hsym : α.1 = s(di.symm.fst, di.symm.snd) := (Dart.edge_symm di).symm
            obtain ⟨hsrc, _⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr hsym hanc_s
            exact (heq_u (hsrc.trans hmem.2.1)).elim
        have hdis_eq : di.symm = lrTopDart hTr α := by
          rcases hdart_pair di α rfl with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exfalso
            have h1 := (mem_lrSubtreeTour_iff h2c col cβ.2.ne_root _).mp (h2 ▸ hdis_sub)
            rw [lrBotDart_fst] at h1
            exact huα_lt_uβ.ne (hT.isAncestor_antisymm huα_lt_uβ.isAncestor
              (hT.isAncestor_trans cβ.2.isAncestor h1))
        have hcβ_tα : hT.IsAncestor r cβ.1 (tremauxTgt hTr α) := by
          have h1 := (mem_lrSubtreeTour_iff h2c col cβ.2.ne_root _).mp (hdis_eq ▸ hdis_sub)
          rwa [lrTopDart_fst] at h1
        set m := treeMeet hT r (tremauxTgt hTr α) (tremauxTgt hTr β)
        have hcβ_m : hT.IsAncestor r cβ.1 m := (isAncestor_treeMeet_iff hT).mpr ⟨hcβ_tα, hcβ_t⟩
        have hm_ne_r : m ≠ r := by
          intro hr; rw [hr] at hcβ_m
          exact cβ.2.ne_root (hT.isAncestor_root_iff.mp hcβ_m)
        have huβ_lt_m : TreeLt hT r uβ m :=
          (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cβ.2.isAncestor hcβ_m,
            fun h ↦ cβ.2.ne (hT.isAncestor_antisymm cβ.2.isAncestor
              (show hT.IsAncestor r cβ.1 uβ from h.symm ▸ hcβ_m))⟩
        have huα_lt_m : TreeLt hT r uα m := huα_lt_uβ.trans huβ_lt_m
        obtain ⟨Xα, hXα_ret, hXα_top⟩ := exists_lrItem_of_anc h2c col hα_cot huα_lt_m
          (treeMeet_isAncestor_left hT r _ _)
        obtain ⟨Xβ, hXβ_ret, hXβ_top⟩ := exists_lrItem_of_anc h2c col hβ_cot huβ_lt_m
          (treeMeet_isAncestor_right hT r _ _)
        have hXY : Xα ≠ Xβ := lrItem_ne_of_treeMeet hTr hα_ne_β rfl hXα_ret hXβ_ret
        cases hcβ_col : col β
        · obtain ⟨_, hdj2⟩ := (horient dj β rfl hβ_cot hdj_lt).2.1 huβ_ne hcβ_col
          rw [hdis_eq, hdj2] at ha2_lt_b2
          have hrank := lrItemRank_lt_of_ltSrc_left h2c hcol hm_ne_r (Ne.symm hXY)
            hXβ_ret hXα_ret huα_lt_uβ hcβ_col
          have htop_lt : pos (lrTopDart hTr β) < pos (lrTopDart hTr α) :=
            topIdx_lt_of_rank_lt h2c col hm_ne_r hrank hXβ_top hXα_top
          omega
        · obtain ⟨hdj1, _⟩ := (horient dj β rfl hβ_cot hdj_lt).2.2 huβ_ne hcβ_col
          rw [hdj1, hdis_eq] at hb1_lt_a2
          have hrank := lrItemRank_lt_of_ltSrc_right h2c hcol hm_ne_r hXY
            hXα_ret hXβ_ret huα_lt_uβ hcβ_col
          have htop_lt : pos (lrTopDart hTr α) < pos (lrTopDart hTr β) :=
            topIdx_lt_of_rank_lt h2c col hm_ne_r hrank hXα_top hXβ_top
          omega
    · by_cases hβα : hT.IsAncestor r uβ uα
      · -- **Case 3: `uβ ≺ uα`** (so `uα ≠ r`).
        have heq_u : uβ ≠ uα := fun h ↦ hαβ (h ▸ hT.isAncestor_refl r uβ)
        have huβ_lt_uα : TreeLt hT r uβ uα := (treeLt_iff hT).mpr ⟨hβα, heq_u⟩
        have huα_ne : uα ≠ r := fun hr ↦
          heq_u ((hT.isAncestor_root_iff.mp (hr ▸ hβα)).trans hr.symm)
        obtain ⟨cα, hcα_t, _, htα_it, hbα_it, _, _⟩ := (hedge_ord α hα_cot).2 huα_ne
        have hdi_it : di ∈ lrItemTour h2c col (Sum.inr cα) ∧
            di.symm ∈ lrItemTour h2c col (Sum.inr cα) := by
          rcases hdart_pair di α rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1.symm ▸ hbα_it, h2.symm ▸ htα_it⟩
          · exact ⟨h1.symm ▸ htα_it, h2.symm ▸ hbα_it⟩
        have hdj_it : dj ∈ lrItemTour h2c col (Sum.inr cα) :=
          (lrItemTour_contiguous h2c col huα_ne (Sum.inr cα)).mem_of_idxOf_between hnd_F
            hdi_it.1 hdi_it.2 (hmem_F dj) (le_of_lt ha1_lt_b1) (le_of_lt hb1_lt_a2)
        have hdj_sub : dj ∈ lrSubtreeTour h2c col cα.1 cα.2.ne_root := by
          rw [lrItemTour_inr] at hdj_it
          simp only [List.mem_append, List.mem_singleton] at hdj_it
          rcases hdj_it with ((hL | hsub) | hEq) | hR
          · have hmem := (mem_lrBotFinset hTr col uα cα.1 false _).mp
              ((mem_lrLeftBotList_iff h2c col cα _).mp hL)
            have hanc_s : hT.IsAncestor r dj.fst dj.snd :=
              hmem.2.1.symm ▸ hT.isAncestor_trans cα.2.isAncestor hmem.2.2.1
            obtain ⟨hsrc, _⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr (e := β) rfl hanc_s
            exact (heq_u (hsrc.trans hmem.2.1)).elim
          · exact hsub
          · have h1 : dj.fst = uα := by rw [hEq, lrChildDart_fst]
            have h2 : dj.snd = cα.1 := by rw [hEq, lrChildDart_snd]
            have hadj : T.Adj dj.fst dj.snd := by rw [h1, h2]; exact cα.2.adj
            exact (hcot_j hadj).elim
          · have hmem := (mem_lrBotFinset hTr col uα cα.1 true _).mp
              ((mem_lrRightBotList_iff h2c col cα _).mp hR)
            have hanc_s : hT.IsAncestor r dj.fst dj.snd :=
              hmem.2.1.symm ▸ hT.isAncestor_trans cα.2.isAncestor hmem.2.2.1
            obtain ⟨hsrc, _⟩ := tremauxSrc_tgt_eq_of_isAncestor hTr (e := β) rfl hanc_s
            exact (heq_u (hsrc.trans hmem.2.1)).elim
        have hdj_eq : dj = lrTopDart hTr β := by
          rcases hdart_pair dj β rfl with ⟨h1, _⟩ | ⟨h1, _⟩
          · exfalso
            have h1' := (mem_lrSubtreeTour_iff h2c col cα.2.ne_root _).mp (h1 ▸ hdj_sub)
            rw [lrBotDart_fst] at h1'
            exact huβ_lt_uα.ne (hT.isAncestor_antisymm huβ_lt_uα.isAncestor
              (hT.isAncestor_trans cα.2.isAncestor h1'))
          · exact h1
        have hcα_tβ : hT.IsAncestor r cα.1 (tremauxTgt hTr β) := by
          have h1 := (mem_lrSubtreeTour_iff h2c col cα.2.ne_root _).mp (hdj_eq ▸ hdj_sub)
          rwa [lrTopDart_fst] at h1
        set m := treeMeet hT r (tremauxTgt hTr α) (tremauxTgt hTr β)
        have hcα_m : hT.IsAncestor r cα.1 m := (isAncestor_treeMeet_iff hT).mpr ⟨hcα_t, hcα_tβ⟩
        have hm_ne_r : m ≠ r := by
          intro hr; rw [hr] at hcα_m
          exact cα.2.ne_root (hT.isAncestor_root_iff.mp hcα_m)
        have huα_lt_m : TreeLt hT r uα m :=
          (treeLt_iff hT).mpr ⟨hT.isAncestor_trans cα.2.isAncestor hcα_m,
            fun h ↦ cα.2.ne (hT.isAncestor_antisymm cα.2.isAncestor
              (show hT.IsAncestor r cα.1 uα from h.symm ▸ hcα_m))⟩
        have huβ_lt_m : TreeLt hT r uβ m := huβ_lt_uα.trans huα_lt_m
        obtain ⟨Xα, hXα_ret, hXα_top⟩ := exists_lrItem_of_anc h2c col hα_cot huα_lt_m
          (treeMeet_isAncestor_left hT r _ _)
        obtain ⟨Xβ, hXβ_ret, hXβ_top⟩ := exists_lrItem_of_anc h2c col hβ_cot huβ_lt_m
          (treeMeet_isAncestor_right hT r _ _)
        have hXY : Xα ≠ Xβ := lrItem_ne_of_treeMeet hTr hα_ne_β rfl hXα_ret hXβ_ret
        cases hcα_col : col α
        · obtain ⟨_, hdi2⟩ := (horient di α rfl hα_cot hdi_lt).2.1 huα_ne hcα_col
          rw [hdj_eq, hdi2] at hb1_lt_a2
          have hrank := lrItemRank_lt_of_ltSrc_left h2c hcol hm_ne_r hXY
            hXα_ret hXβ_ret huβ_lt_uα hcα_col
          have htop_lt : pos (lrTopDart hTr α) < pos (lrTopDart hTr β) :=
            topIdx_lt_of_rank_lt h2c col hm_ne_r hrank hXα_top hXβ_top
          omega
        · obtain ⟨hdi1, _⟩ := (horient di α rfl hα_cot hdi_lt).2.2 huα_ne hcα_col
          rw [hdi1, hdj_eq] at ha1_lt_b1
          have hrank := lrItemRank_lt_of_ltSrc_right h2c hcol hm_ne_r (Ne.symm hXY)
            hXβ_ret hXα_ret huβ_lt_uα hcα_col
          have htop_lt : pos (lrTopDart hTr β) < pos (lrTopDart hTr α) :=
            topIdx_lt_of_rank_lt h2c col hm_ne_r hrank hXβ_top hXα_top
          omega
      · -- **Case 4: `uα` and `uβ` incomparable**: disjoint subtree intervals!
        have huα_ne : uα ≠ r := fun hr ↦ hαβ (hr ▸ hT.isAncestor_root r uβ)
        have huβ_ne : uβ ≠ r := fun hr ↦ hβα (hr ▸ hT.isAncestor_root r uα)
        have hdi_sub := hboth_in di α rfl huα_ne
        have hdj_in_uα : dj ∈ lrSubtreeTour h2c col uα huα_ne :=
          (lrSubtreeTour_contiguous h2c col _ uα huα_ne rfl).mem_of_idxOf_between hnd_F
            hdi_sub.1 hdi_sub.2 (hmem_F dj) (le_of_lt ha1_lt_b1) (le_of_lt hb1_lt_a2)
        have hdj_fst : hT.IsAncestor r uα dj.fst :=
          (mem_lrSubtreeTour_iff h2c col huα_ne dj).mp hdj_in_uα
        have hdj_uβ : hT.IsAncestor r uβ dj.fst :=
          (mem_lrSubtreeTour_iff h2c col huβ_ne dj).mp (hboth_in dj β rfl huβ_ne).1
        rcases isAncestor_total_of_isAncestor hT hdj_fst hdj_uβ with h1 | h2
        · exact hαβ h1
        · exact hβα h2
  -- Deduce Euler characteristic 2 and build `PlanarRotation H`!
  have heul_nat := (c.isNoncrossingMatching_permCongr_matching_iff e he_rot).mp hnc
  have hcard_dart : Nat.card H.Dart = F.length := by
    rw [Nat.card_congr e, Nat.card_fin]
  have heul : (orbitCount ρ : ℤ) + orbitCount (dartRev H) + orbitCount (dartRev H * ρ) =
      (Nat.card H.Dart : ℤ) + 2 := by
    have heul_nat' :
        orbitCount (dartRev H * ρ) + orbitCount ρ + orbitCount (dartRev H) = F.length + 2 :=
      heul_nat
    rw [hcard_dart]; omega
  let P : PlanarRotation H :=
    { rot := ρ
      fst_rot := lrRot_fst h2c col
      sameCycle_of_fst_eq := fun _ _ h ↦ lrRot_sameCycle h2c col h
      euler_eq_two := heul }
  exact (SimpleGraph.isTopologicallyPlanar_iff_isWagnerPlanar H).mpr
    (P.isWagnerPlanar hconn hne_dart)

/-- **de Fraysseix–Rosenstiehl Theorem (Sufficiency)** (`main.tex:573–576`):
every finite graph admitting a Trémaux tree `(T, r)` and a valid Left-Right `2`-coloring of its
cotree edges is topologically planar. -/
theorem isTopologicallyPlanar_of_lrColoring [Finite V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) (col : H.edgeSet → Bool) (hcol : IsValidLRColoring hTr col) :
    H.IsTopologicallyPlanar :=
  isTopologicallyPlanar_of_lrColoring_of_twoConn_base
    (fun hTr' col' h4 h2c hcol' ↦
      isTopologicallyPlanar_of_twoConn_lrColoring hTr' col' h4 h2c hcol')
    hTr col hcol

/-- **de Fraysseix–Rosenstiehl Left-Right Planarity Theorem** (`arXiv:1804.07143`, Section 5,
Theorem 3, `main.tex:573–576`): a finite graph `H` equipped with a Trémaux tree `(T, r)` is
topologically planar if and only if its cotree edges admit a valid Left-Right `2`-coloring
satisfying P1, P2, and P3. -/
theorem fraysseix_rosenstiehl_theorem [Finite V] {H T : SimpleGraph V} {r : V}
    (hTr : IsTremauxTree H r T) :
    H.IsTopologicallyPlanar ↔ ∃ col : H.edgeSet → Bool, IsValidLRColoring hTr col :=
  ⟨exists_lrColoring_of_isTopologicallyPlanar hTr,
   fun ⟨col, hcol⟩ ↦ isTopologicallyPlanar_of_lrColoring hTr col hcol⟩

end LeftRightSufficiency

end Papers.arxiv_1804_07143
