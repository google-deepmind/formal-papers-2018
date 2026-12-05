module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.DynamicBlockSgDelCur
import Mathlib.Tactic.Linarith

/-!
# Full Specification of `deleteFromSg` and Read Preservation

This module proves the old-version branch (`e.ver < st.vCur`) of `deleteFromSg`, combines it with
the current-version branches from `DynamicBlockSgDelCur` into `deleteFromSg_spec`, and establishes
logical read preservation `deleteFromSg_read_eq`.

## Main results

* `deleteFromSg_branch_old`: specification when `e.ver < st.vCur` (`sgId ∈ st.verSgs e.ver`).
* `deleteFromSg_spec`: complete specification of `deleteFromSg st sgId s` across all four branches.
* `deleteFromSg_read_eq`: logical read preservation on all unaffected blocks.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Branch 3 (`e.ver < st.vCur`, `sgId ∈ st.verSgs e.ver`) -/

/-- Specification of `deleteFromSg` when `e.ver < st.vCur` (`sgId ∈ st.verSgs e.ver`). -/
theorem deleteFromSg_branch_old {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (hmem_act : sgId ∈ allActiveSgIds st) (hsg : st.sgMap sgId = some e)
    (hval : e.idx.vals s = some B_u) (hlat : st.latestSg ≠ some sgId) (hcur : e.ver ≠ st.vCur) :
    DeleteFromSgPost w maxBu extra extraVer st sgId e s B_u (deleteFromSg st sgId s) := by
  obtain ⟨he_inv, he_pos, _, hloc⟩ := sgStore_entry_info h hsg
  have hs_some : (e.idx.vals s).isSome = true := by simp [hval]
  obtain ⟨he1_inv, he1_ver, he1_sz, he1_vals, he1_part⟩ :=
    SubgroupEntry.deleteChain_spec he_inv hs_some
  have hsg_not_extra : sgId ∉ extra.toList := fun hex =>
    (List.nodup_append.mp h.hnd_all).2.2 sgId hmem_act sgId hex rfl
  have hex_ne_sg : ∀ did, extra = some did → did ≠ sgId := fun did heq hds => by
    subst hds; exact hsg_not_extra (by rw [heq]; simp)
  have hact_nd : (allActiveSgIds st).Nodup := (List.nodup_append.mp h.hnd_all).1
  have hflat_nd : ((List.range st.vCur).flatMap st.verSgs ++ st.curFull).Nodup := by
    have hnd := hact_nd; simp only [allActiveSgIds_eq] at hnd
    exact (List.nodup_append.mp hnd).1
  have hsg_lt_next : sgId < st.nextSgId :=
    h.hact_lt sgId (List.mem_append.mpr (Or.inl hmem_act))
  have hsg_not_free : sgId ∉ st.freeSgIds := fun hf =>
    (h.hfree_disj sgId hf).1 (List.mem_append.mpr (Or.inl hmem_act))
  have hv_lt : e.ver < st.vCur := by
    rcases hloc with ⟨hlt, _⟩ | ⟨heq, _⟩
    · exact hlt
    · exact absurd heq hcur
  have hmem_v : sgId ∈ st.verSgs e.ver := by
    rcases hloc with ⟨_, hm | ⟨hex, _⟩⟩ | ⟨heq, _⟩
    · exact hm
    · exact absurd (hex_ne_sg sgId hex) (by simp)
    · exact absurd heq hcur
  have hnd_range : ((List.range st.vCur).flatMap st.verSgs).Nodup :=
    (List.nodup_append.mp hflat_nd).1
  have hnd_v : (st.verSgs e.ver).Nodup :=
    (List.nodup_flatMap.mp hnd_range).1 e.ver (List.mem_range.mpr hv_lt)
  have hnot_other_v : ∀ u < st.vCur, u ≠ e.ver → sgId ∉ st.verSgs u := by
    intro u hu hne hmu
    obtain ⟨eu, heu, _, heuv, _⟩ := (h.hver_sgs u hu).2 sgId hmu
    rw [hsg] at heu; cases heu; exact hne heuv.symm
  have hnot_cf : sgId ∉ st.curFull := fun hcf =>
    (List.nodup_append.mp hflat_nd).2.2 sgId
      (List.mem_flatMap.mpr ⟨e.ver, List.mem_range.mpr hv_lt, hmem_v⟩) sgId hcf rfl
  have hnot_lat : ∀ lid, st.latestSg = some lid → lid ≠ sgId := fun lid hls heq =>
    hlat (heq ▸ hls)
  set e1 := e.deleteChain s
  set verCnt1 := Function.update st.verChainCnt e.ver (st.verChainCnt e.ver - 1)
  set st' : DynBlockState w :=
    if e1.idx.size = 0 then
      { st with
          sgMap := Function.update st.sgMap sgId none,
          freeSgIds := sgId :: st.freeSgIds,
          verSgs := Function.update st.verSgs e.ver (listEraseOne sgId (st.verSgs e.ver)),
          verChainCnt := verCnt1 }
    else
      { st with
          sgMap := Function.update st.sgMap sgId (some e1),
          verChainCnt := verCnt1 }
  have hst_eq : deleteFromSg st sgId s = st' := by
    simp only [deleteFromSg_eq]; rw [hsg]; dsimp only
    rw [ite_eq_right_iff.mpr (fun hf => by simp [hs_some] at hf),
      ite_eq_right_iff.mpr (fun h1 => absurd h1 hlat),
      ite_eq_right_iff.mpr (fun h2 => absurd h2 hcur)]
  rw [hst_eq]
  have hproj :
      st'.mem = st.mem ∧ st'.fullInit = st.fullInit ∧ st'.numBlocks = st.numBlocks ∧
      st'.threshold = st.threshold ∧ st'.initVal = st.initVal ∧ st'.useChain = st.useChain ∧
      st'.bvBase = st.bvBase ∧ st'.bvEnd = st.bvEnd ∧ st'.bv01 = st.bv01 ∧
      st'.bv10 = st.bv10 ∧ st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧
      st'.nextSgId = st.nextSgId ∧ st'.curFull = st.curFull ∧ st'.latestSg = st.latestSg ∧
      st'.verChainCnt = verCnt1 := by
    dsimp only [st']; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsg_other : ∀ id, id ≠ sgId → st'.sgMap id = st.sgMap id := fun id hne => by
    dsimp only [st']; split_ifs <;> exact Function.update_of_ne hne _ _
  have hsg_self : st'.sgMap sgId = if e1.idx.size = 0 then none else some e1 := by
    dsimp only [st']; split_ifs <;> simp
  have hvs_other : ∀ u, u ≠ e.ver → st'.verSgs u = st.verSgs u := fun u hne => by
    dsimp only [st']; split_ifs
    · exact Function.update_of_ne hne _ _
    · rfl
  have hvs_self : st'.verSgs e.ver =
      if e1.idx.size = 0 then listEraseOne sgId (st.verSgs e.ver) else st.verSgs e.ver := by
    dsimp only [st']; split_ifs <;> simp
  have hother_v_list : ∀ u < st.vCur, u ≠ e.ver →
      sgListChains st'.sgMap (st'.verSgs u) = sgListChains st.sgMap (st.verSgs u) ∧
      sgListMissing st'.sgMap (st'.verSgs u) = sgListMissing st.sgMap (st.verSgs u) := by
    intro u hu hne
    rw [hvs_other u hne]
    have hc : ∀ id ∈ st.verSgs u, st'.sgMap id = st.sgMap id :=
      fun id hid => hsg_other id (fun heq => hnot_other_v u hu hne (by rw [← heq]; exact hid))
    exact ⟨sgListChains_congr hc, sgListMissing_congr hc⟩
  have hv_ch : sgListChains st'.sgMap (st'.verSgs e.ver) + 1 =
      sgListChains st.sgMap (st.verSgs e.ver) := by
    rw [hvs_self]; split_ifs with hz
    · have hc : ∀ id ∈ listEraseOne sgId (st.verSgs e.ver), st'.sgMap id = st.sgMap id :=
        fun id hid => hsg_other id ((listEraseOne_mem_iff hnd_v).mp hid).2
      rw [sgListChains_congr hc]
      have := sgListChains_erase_mem hnd_v hmem_v hsg; omega
    · have hc : st'.sgMap = Function.update st.sgMap sgId (some e1) := by
        dsimp only [st']; simp [hz]
      rw [hc]
      have := sgListChains_update_mem hnd_v hmem_v hsg (e₂ := e1); omega
  have hv_ms : sgListMissing st'.sgMap (st'.verSgs e.ver) ≤
      sgListMissing st.sgMap (st.verSgs e.ver) + 1 := by
    rw [hvs_self]; split_ifs with hz
    · have hc : ∀ id ∈ listEraseOne sgId (st.verSgs e.ver), st'.sgMap id = st.sgMap id :=
        fun id hid => hsg_other id ((listEraseOne_mem_iff hnd_v).mp hid).2
      rw [sgListMissing_congr hc]
      have := sgListMissing_erase_mem hnd_v hmem_v hsg; omega
    · have hc : st'.sgMap = Function.update st.sgMap sgId (some e1) := by
        dsimp only [st']; simp [hz]
      rw [hc]
      have := sgListMissing_update_mem hnd_v hmem_v hsg (e₂ := e1); omega
  have hcf_list : sgListChains st'.sgMap st.curFull = sgListChains st.sgMap st.curFull ∧
      sgListMissing st'.sgMap st.curFull = sgListMissing st.sgMap st.curFull :=
    have hc : ∀ id ∈ st.curFull, st'.sgMap id = st.sgMap id :=
      fun id hid => hsg_other id (fun heq => hnot_cf (by rw [← heq]; exact hid))
    ⟨sgListChains_congr hc, sgListMissing_congr hc⟩
  have hold_ch : oldChains st' + 1 = oldChains st := by
    simp only [oldChains_eq]; rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1]
    have hm := Finset.mem_range.mpr hv_lt
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
    have hrest : (Finset.range st.vCur |>.erase e.ver).sum
        (fun u => sgListChains st'.sgMap (st'.verSgs u)) =
        (Finset.range st.vCur |>.erase e.ver).sum
        (fun u => sgListChains st.sgMap (st.verSgs u)) :=
      Finset.sum_congr rfl fun u hu =>
        (hother_v_list u (Finset.mem_range.mp (Finset.mem_of_mem_erase hu))
          (Finset.mem_erase.mp hu).1).1
    rw [hrest]; omega
  have hcur_ch : curChains st' = curChains st := by
    simp only [curChains_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcf_list.1]
    cases hls : st.latestSg with
    | none => rfl
    | some lid => dsimp only; rw [hsg_other lid (hnot_lat lid hls)]
  have hmiss : sgMissingSlots st' ≤ sgMissingSlots st + 1 := by
    simp only [sgMissingSlots_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcf_list.2]
    have hm := Finset.mem_range.mpr hv_lt
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
    have hrest : (Finset.range st.vCur |>.erase e.ver).sum
        (fun u => sgListMissing st'.sgMap (st'.verSgs u)) =
        (Finset.range st.vCur |>.erase e.ver).sum
        (fun u => sgListMissing st.sgMap (st.verSgs u)) :=
      Finset.sum_congr rfl fun u hu =>
        (hother_v_list u (Finset.mem_range.mp (Finset.mem_of_mem_erase hu))
          (Finset.mem_erase.mp hu).1).2
    rw [hrest]; omega
  have hgold : sgGoldNum st' + e.ver = sgGoldNum st := by
    simp only [sgGoldNum_eq]; rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hcur_ch]
    have hm := Finset.mem_range.mpr hv_lt
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
    have hrest : (Finset.range st.vCur |>.erase e.ver).sum
        (fun u => u * sgListChains st'.sgMap (st'.verSgs u)) =
        (Finset.range st.vCur |>.erase e.ver).sum
        (fun u => u * sgListChains st.sgMap (st.verSgs u)) :=
      Finset.sum_congr rfl fun u hu => by
        rw [(hother_v_list u (Finset.mem_range.mp (Finset.mem_of_mem_erase hu))
          (Finset.mem_erase.mp hu).1).1]
    rw [hrest]
    have hmul : e.ver * sgListChains st.sgMap (st.verSgs e.ver) =
        e.ver * sgListChains st'.sgMap (st'.verSgs e.ver) + e.ver := by
      rw [← hv_ch, Nat.mul_add, Nat.mul_one]
    omega
  have hex_ch : extraSgChains st'.sgMap extra = extraSgChains st.sgMap extra := by
    simp only [extraSgChains_eq]
    cases hxo : extra with
    | none => rfl
    | some did => dsimp only; rw [hsg_other did (hex_ne_sg did hxo)]
  have hod_pair : oldDrainQ st' ≤ oldDrainQ st ∧
      (firstNonEmptyVer st.verSgs 0 st.vCur = some e.ver →
        (st.verSgs e.ver).head? = some sgId → oldDrainQ st' + 1 ≤ oldDrainQ st) := by
    by_cases hz : e1.idx.size = 0
    · refine oldDrainQ_after_verSgs_erase hproj.2.2.2.2.2.2.2.2.2.2.2.1 hv_lt
        (by dsimp only [st']; simp [hz]) hsg_other (by rw [hsg_self]; simp [hz])
        hmem_v hnd_v (fun u hu id hid => by
          obtain ⟨eu, heu, hi, _, hpos⟩ := (h.hver_sgs u hu).2 id hid
          exact ⟨eu, heu, hpos, SubgroupEntry.size_le_w hi⟩)
    · refine oldDrainQ_after_verSgs_dec (e1 := e1) hproj.2.2.2.2.2.2.2.2.2.2.2.1
        (by dsimp only [st']; simp [hz]) hsg (by rw [hsg_self]; simp [hz])
        hsg_other (by omega)
  have hmap_bwd : ∀ id1 e1' (s1 : Fin w) bu1, st'.sgMap id1 = some e1' →
      e1'.idx.vals s1 = some bu1 →
      st'.mem (dynSgIdAddr (e1'.partner s1)) = id1 ∧
      st'.mem (dynSlotAddr (e1'.partner s1)) = s1.val ∧
      ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
        ¬(id0 = sgId ∧ s0 = s) ∧ e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
    intro id1 e1' s1 bu1 hsg1 hv1
    rw [hproj.1]
    by_cases hid : id1 = sgId
    · subst hid; rw [hsg_self] at hsg1
      by_cases hz : e1.idx.size = 0
      · simp only [hz, ↓reduceIte] at hsg1; simp at hsg1
      · simp only [hz, ↓reduceIte] at hsg1; cases hsg1
        rw [he1_vals] at hv1
        have hns : s1 ≠ s := fun heq => by subst heq; simp at hv1
        rw [Function.update_of_ne hns] at hv1
        have hw0 := h.hwf id1 e s1 bu1 hsg hv1
        rw [he1_part]
        exact ⟨hw0.2.1, hw0.2.2.1, id1, e, s1, hsg, hv1, fun p => hns p.2, he1_ver, rfl⟩
    · rw [hsg_other id1 hid] at hsg1
      have hw0 := h.hwf id1 e1' s1 bu1 hsg1 hv1
      exact ⟨hw0.2.1, hw0.2.2.1, id1, e1', s1, hsg1, hv1, fun p => hid p.1, rfl, rfl⟩
  have hmap_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 →
      e0.idx.vals s0 = some bu0 → ¬(id0 = sgId ∧ s0 = s) →
      ∃ id1 e1' s1, st'.sgMap id1 = some e1' ∧ e1'.idx.vals s1 = some bu0 ∧
        e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
    intro id0 e0 s0 bu0 hsg0 hv0 hne
    by_cases hid : id0 = sgId
    · subst hid; rw [hsg] at hsg0; cases hsg0
      have hns : s0 ≠ s := fun hss => hne ⟨rfl, hss⟩
      have hv1 : e1.idx.vals s0 = some bu0 := by
        rw [he1_vals, Function.update_of_ne hns]; exact hv0
      have hpos1 : 0 < e1.idx.size := by
        rw [DynamicSubgroup.size_eq_card he1_inv.1]
        exact Finset.card_pos.mpr ⟨s0, by simp [hv1]⟩
      exact ⟨id0, e1, s0, by rw [hsg_self]; simp [show e1.idx.size ≠ 0 by omega],
        hv1, he1_ver, by rw [he1_part]⟩
    · exact ⟨id0, e0, s0, by rw [hsg_other id0 hid]; exact hsg0, hv0, rfl, rfl⟩
  have hact_mem : ∀ id, id ∈ allActiveSgIds st' ↔
      if e1.idx.size = 0 then id ∈ allActiveSgIds st ∧ id ≠ sgId else id ∈ allActiveSgIds st := by
    intro id
    by_cases hz : e1.idx.size = 0
    · simp only [hz, ↓reduceIte]
      rw [mem_allActiveSgIds_iff, mem_allActiveSgIds_iff]
      rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      constructor
      · rintro (⟨u, hu, hmu⟩ | hcf | hls)
        · by_cases huv : u = e.ver
          · subst huv; rw [hvs_self] at hmu; simp only [hz, ↓reduceIte] at hmu
            rw [listEraseOne_mem_iff hnd_v] at hmu
            exact ⟨Or.inl ⟨e.ver, hu, hmu.1⟩, hmu.2⟩
          · rw [hvs_other u huv] at hmu
            exact ⟨Or.inl ⟨u, hu, hmu⟩, fun heq => hnot_other_v u hu huv (heq ▸ hmu)⟩
        · exact ⟨Or.inr (Or.inl hcf), fun heq => hnot_cf (heq ▸ hcf)⟩
        · exact ⟨Or.inr (Or.inr hls), fun heq => hnot_lat id hls heq⟩
      · rintro ⟨⟨u, hu, hmu⟩ | hcf | hls, hne⟩
        · by_cases huv : u = e.ver
          · subst huv; left
            refine ⟨e.ver, hu, ?_⟩
            rw [hvs_self]; simp only [hz, ↓reduceIte, listEraseOne_mem_iff hnd_v]; exact ⟨hmu, hne⟩
          · left; exact ⟨u, hu, by rw [hvs_other u huv]; exact hmu⟩
        · exact Or.inr (Or.inl hcf)
        · exact Or.inr (Or.inr hls)
    · simp only [hz, ↓reduceIte]
      rw [mem_allActiveSgIds_iff, mem_allActiveSgIds_iff]
      rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hvs_eq : st'.verSgs = st.verSgs := by dsimp only [st']; simp [hz]
      rw [hvs_eq]
  have hnd_all' : (allActiveSgIds st' ++ extra.toList).Nodup := by
    by_cases hz : e1.idx.size = 0
    · have hnd_r' : ((List.range st.vCur).flatMap st'.verSgs).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun u hu => ?_, ?_⟩
        · by_cases huv : u = e.ver
          · subst huv; rw [hvs_self]; simp only [hz, ↓reduceIte]; exact listEraseOne_nodup hnd_v
          · rw [hvs_other u huv]
            exact (List.nodup_flatMap.mp hnd_range).1 u hu
        · refine (List.nodup_flatMap.mp hnd_range).2.imp_of_mem ?_
          intro a b ha hb hdisj x hxa hxb
          have hsub : ∀ u, x ∈ st'.verSgs u → x ∈ st.verSgs u := fun u hu => by
            by_cases huv : u = e.ver
            · subst huv; rw [hvs_self] at hu; simp only [hz, ↓reduceIte] at hu
              exact ((listEraseOne_mem_iff hnd_v).mp hu).1
            · rw [hvs_other u huv] at hu; exact hu
          exact hdisj (hsub a hxa) (hsub b hxb)
      have hsub_act : ∀ x, x ∈ allActiveSgIds st' → x ∈ allActiveSgIds st := fun x hx => by
        have := (hact_mem x).mp hx; simp only [hz, ↓reduceIte] at this; exact this.1
      have hnd_act' : (allActiveSgIds st').Nodup := by
        simp only [allActiveSgIds_eq]
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hnd0 := hact_nd; simp only [allActiveSgIds_eq] at hnd0
        have h1 := List.nodup_append.mp hnd0
        have h2 := List.nodup_append.mp h1.1
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_r', h2.2.1, fun a ha b hb => ?_⟩,
          h1.2.1, fun a ha b hb => ?_⟩
        · have ha0 : a ∈ (List.range st.vCur).flatMap st.verSgs := by
            simp only [List.mem_flatMap, List.mem_range] at ha ⊢
            rcases ha with ⟨u, hu, hmu⟩
            refine ⟨u, hu, ?_⟩
            by_cases huv : u = e.ver
            · subst huv; rw [hvs_self] at hmu; simp only [hz, ↓reduceIte] at hmu
              exact ((listEraseOne_mem_iff hnd_v).mp hmu).1
            · rw [hvs_other u huv] at hmu; exact hmu
          exact h2.2.2 a ha0 b hb
        · have ha0 : a ∈ (List.range st.vCur).flatMap st.verSgs ++ st.curFull := by
            simp only [List.mem_append, List.mem_flatMap, List.mem_range] at ha ⊢
            rcases ha with ⟨u, hu, hmu⟩ | hcf
            · left; refine ⟨u, hu, ?_⟩
              by_cases huv : u = e.ver
              · subst huv; rw [hvs_self] at hmu; simp only [hz, ↓reduceIte] at hmu
                exact ((listEraseOne_mem_iff hnd_v).mp hmu).1
              · rw [hvs_other u huv] at hmu; exact hmu
            · exact Or.inr hcf
          exact h1.2.2 a ha0 b hb
      exact List.nodup_append.mpr ⟨hnd_act', (List.nodup_append.mp h.hnd_all).2.1,
        fun a ha b hb => (List.nodup_append.mp h.hnd_all).2.2 a (hsub_act a ha) b hb⟩
    · have hact_eq : allActiveSgIds st' = allActiveSgIds st := by
        simp only [allActiveSgIds_eq]; dsimp only [st']; simp [hz]
      rw [hact_eq]; exact h.hnd_all
  have hinv' : SgStoreInv w st' maxBu extra extraVer :=
    { huc := hproj.2.2.2.2.2.1.trans h.huc, hfull := hproj.2.1.trans h.hfull,
      ht_le := by rw [hproj.2.2.2.1]; exact h.ht_le, hw13 := h.hw13, hmax_bd := h.hmax_bd,
      hmem_bd := by rw [hproj.1]; exact h.hmem_bd,
      hbv_base := by rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.1]; exact h.hbv_base,
      hbv_end := by rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.1]; exact h.hbv_end,
      hvd := by rw [hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.hvd,
      hnd_all := hnd_all',
      hdom := fun id => by
        rw [List.mem_append, hact_mem id]
        by_cases hid : id = sgId
        · subst hid; rw [hsg_self]
          by_cases hz : e1.idx.size = 0
          · simp [hz, hsg_not_extra]
          · simp [hz, hmem_act]
        · rw [hsg_other id hid, ← h.hdom id, List.mem_append]
          by_cases hz : e1.idx.size = 0 <;> simp [hz, hid],
      hfree_nd := by
        dsimp only [st']; split_ifs
        · exact List.nodup_cons.mpr ⟨hsg_not_free, h.hfree_nd⟩
        · exact h.hfree_nd,
      hfree_disj := fun id hid => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1, List.mem_append, hact_mem id]
        by_cases hz : e1.idx.size = 0
        · simp only [st', hz, ↓reduceIte, List.mem_cons] at hid ⊢
          rcases hid with rfl | hold
          · exact ⟨by simp [hsg_not_extra], hsg_lt_next⟩
          · obtain ⟨hnact, hlt⟩ := h.hfree_disj id hold
            rw [List.mem_append] at hnact
            exact ⟨fun hm => hnact (hm.elim (fun p => Or.inl p.1) Or.inr), hlt⟩
        · simp only [st', hz, ↓reduceIte] at hid ⊢
          rw [← List.mem_append]; exact h.hfree_disj id hid,
      hact_lt := fun id hid => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [List.mem_append, hact_mem id] at hid
        refine h.hact_lt id (List.mem_append.mpr ?_)
        by_cases hz : e1.idx.size = 0
        · simp only [hz, ↓reduceIte] at hid; exact hid.elim (fun p => Or.inl p.1) Or.inr
        · simp only [hz, ↓reduceIte] at hid; exact hid,
      hnext_eq := by
        have hnx := h.hnext_eq
        have htot_eq : sgTotalCount st' =
            if e1.idx.size = 0 then sgTotalCount st - 1 else sgTotalCount st := by
          simp only [sgTotalCount_eq]
          rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          by_cases hz : e1.idx.size = 0
          · simp only [hz, ↓reduceIte]
            have hm := Finset.mem_range.mpr hv_lt
            rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, hvs_self]
            simp only [hz, ↓reduceIte]
            have hrest : (Finset.range st.vCur |>.erase e.ver).sum
                (fun u => (st'.verSgs u).length) =
                (Finset.range st.vCur |>.erase e.ver).sum (fun u => (st.verSgs u).length) :=
              Finset.sum_congr rfl fun u hu => by rw [hvs_other u (Finset.mem_erase.mp hu).1]
            rw [hrest, ← listEraseOne_length_mem hmem_v]; omega
          · simp only [hz, ↓reduceIte]
            have hvs_eq : st'.verSgs = st.verSgs := by dsimp only [st']; simp [hz]
            rw [hvs_eq]
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1, htot_eq]
        by_cases hz : e1.idx.size = 0
        · have hpos_tot : 1 ≤ sgTotalCount st := by
            simp only [sgTotalCount_eq]
            have hle : (st.verSgs e.ver).length ≤
                (Finset.range st.vCur).sum (fun u => (st.verSgs u).length) := by
              have := Finset.add_sum_erase (Finset.range st.vCur)
                (fun u => (st.verSgs u).length) (Finset.mem_range.mpr hv_lt)
              omega
            have hpos_v : 1 ≤ (st.verSgs e.ver).length := by
              have := listEraseOne_length_mem hmem_v; omega
            omega
          simp only [st', hz, ↓reduceIte, List.length_cons] at hnx ⊢; omega
        · simp only [st', hz, ↓reduceIte] at hnx ⊢; exact hnx,
      hnext_bd := by rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.hnext_bd,
      hver_hi := fun v hv => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hvs_other v (by omega)]; exact h.hver_hi v hv,
      hcnt_hi := fun v hv => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        dsimp only [verCnt1]; rw [Function.update_of_ne (by omega)]; exact h.hcnt_hi v hv,
      hver_sgs := fun v hv => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hex_ch]
        by_cases huv : v = e.ver
        · subst huv
          obtain ⟨hc, hm⟩ := h.hver_sgs e.ver hv
          dsimp only [verCnt1]; rw [Function.update_self]
          refine ⟨by omega, fun id hid => ?_⟩
          by_cases hz : e1.idx.size = 0
          · rw [hvs_self] at hid; simp only [hz, ↓reduceIte] at hid
            rw [listEraseOne_mem_iff hnd_v] at hid
            rw [hsg_other id hid.2]; exact hm id hid.1
          · rw [hvs_self] at hid; simp only [hz, ↓reduceIte] at hid
            by_cases hids : id = sgId
            · subst hids
              exact ⟨e1, by rw [hsg_self]; simp [hz], he1_inv, he1_ver, by omega⟩
            · rw [hsg_other id hids]; exact hm id hid
        · obtain ⟨hc, hm⟩ := h.hver_sgs v hv
          dsimp only [verCnt1]
          rw [Function.update_of_ne huv, (hother_v_list v hv huv).1, hvs_other v huv]
          refine ⟨hc, fun id hid => ?_⟩
          rw [hsg_other id (fun heq => hnot_other_v v hv huv (by rw [← heq]; exact hid))]
          exact hm id hid,
      hcur_cnt := by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcur_ch]
        dsimp only [verCnt1]; rw [Function.update_of_ne (ne_of_gt hv_lt)]; exact h.hcur_cnt,
      hcur_full := fun id hid => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1,
          hsg_other id (fun heq => hnot_cf (by rw [← heq]; exact hid))]
        exact h.hcur_full id hid,
      hlatest := fun lid hls' => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hls'
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hsg_other lid (hnot_lat lid hls')]
        exact h.hlatest lid hls',
      hextra := fun did hxo => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hsg_other did (hex_ne_sg did hxo)]
        exact h.hextra did hxo,
      hwf := deleteFromSg_mk_hwf h hproj.2.2.2.1 hproj.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.1
        hproj.2.2.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.2.2.2.1
        hproj.2.2.2.2.2.2.2.2.2.2.2.1 (fun B' => by rw [hproj.1])
        (fun id1 e1' s1 bu1 hsg1 hv1 =>
          let ⟨ha, hb, id0, e0, s0, hsg0, hv0, _, hev0, hp0⟩ :=
            hmap_bwd id1 e1' s1 bu1 hsg1 hv1
          ⟨ha, hb, id0, e0, s0, hsg0, hv0, hev0, hp0⟩) }
  obtain ⟨hlw_Bw, hlw_other, hlu_other, hlu_live, hlu_dead⟩ :=
    deleteFromSg_mk_lookup_facts h hinv' hsg hval hproj.2.2.1 hproj.2.2.2.2.2.2.2.2.2.2.1
      hproj.2.2.2.2.2.2.2.2.2.2.2.1 hmap_fwd
      (fun id1 e1' s1 bu1 hsg1 hv1 => (hmap_bwd id1 e1' s1 bu1 hsg1 hv1).2.2)
  have hbv01_c : activeBv01Count st' = activeBv01Count st := by
    simp only [activeBv01Count_eq]
    rw [hproj.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1]
  have hbv10_c : activeBv10Count st' = activeBv10Count st := by
    simp only [activeBv10Count_eq]
    rw [hproj.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1]
  have hfree_c : dynFreeBlocks st' = dynFreeBlocks st := by
    simp only [dynFreeBlocks_eq]; rw [hproj.2.2.1, hproj.2.2.2.1, hbv01_c]
  have htot : sgTotalChains st' + 1 = sgTotalChains st := by
    simp only [sgTotalChains_eq]; rw [hcur_ch]; omega
  exact
    { hinv := hinv', hfull := hproj.2.1, hN := hproj.2.2.1, ht := hproj.2.2.2.1,
      hinit := hproj.2.2.2.2.1, huc := hproj.2.2.2.2.2.1, hbb := hproj.2.2.2.2.2.2.1,
      hbe := hproj.2.2.2.2.2.2.2.1, hbv01 := hproj.2.2.2.2.2.2.2.2.1,
      hbv10 := hproj.2.2.2.2.2.2.2.2.2.1, hvd := hproj.2.2.2.2.2.2.2.2.2.2.1,
      hvc := hproj.2.2.2.2.2.2.2.2.2.2.2.1,
      hptr := fun B' => by rw [hproj.1], hch := fun _ _ _ _ _ => by rw [hproj.1],
      hmem_diff := fun a ha => absurd (by rw [hproj.1]) ha,
      hlw_Bw := hlw_Bw, hlw_other := hlw_other, hlu_other := hlu_other,
      hlu_Bu_live := hlu_live, hlu_Bu_dead := hlu_dead,
      htot := htot, hmiss := by simp [hv_lt, hmiss], hgold := hgold,
      hod_le := hod_pair.1, hod_dec := fun _ h1 h2 => hod_pair.2 h1 h2,
      hcur_branch := fun hce => absurd hce hcur,
      hold_branch := fun _ =>
        ⟨hold_ch, hcur_ch, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsg_other, hvs_other,
          by by_cases hsz1 : e.idx.size = 1
             · have hz : e1.idx.size = 0 := by omega
               simp [hsz1, hsg_self, hvs_self, hz]
             · have hnz : e1.idx.size ≠ 0 := by omega
               simp [hsz1, hsg_self, hvs_self, hnz, e1]⟩,
      hbv01_cnt := hbv01_c, hbv10_cnt := hbv10_c, hfree := hfree_c,
      hpot := by
        have hp := deleteFromSg_pot_le (k := 1) htot hbv10_c hmiss
          hproj.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hproj.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        simpa [hcur] using hp }

/-! ## Section 2: Unified `deleteFromSg_spec` and Read Preservation -/

/-- Complete specification of `deleteFromSg st sgId s` across all four branches (`latestSg`,
`curFull` promote, `curFull` borrow from `latestSg`, and old version `verSgs v`). -/
theorem deleteFromSg_spec {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (hmem_act : sgId ∈ allActiveSgIds st) (hsg : st.sgMap sgId = some e)
    (hval : e.idx.vals s = some B_u) :
    DeleteFromSgPost w maxBu extra extraVer st sgId e s B_u (deleteFromSg st sgId s) := by
  by_cases hlat : st.latestSg = some sgId
  · exact deleteFromSg_branch_latest h hmem_act hsg hval hlat
  · by_cases hcur : e.ver = st.vCur
    · exact deleteFromSg_branch_curFull h hmem_act hsg hval hlat hcur
    · exact deleteFromSg_branch_old h hmem_act hsg hval hlat hcur

/-- Deleting `(sgId, s)` from `st` preserves `(dynBlockRead st i).1` at every address `i` outside
block `e.partner s` (and outside `B_u` if the deleted chain was live). -/
theorem deleteFromSg_read_eq {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st st' : DynBlockState w} {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (h : SgStoreInv w st maxBu extra extraVer)
    (hbv10_lt : ∀ Bu, st.threshold ≤ Bu → Bu < st.bvEnd →
      st.bv10.testBit (Bu - st.bvBase) = true → st.mem (dynBlockLayout.ptrAddr Bu) < st.threshold)
    (hd : DeleteFromSgPost w maxBu extra extraVer st sgId e s B_u st')
    {i : ℕ} (hneW : i / dynBlockLayout.b ≠ e.partner s)
    (hneU : isChainLive st e.ver B_u = false ∨ i / dynBlockLayout.b ≠ B_u) :
    (dynBlockRead st' i).1 = (dynBlockRead st i).1 := by
  have his10_eq : ∀ B', isBv10Written st' B' = isBv10Written st B' := fun B' => by
    simp only [isBv10Written_eq]
    rw [decide_eq_decide, hd.ht, hd.hbb, hd.hbe, hd.hbv10, hd.hptr, hd.hptr]
  have hfull' : st'.fullInit = false := hd.hfull.trans h.hfull
  by_cases hBt : i / dynBlockLayout.b < st.threshold
  · have hBt' : i / dynBlockLayout.b < st'.threshold := by rw [hd.ht]; exact hBt
    cases h10 : isBv10Written st (i / dynBlockLayout.b) with
    | true =>
      rw [chainRead_lt_bv10 st' hfull' hBt' ((his10_eq _).trans h10),
        chainRead_lt_bv10 st h.hfull hBt h10, hd.hinit]
    | false =>
      have h10' : isBv10Written st' (i / dynBlockLayout.b) = false := (his10_eq _).trans h10
      cases hlw : lookupSgWritten st (i / dynBlockLayout.b) with
      | some val =>
        rcases val with ⟨id1, s1, e1, bu1⟩
        obtain ⟨id2, s2, e2, hlw', _⟩ := (hd.hlw_other _ hneW).2 id1 s1 e1 bu1 hlw
        rw [chainRead_lt_sg st' hfull' hBt' h10' hlw',
          chainRead_lt_sg st h.hfull hBt h10 hlw, hd.hinit]
      | none =>
        have hlw' : lookupSgWritten st' (i / dynBlockLayout.b) = none := by
          cases hm : lookupSgWritten st' (i / dynBlockLayout.b) with
          | none => rfl
          | some _ =>
            have := ((hd.hlw_other _ hneW).1.mp (by simp [hm]))
            rw [hlw] at this; simp at this
        rw [chainRead_lt_plain st' hfull' hBt' h10' hlw',
          chainRead_lt_plain st h.hfull hBt h10 hlw]
        by_contra hne_m
        obtain ⟨lBw, _, _, hsome, _, hdiv⟩ := hd.hmem_diff i hne_m
        rw [← hdiv, hlw] at hsome; simp at hsome
  · have hge : st.threshold ≤ i / dynBlockLayout.b := by omega
    have hge' : st'.threshold ≤ i / dynBlockLayout.b := by rw [hd.ht]; exact hge
    by_cases h01 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
        st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true
    · have h01' : st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
          st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = true := by
        rw [hd.hbb, hd.hbe, hd.hbv01]; exact h01
      rw [chainRead_ge_bv01 st' hfull' hge' h01'.1 h01'.2.1 h01'.2.2,
        chainRead_ge_bv01 st h.hfull hge h01.1 h01.2.1 h01.2.2]
      by_contra hne_m
      obtain ⟨lBw, hlBw_lt, _, _, _, hdiv⟩ := hd.hmem_diff i hne_m
      omega
    · have h01' : ¬(st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
          st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = true) := by
        rw [hd.hbb, hd.hbe, hd.hbv01]; exact h01
      by_cases h10 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
          st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true
      · have h10' : st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
            st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) = true := by
          rw [hd.hbb, hd.hbe, hd.hbv10]; exact h10
        have h01f : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = false := by
          cases hb : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) with
          | false => rfl
          | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
        have h01f' : st'.bv01.testBit (i / dynBlockLayout.b - st'.bvBase) = false := by
          rw [hd.hbb, hd.hbv01]; exact h01f
        rw [chainRead_ge_bv10 st' hfull' hge' h10'.1 h10'.2.1 h01f' h10'.2.2,
          chainRead_ge_bv10 st h.hfull hge h10.1 h10.2.1 h01f h10.2.2, hd.hptr]
        have hlt_w := hbv10_lt _ hge h10.2.1 h10.2.2
        exact hd.hch _ (i / dynBlockLayout.b) (i % dynBlockLayout.b) (by omega)
          (Nat.mod_lt i (by decide))
      · have h10' : ¬(st'.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st'.bvEnd ∧
            st'.bv10.testBit (i / dynBlockLayout.b - st'.bvBase) = true) := by
          rw [hd.hbb, hd.hbe, hd.hbv10]; exact h10
        have hlu_pair :
            (∀ id1 s1 e1 bw1, lookupSgUnwritten st (i / dynBlockLayout.b) =
                some (id1, s1, e1, bw1) →
              ∃ id2 s2 e2, lookupSgUnwritten st' (i / dynBlockLayout.b) =
                some (id2, s2, e2, bw1) ∧ e2.ver = e1.ver) ∧
            (lookupSgUnwritten st (i / dynBlockLayout.b) = none →
              lookupSgUnwritten st' (i / dynBlockLayout.b) = none) := by
          by_cases hBu_eq : i / dynBlockLayout.b = B_u
          · rw [hBu_eq]
            exact hd.hlu_Bu_dead (hneU.resolve_right (by simp [hBu_eq]))
          · exact hd.hlu_other _ hBu_eq
        cases hlu : lookupSgUnwritten st (i / dynBlockLayout.b) with
        | none =>
          rw [chainRead_ge_00 st' hfull' hge' h01' h10' (hlu_pair.2 hlu),
            chainRead_ge_00 st h.hfull hge h01 h10 hlu, hd.hinit]
        | some val =>
          rcases val with ⟨id1, s1, e1, bw1⟩
          obtain ⟨id2, s2, e2, hlu', _⟩ := hlu_pair.1 id1 s1 e1 bw1 hlu
          have hbw1_lt : bw1 < st.threshold := by
            obtain ⟨_, hsg1, hv1, hp1, _⟩ :=
              (sgStore_lookupSgUnwritten_some_iff h _ id1 s1 e1 bw1).mp hlu
            rw [← hp1]; exact (h.hwf id1 e1 s1 _ hsg1 hv1).1
          rw [chainRead_ge_sg st' hfull' hge' h01' h10' hlu',
            chainRead_ge_sg st h.hfull hge h01 h10 hlu]
          exact hd.hch bw1 (i / dynBlockLayout.b) (i % dynBlockLayout.b) (by omega)
            (Nat.mod_lt i (by decide))

end Papers.arxiv_1803_09675
