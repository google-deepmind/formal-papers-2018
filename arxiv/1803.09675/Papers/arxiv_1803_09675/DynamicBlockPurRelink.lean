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

public import Papers.arxiv_1803_09675.DynamicBlockPurBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# In-Place Subgroup Relinking During Purification (`DynamicBlockPurRelink`)

This module proves the two `O(1)` in-place subgroup relinking specifications used inside
`purifySgList`:

## Main results

* `purifyRelinkKeep_spec`: relinking a surviving subgroup of size `≥ w / 2` from version `v` to
  `v'` preserves `SgStoreInv`, `PurMemRel`, `PurLiveWf`, `purPotNoGold`, and `oldSubgroups`, while
  dropping `effGoldNum` by `(v - v') * e.idx.size`.
* `purifyRelinkDst_spec`: promoting the first surviving subgroup of size `< w / 2` (`dstOpt = none`)
  into the floating buffer `dstOpt = some sgId` preserves `SgStoreInv`, `PurMemRel`, and
  `PurLiveWf`, drops `purPotNoGold` by `1` (paying the subgroup visit cost), drops `effGoldNum` by
  `(v - v') * e.idx.size`, and drops `oldSubgroups` by `1`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-- Specification of relinking a surviving `≥ w / 2` subgroup from version `v` to `v'` in
`purifySgList` (`0` moves). -/
theorem purifyRelinkKeep_spec {w maxBu v v' : ℕ} {dstOpt : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu dstOpt v')
    (hv_lt : v < st.vCur) (hv'_le : v' ≤ v)
    {sgId : ℕ} {e : SubgroupEntry w}
    (hmem_v : sgId ∈ st.verSgs v) (hsg : st.sgMap sgId = some e)
    (hlive_all : ∀ (s : Fin w) B_u, e.idx.vals s = some B_u → isChainLive st v B_u = true) :
    let e' : SubgroupEntry w := { e with ver := v' }
    let stR : DynBlockState w :=
      if v = v' then
        { st with sgMap := Function.update st.sgMap sgId (some e') }
      else
        { st with
            sgMap := Function.update st.sgMap sgId (some e'),
            verSgs := Function.update
              (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
              v' (sgId :: st.verSgs v'),
            verChainCnt := Function.update
              (Function.update st.verChainCnt v (st.verChainCnt v - e.idx.size))
              v' (st.verChainCnt v' + e.idx.size) }
    SgStoreInv w stR maxBu dstOpt v' ∧
    PurMemRel st stR ∧
    stR.mem = st.mem ∧ stR.fullInit = st.fullInit ∧ stR.numBlocks = st.numBlocks ∧
    stR.threshold = st.threshold ∧ stR.initVal = st.initVal ∧ stR.useChain = st.useChain ∧
    stR.bvBase = st.bvBase ∧ stR.bvEnd = st.bvEnd ∧ stR.bv01 = st.bv01 ∧ stR.bv10 = st.bv10 ∧
    stR.verDict = st.verDict ∧ stR.vCur = st.vCur ∧ stR.curFull = st.curFull ∧
    stR.latestSg = st.latestSg ∧
    (∀ u, u ≠ v → u ≠ v' → stR.verSgs u = st.verSgs u) ∧
    (v ≠ v' → stR.verSgs v = listEraseOne sgId (st.verSgs v) ∧
      stR.verSgs v' = sgId :: st.verSgs v') ∧
    (v = v' → stR.verSgs v' = st.verSgs v') ∧
    (∀ id, id ≠ sgId → stR.sgMap id = st.sgMap id) ∧
    stR.sgMap sgId = some e' ∧
    (PurLiveWf w st maxBu v' → PurLiveWf w stR maxBu v') ∧
    (∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
      ∃ e1, stR.sgMap id0 = some e1 ∧ e1.idx.vals s0 = some bu0 ∧
        e1.partner s0 = e0.partner s0 ∧ e1.ver = if id0 = sgId then v' else e0.ver) ∧
    (∀ id1 e1 (s1 : Fin w) bu1, stR.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
      ∃ e0, st.sgMap id1 = some e0 ∧ e0.idx.vals s1 = some bu1 ∧
        e1.partner s1 = e0.partner s1 ∧ e1.ver = if id1 = sgId then v' else e0.ver) ∧
    purPotNoGold w stR dstOpt = purPotNoGold w st dstOpt ∧
    effGoldNum stR v' dstOpt + (v - v') * e.idx.size = effGoldNum st v' dstOpt ∧
    oldSubgroups stR = oldSubgroups st ∧
    activeBv01Count stR = activeBv01Count st ∧
    activeBv10Count stR = activeBv10Count st ∧
    dynFreeBlocks stR = dynFreeBlocks st := by
  obtain ⟨e0, he0, he_inv, he_ver, he_pos⟩ := (h.hver_sgs v hv_lt).2 sgId hmem_v
  rw [hsg] at he0; cases he0
  have hv'_lt : v' < st.vCur := by omega
  set e' : SubgroupEntry w := { e with ver := v' }
  have he'_inv : e'.Inv := he_inv
  have hact_sg : sgId ∈ allActiveSgIds st :=
    (mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, hv_lt, hmem_v⟩)
  have hdst_ne_sg : dstOpt ≠ some sgId := fun hd =>
    (List.nodup_append.mp h.hnd_all).2.2 sgId hact_sg sgId (by simp [hd]) rfl
  by_cases hvv : v = v'
  · subst hvv
    have he'_eq : e' = e := by cases e; simp only [e', ← he_ver]
    have hupd_eq : Function.update st.sgMap sgId (some e') = st.sgMap := by
      funext id; by_cases hid : id = sgId
      · subst id; simp [he'_eq, hsg]
      · exact Function.update_of_ne hid _ _
    have hstR_eq : ({ st with sgMap := Function.update st.sgMap sgId (some e') } :
        DynBlockState w) = st := by rw [hupd_eq]
    dsimp only; rw [ite_eq_left rfl, hstR_eq]
    refine ⟨h, PurMemRel.refl st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ => rfl, fun hne => absurd rfl hne, fun _ => rfl, fun _ _ => rfl,
      by rw [he'_eq, hsg], id,
      fun id0 e0 s0 bu0 hsg0 hv0 => ⟨e0, hsg0, hv0, rfl, by
        by_cases hid : id0 = sgId
        · subst id0; rw [hsg] at hsg0; cases hsg0; simp [he_ver]
        · simp [hid]⟩,
      fun id1 e1 s1 bu1 hsg1 hv1 => ⟨e1, hsg1, hv1, rfl, by
        by_cases hid : id1 = sgId
        · subst id1; rw [hsg] at hsg1; cases hsg1; simp [he_ver]
        · simp [hid]⟩,
      rfl, by simp, rfl, rfl, rfl, rfl⟩
  · dsimp only; rw [ite_eq_right hvv]
    set stR : DynBlockState w :=
      { st with
          sgMap := Function.update st.sgMap sgId (some e'),
          verSgs := Function.update
            (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
            v' (sgId :: st.verSgs v'),
          verChainCnt := Function.update
            (Function.update st.verChainCnt v (st.verChainCnt v - e.idx.size))
            v' (st.verChainCnt v' + e.idx.size) }
    have hnd_v := verSgs_nodup h hv_lt
    have hsg_not_v' : sgId ∉ st.verSgs v' := verSgs_disj h hv'_lt hv_lt (Ne.symm hvv) hmem_v
    have hsg_not_u : ∀ u < st.vCur, u ≠ v → sgId ∉ st.verSgs u := fun u hu hne =>
      verSgs_disj h hu hv_lt hne hmem_v
    have hmem_allR : ∀ id, id ∈ allActiveSgIds stR ↔ id ∈ allActiveSgIds st := by
      intro id
      simp only [mem_allActiveSgIds_iff, stR]
      constructor
      · rintro (⟨u, hu, hmu⟩ | hcf | hlat)
        · by_cases huv' : u = v'
          · subst huv'; rw [Function.update_self, List.mem_cons] at hmu
            rcases hmu with rfl | hmu
            · exact Or.inl ⟨v, hv_lt, hmem_v⟩
            · exact Or.inl ⟨u, hu, hmu⟩
          · rw [Function.update_of_ne huv'] at hmu
            by_cases huv : u = v
            · subst huv; rw [Function.update_self] at hmu
              exact Or.inl ⟨u, hu, ((listEraseOne_mem_iff hnd_v).mp hmu).1⟩
            · rw [Function.update_of_ne huv] at hmu
              exact Or.inl ⟨u, hu, hmu⟩
        · exact Or.inr (Or.inl hcf)
        · exact Or.inr (Or.inr hlat)
      · rintro (⟨u, hu, hmu⟩ | hcf | hlat)
        · by_cases hid : id = sgId
          · subst hid; exact Or.inl ⟨v', hv'_lt, by rw [Function.update_self]; simp⟩
          · left; refine ⟨u, hu, ?_⟩
            by_cases huv' : u = v'
            · subst huv'; rw [Function.update_self]; exact List.mem_cons_of_mem _ hmu
            · rw [Function.update_of_ne huv']
              by_cases huv : u = v
              · subst huv; rw [Function.update_self]
                exact (listEraseOne_mem_iff hnd_v).mpr ⟨hmu, hid⟩
              · rw [Function.update_of_ne huv]; exact hmu
        · exact Or.inr (Or.inl hcf)
        · exact Or.inr (Or.inr hlat)
    have hndR : (allActiveSgIds stR ++ dstOpt.toList).Nodup := by
      have hnd0 := h.hnd_all
      simp only [allActiveSgIds_eq] at hnd0 ⊢
      have h0 := List.nodup_append.mp hnd0
      have h1 := List.nodup_append.mp h0.1
      have h2 := List.nodup_append.mp h1.1
      have hfm0 := List.nodup_flatMap.mp h2.1
      have hfmR : ((List.range st.vCur).flatMap stR.verSgs).Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun u hu => ?_, ?_⟩
        · dsimp only [stR]
          by_cases huv' : u = v'
          · subst huv'; rw [Function.update_self]
            exact List.nodup_cons.mpr ⟨hsg_not_v', hfm0.1 u hu⟩
          · rw [Function.update_of_ne huv']
            by_cases huv : u = v
            · subst huv; rw [Function.update_self]; exact listEraseOne_nodup hnd_v
            · rw [Function.update_of_ne huv]; exact hfm0.1 u hu
        · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
          have horig := List.pairwise_iff_getElem.mp hfm0.2 i j hi hj hij
          simp only [List.getElem_range] at horig ⊢
          have hilt : i < st.vCur := by simpa using hi
          have hjlt : j < st.vCur := by simpa using hj
          have hsub : ∀ u < st.vCur, ∀ x ∈ stR.verSgs u,
              (x = sgId ∧ u = v') ∨ (x ≠ sgId ∧ x ∈ st.verSgs u) := by
            intro u hu x hx
            dsimp only [stR] at hx
            by_cases huv' : u = v'
            · subst huv'; rw [Function.update_self, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨fun h => hsg_not_v' (h ▸ hx), hx⟩
            · rw [Function.update_of_ne huv'] at hx
              by_cases huv : u = v
              · subst huv; rw [Function.update_self] at hx
                have hp := (listEraseOne_mem_iff hnd_v).mp hx
                exact Or.inr ⟨hp.2, hp.1⟩
              · rw [Function.update_of_ne huv] at hx
                exact Or.inr ⟨fun h => hsg_not_u u hu huv (h ▸ hx), hx⟩
          intro x hxi hxj
          rcases hsub i hilt x hxi with ⟨rfl, rfl⟩ | ⟨hne, hxi0⟩
          · rcases hsub j hjlt x hxj with ⟨_, heq⟩ | ⟨hne, _⟩
            · omega
            · exact hne rfl
          · rcases hsub j hjlt x hxj with ⟨rfl, _⟩ | ⟨_, hxj0⟩
            · exact hne rfl
            · exact horig hxi0 hxj0
      have hfm_sub : ∀ x, x ∈ (List.range st.vCur).flatMap stR.verSgs →
          x ∈ (List.range st.vCur).flatMap st.verSgs := fun x hx => by
        obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hx
        dsimp only [stR] at hmu
        by_cases huv' : u = v'
        · subst huv'; rw [Function.update_self, List.mem_cons] at hmu
          rcases hmu with rfl | hmu
          · exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv_lt, hmem_v⟩
          · exact List.mem_flatMap.mpr ⟨u, hu, hmu⟩
        · rw [Function.update_of_ne huv'] at hmu
          by_cases huv : u = v
          · subst huv; rw [Function.update_self] at hmu
            exact List.mem_flatMap.mpr ⟨u, hu, ((listEraseOne_mem_iff hnd_v).mp hmu).1⟩
          · rw [Function.update_of_ne huv] at hmu
            exact List.mem_flatMap.mpr ⟨u, hu, hmu⟩
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr
        ⟨List.nodup_append.mpr ⟨hfmR, h2.2.1, fun a ha b hb heq =>
          h2.2.2 a (hfm_sub a ha) b hb heq⟩,
        h1.2.1, fun a ha b hb heq => by
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact h1.2.2 a (List.mem_append.mpr (Or.inl (hfm_sub a ha1))) b hb heq
          · exact h1.2.2 a (List.mem_append.mpr (Or.inr ha2)) b hb heq⟩,
        h0.2.1, fun a ha b hb heq => by
          have ha0 : a ∈ allActiveSgIds st := (hmem_allR a).mp ha
          exact h0.2.2 a ha0 b hb heq⟩
    have hold_sg_eq : oldSubgroups stR = oldSubgroups st := by
      simp only [oldSubgroups_eq]; dsimp only [stR]
      have hv_mem : v ∈ Finset.range st.vCur := Finset.mem_range.mpr hv_lt
      have hv'_mem : v' ∈ (Finset.range st.vCur).erase v :=
        Finset.mem_erase.mpr ⟨Ne.symm hvv, Finset.mem_range.mpr hv'_lt⟩
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem,
        ← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem]
      rw [Function.update_of_ne hvv, Function.update_self, Function.update_self, List.length_cons]
      have hrest : (((Finset.range st.vCur).erase v).erase v').sum (fun u =>
          (Function.update (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
            v' (sgId :: st.verSgs v') u).length) =
          (((Finset.range st.vCur).erase v).erase v').sum (fun u => (st.verSgs u).length) :=
        Finset.sum_congr rfl fun u hu => by
          have h1 := Finset.mem_erase.mp hu
          have h2 := Finset.mem_erase.mp h1.2
          rw [Function.update_of_ne h1.1, Function.update_of_ne h2.1]
      rw [hrest]
      have hlen := listEraseOne_length_mem hmem_v
      omega
    have hsg_list_v : sgListChains stR.sgMap (stR.verSgs v) + e.idx.size =
        sgListChains st.sgMap (st.verSgs v) := by
      dsimp only [stR]
      rw [Function.update_of_ne hvv, Function.update_self,
        sgListChains_update_not_mem (fun hm => ((listEraseOne_mem_iff hnd_v).mp hm).2 rfl)]
      exact sgListChains_listEraseOne hnd_v hmem_v hsg
    have hsg_list_v' : sgListChains stR.sgMap (stR.verSgs v') =
        sgListChains st.sgMap (st.verSgs v') + e.idx.size := by
      dsimp only [stR]
      rw [Function.update_self, sgListChains_cons, Function.update_self,
        sgListChains_update_not_mem hsg_not_v']; dsimp only [e']; omega
    have hsg_list_o : ∀ u < st.vCur, u ≠ v → u ≠ v' →
        sgListChains stR.sgMap (stR.verSgs u) = sgListChains st.sgMap (st.verSgs u) := by
      intro u hu huv huv'
      dsimp only [stR]
      rw [Function.update_of_ne huv', Function.update_of_ne huv]
      exact sgListChains_update_not_mem (hsg_not_u u hu huv) _
    have hmiss_v : sgListMissing stR.sgMap (stR.verSgs v) + (w - e.idx.size) =
        sgListMissing st.sgMap (st.verSgs v) := by
      dsimp only [stR]
      rw [Function.update_of_ne hvv, Function.update_self,
        sgListMissing_update_not_mem (fun hm => ((listEraseOne_mem_iff hnd_v).mp hm).2 rfl)]
      exact sgListMissing_listEraseOne hnd_v hmem_v hsg
    have hmiss_v' : sgListMissing stR.sgMap (stR.verSgs v') =
        sgListMissing st.sgMap (st.verSgs v') + (w - e.idx.size) := by
      dsimp only [stR]
      rw [Function.update_self, sgListMissing_cons, Function.update_self,
        sgListMissing_update_not_mem hsg_not_v']; dsimp only [e']; omega
    have hmiss_o : ∀ u < st.vCur, u ≠ v → u ≠ v' →
        sgListMissing stR.sgMap (stR.verSgs u) = sgListMissing st.sgMap (st.verSgs u) := by
      intro u hu huv huv'
      dsimp only [stR]
      rw [Function.update_of_ne huv', Function.update_of_ne huv]
      exact sgListMissing_update_not_mem (hsg_not_u u hu huv) _
    have hcur_eq : curChains stR = curChains st := by
      simp only [curChains_eq]; dsimp only [stR]
      have hcf_nm : sgId ∉ st.curFull := fun hm => by
        obtain ⟨e2, he2, _, hv2, _⟩ := h.hcur_full sgId hm
        rw [hsg] at he2; cases he2; omega
      rw [sgListChains_update_not_mem hcf_nm]
      cases hl : st.latestSg with
      | none => rfl
      | some lid =>
        have hne_l : lid ≠ sgId := fun heq => by
          subst lid
          obtain ⟨e2, he2, _, hv2, _, _⟩ := h.hlatest sgId hl
          rw [hsg] at he2; cases he2; omega
        dsimp only; rw [Function.update_of_ne hne_l]
    have hinvR : SgStoreInv w stR maxBu dstOpt v' :=
      { huc := h.huc, hfull := h.hfull, ht_le := h.ht_le, hw13 := h.hw13, hmax_bd := h.hmax_bd,
        hmem_bd := h.hmem_bd, hbv_base := h.hbv_base, hbv_end := h.hbv_end, hvd := h.hvd,
        hnd_all := hndR,
        hdom := fun id => by
          rw [List.mem_append, hmem_allR id, ← List.mem_append, h.hdom id]
          dsimp only [stR]
          by_cases hid : id = sgId
          · subst id; simp [hsg]
          · rw [Function.update_of_ne hid],
        hfree_nd := h.hfree_nd,
        hfree_disj := fun id hid => by
          rw [List.mem_append, hmem_allR id, ← List.mem_append]; exact h.hfree_disj id hid,
        hact_lt := fun id hid => by
          rw [List.mem_append, hmem_allR id, ← List.mem_append] at hid; exact h.hact_lt id hid,
        hnext_eq := by
          have h1 : sgTotalCount stR = sgTotalCount st := by
            simp only [sgTotalCount_eq]
            change oldSubgroups stR + st.curFull.length + (if st.latestSg.isSome then 1 else 0) =
              oldSubgroups st + st.curFull.length + (if st.latestSg.isSome then 1 else 0)
            rw [hold_sg_eq]
          rw [h1]; exact h.hnext_eq,
        hnext_bd := h.hnext_bd,
        hver_hi := fun u hu => by
          dsimp only [stR] at hu ⊢
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h.hver_hi u hu,
        hcnt_hi := fun u hu => by
          dsimp only [stR] at hu ⊢
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h.hcnt_hi u hu,
        hver_sgs := fun u hu => by
          have hex_eq : extraSgChains stR.sgMap dstOpt = extraSgChains st.sgMap dstOpt := by
            simp only [extraSgChains_eq]
            cases hdo : dstOpt with
            | none => rfl
            | some did =>
              have hne : did ≠ sgId := fun heq => hdst_ne_sg (heq ▸ hdo)
              dsimp only [stR]; rw [Function.update_of_ne hne]
          constructor
          · rw [hex_eq]
            by_cases huv' : u = v'
            · subst u
              rw [hsg_list_v']
              dsimp only [stR]; rw [Function.update_self]
              have h0 := (h.hver_sgs v' hv'_lt).1
              omega
            · by_cases huv : u = v
              · subst u
                have h0 := (h.hver_sgs v hv_lt).1
                have h1 := hsg_list_v
                simp only [huv', and_false, ↓reduceIte, Nat.add_zero] at h0 ⊢
                change (Function.update
                  (Function.update st.verChainCnt v (st.verChainCnt v - e.idx.size))
                  v' (st.verChainCnt v' + e.idx.size)) v = sgListChains stR.sgMap (stR.verSgs v)
                rw [Function.update_of_ne huv', Function.update_self]
                omega
              · rw [hsg_list_o u hu huv huv']
                dsimp only [stR]
                rw [Function.update_of_ne huv', Function.update_of_ne huv]
                exact (h.hver_sgs u hu).1
          · intro id hid
            dsimp only [stR] at hid ⊢
            by_cases huv' : u = v'
            · subst u; rw [Function.update_self, List.mem_cons] at hid
              rcases hid with rfl | hid
              · exact ⟨e', by simp, he'_inv, rfl, he_pos⟩
              · have hne : id ≠ sgId := fun heq => hsg_not_v' (heq ▸ hid)
                rw [Function.update_of_ne hne]; exact (h.hver_sgs v' hv'_lt).2 id hid
            · rw [Function.update_of_ne huv'] at hid
              by_cases huv : u = v
              · subst u; rw [Function.update_self] at hid
                obtain ⟨hm0, hne⟩ := (listEraseOne_mem_iff hnd_v).mp hid
                rw [Function.update_of_ne hne]; exact (h.hver_sgs v hv_lt).2 id hm0
              · rw [Function.update_of_ne huv] at hid
                have hne : id ≠ sgId := fun heq => hsg_not_u u hu huv (heq ▸ hid)
                rw [Function.update_of_ne hne]; exact (h.hver_sgs u hu).2 id hid,
        hcur_cnt := by
          dsimp only [stR]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hcur_eq]
          exact h.hcur_cnt,
        hcur_full := fun id hid => by
          have hne : id ≠ sgId := fun heq => by
            subst id
            obtain ⟨e2, he2, _, hv2, _⟩ := h.hcur_full sgId hid
            rw [hsg] at he2; cases he2; omega
          dsimp only [stR]; rw [Function.update_of_ne hne]; exact h.hcur_full id hid,
        hlatest := fun lid hl => by
          have hne : lid ≠ sgId := fun heq => by
            subst lid
            obtain ⟨e2, he2, _, hv2, _, _⟩ := h.hlatest sgId hl
            rw [hsg] at he2; cases he2; omega
          dsimp only [stR]; rw [Function.update_of_ne hne]; exact h.hlatest lid hl,
        hextra := fun did hd => by
          have hne : did ≠ sgId := fun heq => hdst_ne_sg (heq ▸ hd)
          dsimp only [stR]; rw [Function.update_of_ne hne]; exact h.hextra did hd,
        hwf := fun id1 e1 s1 bu1 hsg1 hv1 => by
          have hpair : ∃ e0, st.sgMap id1 = some e0 ∧ e0.idx.vals s1 = some bu1 ∧
              e1.partner s1 = e0.partner s1 ∧ e1.ver = if id1 = sgId then v' else e0.ver := by
            dsimp only [stR] at hsg1
            by_cases hid : id1 = sgId
            · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1
              subst hsg1; exact ⟨e, hsg, hv1, rfl, by simp [e']⟩
            · rw [Function.update_of_ne hid] at hsg1
              exact ⟨e1, hsg1, hv1, rfl, by simp [hid]⟩
          obtain ⟨e0, hsg0, hv0, hp_eq, hver_eq⟩ := hpair
          have hw0 := h.hwf id1 e0 s1 bu1 hsg0 hv0
          refine ⟨by rw [hp_eq]; exact hw0.1, by rw [hp_eq]; exact hw0.2.1,
            by rw [hp_eq]; exact hw0.2.2.1,
            fun Bu' h1 h2 h3 => by rw [hp_eq]; exact hw0.2.2.2.1 Bu' h1 h2 h3,
            fun id2 e2 s2 bu2 hsg2 hv2 hp2 => ?_, fun hlive1 => ?_⟩
          · dsimp only [stR] at hsg2
            by_cases hid2 : id2 = sgId
            · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
              exact hw0.2.2.2.2.1 sgId e s2 bu2 hsg hv2 (hp2.trans hp_eq)
            · rw [Function.update_of_ne hid2] at hsg2
              exact hw0.2.2.2.2.1 id2 e2 s2 bu2 hsg2 hv2 (hp2.trans hp_eq)
          · have hlive0 : isChainLive st e0.ver bu1 = true := by
              by_cases hid : id1 = sgId
              · subst id1; rw [hsg] at hsg0; cases hsg0; rw [he_ver]; exact hlive_all s1 bu1 hv0
              · simp only [hid, ↓reduceIte] at hver_eq
                simp only [isChainLive_eq] at hlive1 ⊢; rw [hver_eq] at hlive1; exact hlive1
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hlive0
            refine ⟨h1, h2, by rw [hp_eq]; exact h3, by rw [hp_eq]; exact h4, h5,
              fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
            dsimp only [stR] at hsg2
            by_cases hid2 : id2 = sgId
            · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
              exact h6 sgId e s2 hsg hv2 (by rw [he_ver]; exact hlive_all s2 bu1 hv2)
            · rw [Function.update_of_ne hid2] at hsg2
              exact h6 id2 e2 s2 hsg2 hv2 hlive2 }
    have hlw_iff : ∀ B', (lookupSgWritten stR B').isSome ↔ (lookupSgWritten st B').isSome := by
      intro B'; constructor <;> intro hs
      · cases hm : lookupSgWritten stR B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id1, s1, e1, bu1⟩
          obtain ⟨hsg1, hv1, hp1⟩ :=
            (sgStore_lookupSgWritten_some_iff hinvR B' id1 s1 e1 bu1).mp hm
          dsimp only [stR] at hsg1
          by_cases hid : id1 = sgId
          · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
            rw [(sgStore_lookupSgWritten_some_iff h B' sgId s1 e bu1).mpr ⟨hsg, hv1, hp1⟩]; simp
          · rw [Function.update_of_ne hid] at hsg1
            rw [(sgStore_lookupSgWritten_some_iff h B' id1 s1 e1 bu1).mpr ⟨hsg1, hv1, hp1⟩]; simp
      · cases hm : lookupSgWritten st B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id0, s0, e0, bu0⟩
          obtain ⟨hsg0, hv0, hp0⟩ :=
            (sgStore_lookupSgWritten_some_iff h B' id0 s0 e0 bu0).mp hm
          by_cases hid : id0 = sgId
          · subst id0; rw [hsg] at hsg0; cases hsg0
            rw [(sgStore_lookupSgWritten_some_iff hinvR B' sgId s0 e' bu0).mpr
              ⟨by simp [stR], hv0, hp0⟩]; simp
          · rw [(sgStore_lookupSgWritten_some_iff hinvR B' id0 s0 e0 bu0).mpr
              ⟨by dsimp only [stR]; rw [Function.update_of_ne hid]; exact hsg0, hv0, hp0⟩]; simp
    have hpurR : PurMemRel st stR :=
      { ht := rfl, hinit := rfl, hmem_ge := fun _ _ => rfl,
        hmem_none := fun a _ hn2 =>
          ⟨fun _ => rfl, fun hs0 => by
            have hs2 := (hlw_iff _).mpr hs0; rw [hn2] at hs2; simp at hs2⟩,
        hmem_some := fun B' hs2 => ⟨(hlw_iff B').mp hs2, rfl, fun _ _ _ _ _ => rfl⟩ }
    have hv_mem : v ∈ Finset.range st.vCur := Finset.mem_range.mpr hv_lt
    have hv'_mem : v' ∈ (Finset.range st.vCur).erase v :=
      Finset.mem_erase.mpr ⟨Ne.symm hvv, Finset.mem_range.mpr hv'_lt⟩
    have hold_ch_eq : oldChains stR = oldChains st := by
      simp only [oldChains_eq]
      change (Finset.range st.vCur).sum (fun u => sgListChains stR.sgMap (stR.verSgs u)) =
        (Finset.range st.vCur).sum (fun u => sgListChains st.sgMap (st.verSgs u))
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem,
        ← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem]
      have hrest : (((Finset.range st.vCur).erase v).erase v').sum
          (fun u => sgListChains stR.sgMap (stR.verSgs u)) =
          (((Finset.range st.vCur).erase v).erase v').sum
            (fun u => sgListChains st.sgMap (st.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          have h1 := Finset.mem_erase.mp hu; have h2 := Finset.mem_erase.mp h1.2
          exact hsg_list_o u (Finset.mem_range.mp h2.2) h2.1 h1.1
      rw [hrest, hsg_list_v']; omega
    have hmiss_eq : sgMissingSlots stR = sgMissingSlots st := by
      simp only [sgMissingSlots_eq]
      have hcf_m : sgListMissing stR.sgMap stR.curFull = sgListMissing st.sgMap st.curFull := by
        have hcf_nm : sgId ∉ st.curFull := fun hm => by
          obtain ⟨e2, he2, _, hv2, _⟩ := h.hcur_full sgId hm
          rw [hsg] at he2; cases he2; omega
        exact sgListMissing_update_not_mem hcf_nm _
      rw [hcf_m]
      congr 1
      change (Finset.range st.vCur).sum (fun u => sgListMissing stR.sgMap (stR.verSgs u)) =
        (Finset.range st.vCur).sum (fun u => sgListMissing st.sgMap (st.verSgs u))
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem,
        ← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem]
      have hrest : (((Finset.range st.vCur).erase v).erase v').sum
          (fun u => sgListMissing stR.sgMap (stR.verSgs u)) =
          (((Finset.range st.vCur).erase v).erase v').sum
            (fun u => sgListMissing st.sgMap (st.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          have h1 := Finset.mem_erase.mp hu; have h2 := Finset.mem_erase.mp h1.2
          exact hmiss_o u (Finset.mem_range.mp h2.2) h2.1 h1.1
      rw [hrest, hmiss_v']; omega
    have hgold_drop : sgGoldNum stR + (v - v') * e.idx.size = sgGoldNum st := by
      simp only [sgGoldNum_eq]; rw [hcur_eq]
      change ((Finset.range st.vCur).sum (fun u => u * sgListChains stR.sgMap (stR.verSgs u)) +
          st.vCur * curChains st) + (v - v') * e.idx.size =
        (Finset.range st.vCur).sum (fun u => u * sgListChains st.sgMap (st.verSgs u)) +
          st.vCur * curChains st
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem,
        ← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem]
      have hrest : (((Finset.range st.vCur).erase v).erase v').sum
          (fun u => u * sgListChains stR.sgMap (stR.verSgs u)) =
          (((Finset.range st.vCur).erase v).erase v').sum
            (fun u => u * sgListChains st.sgMap (st.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          have h1 := Finset.mem_erase.mp hu; have h2 := Finset.mem_erase.mp h1.2
          rw [hsg_list_o u (Finset.mem_range.mp h2.2) h2.1 h1.1]
      rw [hrest, hsg_list_v']
      have h1 : v * sgListChains st.sgMap (st.verSgs v) =
          v * sgListChains stR.sgMap (stR.verSgs v) + v * e.idx.size := by
        rw [← hsg_list_v]; ring
      have h2 : v' * (sgListChains st.sgMap (st.verSgs v') + e.idx.size) =
          v' * sgListChains st.sgMap (st.verSgs v') + v' * e.idx.size := by ring
      have h3 : v' * e.idx.size + (v - v') * e.idx.size = v * e.idx.size := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hv'_le]
      rw [h1, h2]; omega
    have hex_eqs : extraSgChains stR.sgMap dstOpt = extraSgChains st.sgMap dstOpt ∧
        extraSgMissing stR.sgMap dstOpt = extraSgMissing st.sgMap dstOpt ∧
        dstHalfFlag stR dstOpt = dstHalfFlag st dstOpt := by
      cases hdo : dstOpt with
      | none => simp [extraSgChains_eq, extraSgMissing_eq, dstHalfFlag_eq]
      | some did =>
        have hne : did ≠ sgId := fun heq => hdst_ne_sg (heq ▸ hdo)
        simp [extraSgChains_eq, extraSgMissing_eq, dstHalfFlag_eq, stR, Function.update_of_ne hne]
    refine ⟨hinvR, hpurR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun u huv huv' => by
        change Function.update (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
          v' (sgId :: st.verSgs v') u = st.verSgs u
        rw [Function.update_of_ne huv', Function.update_of_ne huv],
      fun _ => ⟨by
          change Function.update (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
            v' (sgId :: st.verSgs v') v = listEraseOne sgId (st.verSgs v)
          rw [Function.update_of_ne hvv, Function.update_self],
        by
          change Function.update (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
            v' (sgId :: st.verSgs v') v' = sgId :: st.verSgs v'
          rw [Function.update_self]⟩,
      fun heq => absurd heq hvv,
      fun id hid => Function.update_of_ne hid _ _,
      Function.update_self _ _ _,
      fun hpl id1 e1 s1 bu1 hsg1 hv1 hlive1 => ?_,
      fun id0 e0 s0 bu0 hsg0 hv0 => ?_,
      fun id1 e1 s1 bu1 hsg1 hv1 => ?_,
      by simp only [purPotNoGold_eq, effChains_eq, effMissing_eq, sgTotalChains_eq]
         rw [hold_ch_eq, hcur_eq, hmiss_eq, hex_eqs.1, hex_eqs.2.1, hex_eqs.2.2]; rfl,
      by simp only [effGoldNum_eq]; rw [hex_eqs.1]; omega,
      hold_sg_eq, rfl, rfl, rfl⟩
    · dsimp only [stR] at hsg1
      by_cases hid1 : id1 = sgId
      · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
        have hlive0 : purLive st v' e.ver bu1 = true := by
          rw [he_ver, purLive_of_ne st hvv]; exact hlive_all s1 bu1 hv1
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpl sgId e s1 bu1 hsg hv1 hlive0
        refine ⟨h1, h2, h3, h4, h5, fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
        dsimp only [stR] at hsg2
        by_cases hid2 : id2 = sgId
        · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
          have hl0 : purLive st v' e.ver bu1 = true := by
            rw [he_ver, purLive_of_ne st hvv]; exact hlive_all s2 bu1 hv2
          exact h6 sgId e s2 hsg hv2 hl0
        · rw [Function.update_of_ne hid2] at hsg2
          exact h6 id2 e2 s2 hsg2 hv2 hlive2
      · rw [Function.update_of_ne hid1] at hsg1
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpl id1 e1 s1 bu1 hsg1 hv1 hlive1
        refine ⟨h1, h2, h3, h4, h5, fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
        dsimp only [stR] at hsg2
        by_cases hid2 : id2 = sgId
        · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
          have hl0 : purLive st v' e.ver bu1 = true := by
            rw [he_ver, purLive_of_ne st hvv]; exact hlive_all s2 bu1 hv2
          exact h6 sgId e s2 hsg hv2 hl0
        · rw [Function.update_of_ne hid2] at hsg2
          exact h6 id2 e2 s2 hsg2 hv2 hlive2
    · by_cases hid : id0 = sgId
      · subst id0; rw [hsg] at hsg0; cases hsg0
        exact ⟨e', Function.update_self _ _ _, hv0, rfl, by simp [e']⟩
      · exact ⟨e0, by dsimp only [stR]; rw [Function.update_of_ne hid]; exact hsg0, hv0, rfl,
          by simp [hid]⟩
    · dsimp only [stR] at hsg1
      by_cases hid : id1 = sgId
      · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
        exact ⟨e, hsg, hv1, rfl, by simp [e']⟩
      · rw [Function.update_of_ne hid] at hsg1
        exact ⟨e1, hsg1, hv1, rfl, by simp [hid]⟩

/-- Specification of promoting the first `< w / 2` subgroup (`dstOpt = none`) into
`dstOpt = some sgId` in `purifySgList` (`0` moves, drops `purPotNoGold` by `1`). -/
theorem purifyRelinkDst_spec {w maxBu v v' : ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu none v')
    (hv_lt : v < st.vCur) (hv'_le : v' ≤ v)
    {sgId : ℕ} {e : SubgroupEntry w}
    (hmem_v : sgId ∈ st.verSgs v) (hsg : st.sgMap sgId = some e)
    (hsmall : 2 * e.idx.size < w)
    (hlive_all : ∀ (s : Fin w) B_u, e.idx.vals s = some B_u → isChainLive st v B_u = true) :
    let e' : SubgroupEntry w := { e with ver := v' }
    let verCnt' :=
      if v = v' then st.verChainCnt
      else Function.update
        (Function.update st.verChainCnt v (st.verChainCnt v - e.idx.size))
        v' (st.verChainCnt v' + e.idx.size)
    let stR : DynBlockState w :=
      { st with
          sgMap := Function.update st.sgMap sgId (some e'),
          verSgs := Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)),
          verChainCnt := verCnt' }
    SgStoreInv w stR maxBu (some sgId) v' ∧
    PurMemRel st stR ∧
    stR.mem = st.mem ∧ stR.fullInit = st.fullInit ∧ stR.numBlocks = st.numBlocks ∧
    stR.threshold = st.threshold ∧ stR.initVal = st.initVal ∧ stR.useChain = st.useChain ∧
    stR.bvBase = st.bvBase ∧ stR.bvEnd = st.bvEnd ∧ stR.bv01 = st.bv01 ∧ stR.bv10 = st.bv10 ∧
    stR.verDict = st.verDict ∧ stR.vCur = st.vCur ∧ stR.curFull = st.curFull ∧
    stR.latestSg = st.latestSg ∧
    (∀ u, u ≠ v → stR.verSgs u = st.verSgs u) ∧
    stR.verSgs v = listEraseOne sgId (st.verSgs v) ∧
    (∀ id, id ≠ sgId → stR.sgMap id = st.sgMap id) ∧
    stR.sgMap sgId = some e' ∧
    (PurLiveWf w st maxBu v' → PurLiveWf w stR maxBu v') ∧
    (∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
      ∃ e1, stR.sgMap id0 = some e1 ∧ e1.idx.vals s0 = some bu0 ∧
        e1.partner s0 = e0.partner s0 ∧ e1.ver = if id0 = sgId then v' else e0.ver) ∧
    (∀ id1 e1 (s1 : Fin w) bu1, stR.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
      ∃ e0, st.sgMap id1 = some e0 ∧ e0.idx.vals s1 = some bu1 ∧
        e1.partner s1 = e0.partner s1 ∧ e1.ver = if id1 = sgId then v' else e0.ver) ∧
    purPotNoGold w stR (some sgId) + 1 = purPotNoGold w st none ∧
    effGoldNum stR v' (some sgId) + (v - v') * e.idx.size = effGoldNum st v' none ∧
    oldSubgroups stR + 1 = oldSubgroups st ∧
    activeBv01Count stR = activeBv01Count st ∧
    activeBv10Count stR = activeBv10Count st ∧
    dynFreeBlocks stR = dynFreeBlocks st := by
  obtain ⟨e0, he0, he_inv, he_ver, he_pos⟩ := (h.hver_sgs v hv_lt).2 sgId hmem_v
  rw [hsg] at he0; cases he0
  have hv'_lt : v' < st.vCur := by omega
  have hnd_v := verSgs_nodup h hv_lt
  have hsg_not_u : ∀ u < st.vCur, u ≠ v → sgId ∉ st.verSgs u := fun u hu hne =>
    verSgs_disj h hu hv_lt hne hmem_v
  set e' : SubgroupEntry w := { e with ver := v' }
  set verCnt' :=
    if v = v' then st.verChainCnt
    else Function.update
      (Function.update st.verChainCnt v (st.verChainCnt v - e.idx.size))
      v' (st.verChainCnt v' + e.idx.size)
  set stR : DynBlockState w :=
    { st with
        sgMap := Function.update st.sgMap sgId (some e'),
        verSgs := Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)),
        verChainCnt := verCnt' }
  have hsg_not_cf : sgId ∉ st.curFull := fun hm => by
    obtain ⟨e2, he2, _, hv2, _⟩ := h.hcur_full sgId hm
    rw [hsg] at he2; cases he2; omega
  have hsg_not_lat : st.latestSg ≠ some sgId := fun hl => by
    obtain ⟨e2, he2, _, hv2, _, _⟩ := h.hlatest sgId hl
    rw [hsg] at he2; cases he2; omega
  have hmem_actR : ∀ id, id ∈ allActiveSgIds stR ↔ id ∈ allActiveSgIds st ∧ id ≠ sgId := by
    intro id
    simp only [mem_allActiveSgIds_iff, stR]
    constructor
    · rintro (⟨u, hu, hmu⟩ | hcf | hlat)
      · by_cases huv : u = v
        · subst huv; rw [Function.update_self] at hmu
          obtain ⟨hm0, hne⟩ := (listEraseOne_mem_iff hnd_v).mp hmu
          exact ⟨Or.inl ⟨u, hu, hm0⟩, hne⟩
        · rw [Function.update_of_ne huv] at hmu
          exact ⟨Or.inl ⟨u, hu, hmu⟩, fun heq => hsg_not_u u hu huv (heq ▸ hmu)⟩
      · exact ⟨Or.inr (Or.inl hcf), fun heq => hsg_not_cf (heq ▸ hcf)⟩
      · exact ⟨Or.inr (Or.inr hlat), fun heq => hsg_not_lat (heq ▸ hlat)⟩
    · rintro ⟨⟨u, hu, hmu⟩ | hcf | hlat, hne⟩
      · left; refine ⟨u, hu, ?_⟩
        by_cases huv : u = v
        · subst huv; rw [Function.update_self]; exact (listEraseOne_mem_iff hnd_v).mpr ⟨hmu, hne⟩
        · rw [Function.update_of_ne huv]; exact hmu
      · exact Or.inr (Or.inl hcf)
      · exact Or.inr (Or.inr hlat)
  have hmem_allR : ∀ id, id ∈ allActiveSgIds stR ++ (some sgId).toList ↔
      id ∈ allActiveSgIds st := by
    intro id
    rw [List.mem_append, hmem_actR id]
    simp only [Option.toList_some, List.mem_singleton]
    by_cases hid : id = sgId
    · subst id
      simp [(mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, hv_lt, hmem_v⟩)]
    · simp [hid]
  have hndR : (allActiveSgIds stR ++ (some sgId).toList).Nodup := by
    have hnd0 := h.hnd_all; simp only [Option.toList_none, List.append_nil] at hnd0
    simp only [allActiveSgIds_eq] at hnd0
    have h1 := List.nodup_append.mp hnd0
    have h2 := List.nodup_append.mp h1.1
    have hfm0 := List.nodup_flatMap.mp h2.1
    have hfmR : ((List.range st.vCur).flatMap stR.verSgs).Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun u hu => ?_, ?_⟩
      · dsimp only [stR]
        by_cases huv : u = v
        · subst huv; rw [Function.update_self]; exact listEraseOne_nodup hnd_v
        · rw [Function.update_of_ne huv]; exact hfm0.1 u hu
      · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
        have horig := List.pairwise_iff_getElem.mp hfm0.2 i j hi hj hij
        simp only [List.getElem_range] at horig ⊢
        intro x hxi hxj
        have hsub : ∀ u, x ∈ stR.verSgs u → x ∈ st.verSgs u := fun u hx => by
          dsimp only [stR] at hx
          by_cases huv : u = v
          · subst huv; rw [Function.update_self] at hx
            exact ((listEraseOne_mem_iff hnd_v).mp hx).1
          · rw [Function.update_of_ne huv] at hx; exact hx
        exact horig (hsub i hxi) (hsub j hxj)
    have hact_nd : (allActiveSgIds stR).Nodup := by
      simp only [allActiveSgIds_eq]
      have hfm_sub : ∀ x, x ∈ (List.range st.vCur).flatMap stR.verSgs →
          x ∈ (List.range st.vCur).flatMap st.verSgs := fun x hx => by
        obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hx
        dsimp only [stR] at hmu
        by_cases huv : u = v
        · subst huv; rw [Function.update_self] at hmu
          exact List.mem_flatMap.mpr ⟨u, hu, ((listEraseOne_mem_iff hnd_v).mp hmu).1⟩
        · rw [Function.update_of_ne huv] at hmu
          exact List.mem_flatMap.mpr ⟨u, hu, hmu⟩
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr
        ⟨hfmR, h2.2.1, fun a ha b hb heq => h2.2.2 a (hfm_sub a ha) b hb heq⟩,
        h1.2.1, fun a ha b hb heq => ?_⟩
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact h1.2.2 a (List.mem_append.mpr (Or.inl (hfm_sub a ha1))) b hb heq
      · exact h1.2.2 a (List.mem_append.mpr (Or.inr ha2)) b hb heq
    refine List.nodup_append.mpr ⟨hact_nd, List.nodup_singleton sgId, fun a ha b hb heq => ?_⟩
    simp only [Option.toList_some, List.mem_singleton] at hb; subst hb; subst heq
    exact ((hmem_actR a).mp ha).2 rfl
  have hold_sg_eq : oldSubgroups stR + 1 = oldSubgroups st := by
    simp only [oldSubgroups_eq]; dsimp only [stR]
    have hv_mem : v ∈ Finset.range st.vCur := Finset.mem_range.mpr hv_lt
    rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem, Function.update_self]
    have hrest : ((Finset.range st.vCur).erase v).sum
        (fun u => (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)) u).length) =
        ((Finset.range st.vCur).erase v).sum (fun u => (st.verSgs u).length) :=
      Finset.sum_congr rfl fun u hu => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
    rw [hrest]; have := listEraseOne_length_mem hmem_v; omega
  have hsg_list_v : sgListChains stR.sgMap (stR.verSgs v) + e.idx.size =
      sgListChains st.sgMap (st.verSgs v) := by
    dsimp only [stR]
    rw [Function.update_self,
      sgListChains_update_not_mem (fun hm => ((listEraseOne_mem_iff hnd_v).mp hm).2 rfl)]
    exact sgListChains_listEraseOne hnd_v hmem_v hsg
  have hsg_list_o : ∀ u < st.vCur, u ≠ v →
      sgListChains stR.sgMap (stR.verSgs u) = sgListChains st.sgMap (st.verSgs u) := by
    intro u hu huv; dsimp only [stR]; rw [Function.update_of_ne huv]
    exact sgListChains_update_not_mem (hsg_not_u u hu huv) _
  have hmiss_v : sgListMissing stR.sgMap (stR.verSgs v) + (w - e.idx.size) =
      sgListMissing st.sgMap (st.verSgs v) := by
    dsimp only [stR]
    rw [Function.update_self,
      sgListMissing_update_not_mem (fun hm => ((listEraseOne_mem_iff hnd_v).mp hm).2 rfl)]
    exact sgListMissing_listEraseOne hnd_v hmem_v hsg
  have hmiss_o : ∀ u < st.vCur, u ≠ v →
      sgListMissing stR.sgMap (stR.verSgs u) = sgListMissing st.sgMap (st.verSgs u) := by
    intro u hu huv; dsimp only [stR]; rw [Function.update_of_ne huv]
    exact sgListMissing_update_not_mem (hsg_not_u u hu huv) _
  have hcur_eq : curChains stR = curChains st := by
    simp only [curChains_eq]; dsimp only [stR]
    rw [sgListChains_update_not_mem hsg_not_cf]
    cases hl : st.latestSg with
    | none => rfl
    | some lid =>
      have hne : lid ≠ sgId := fun heq => hsg_not_lat (heq ▸ hl)
      dsimp only; rw [Function.update_of_ne hne]
  have hinvR : SgStoreInv w stR maxBu (some sgId) v' :=
    { huc := h.huc, hfull := h.hfull, ht_le := h.ht_le, hw13 := h.hw13, hmax_bd := h.hmax_bd,
      hmem_bd := h.hmem_bd, hbv_base := h.hbv_base, hbv_end := h.hbv_end, hvd := h.hvd,
      hnd_all := hndR,
      hdom := fun id => by
        rw [hmem_allR id]
        have hdom0 := h.hdom id; simp only [Option.toList_none, List.append_nil] at hdom0
        rw [hdom0]; dsimp only [stR]
        by_cases hid : id = sgId
        · subst id; simp [hsg]
        · rw [Function.update_of_ne hid],
      hfree_nd := h.hfree_nd,
      hfree_disj := fun id hid => by
        rw [hmem_allR id]
        have hf := h.hfree_disj id hid; simp only [Option.toList_none, List.append_nil] at hf
        exact hf,
      hact_lt := fun id hid => by
        rw [hmem_allR id] at hid
        exact h.hact_lt id (by simp [hid]),
      hnext_eq := by
        have h1 : sgTotalCount stR + 1 = sgTotalCount st := by
          simp only [sgTotalCount_eq]
          change (oldSubgroups stR + st.curFull.length + if st.latestSg.isSome then 1 else 0) + 1 =
            oldSubgroups st + st.curFull.length + if st.latestSg.isSome then 1 else 0
          omega
        have h0 := h.hnext_eq
        simp only [Option.toList_none, List.length_nil, Nat.add_zero] at h0
        change st.nextSgId = sgTotalCount stR + 1 + st.freeSgIds.length; omega,
      hnext_bd := h.hnext_bd,
      hver_hi := fun u hu => by
        dsimp only [stR] at hu ⊢; rw [Function.update_of_ne (by omega)]; exact h.hver_hi u hu,
      hcnt_hi := fun u hu => by
        dsimp only [stR, verCnt'] at hu ⊢; split_ifs
        · exact h.hcnt_hi u hu
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h.hcnt_hi u hu,
      hver_sgs := fun u hu => by
        have hex_c : extraSgChains stR.sgMap (some sgId) = e.idx.size := by
          simp [extraSgChains_eq, stR, e']
        constructor
        · rw [hex_c]; simp only [Option.isSome_some, true_and]
          have h0 := (h.hver_sgs u hu).1
          simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
            at h0
          dsimp only [stR, verCnt']
          by_cases hvv : v = v'
          · subst hvv; simp only [↓reduceIte]
            by_cases huv : u = v
            · subst huv; simp only [↓reduceIte]; rw [h0]
              have h1 := hsg_list_v; dsimp only [stR] at h1; omega
            · simp only [huv, ↓reduceIte, Nat.add_zero]
              have h1 := hsg_list_o u hu huv; dsimp only [stR] at h1; rw [h1, h0]
          · simp only [hvv, ↓reduceIte]
            by_cases huv' : u = v'
            · subst huv'; simp only [Function.update_self, ↓reduceIte]
              have h1 := hsg_list_o u hu (Ne.symm hvv); dsimp only [stR] at h1
              rw [h1, h0]
            · rw [Function.update_of_ne huv']; simp only [huv', ↓reduceIte, Nat.add_zero]
              by_cases huv : u = v
              · subst huv; rw [Function.update_self]
                have h1 := hsg_list_v; dsimp only [stR] at h1; omega
              · rw [Function.update_of_ne huv]
                have h1 := hsg_list_o u hu huv; dsimp only [stR] at h1; rw [h1, h0]
        · intro id hid
          dsimp only [stR] at hid ⊢
          by_cases huv : u = v
          · subst huv; rw [Function.update_self] at hid
            obtain ⟨hm0, hne⟩ := (listEraseOne_mem_iff hnd_v).mp hid
            rw [Function.update_of_ne hne]; exact (h.hver_sgs u hu).2 id hm0
          · rw [Function.update_of_ne huv] at hid
            have hne : id ≠ sgId := fun heq => hsg_not_u u hu huv (heq ▸ hid)
            rw [Function.update_of_ne hne]; exact (h.hver_sgs u hu).2 id hid,
      hcur_cnt := by
        dsimp only [stR, verCnt']; rw [hcur_eq]
        split_ifs
        · exact h.hcur_cnt
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.hcur_cnt,
      hcur_full := fun id hid => by
        have hne : id ≠ sgId := fun heq => hsg_not_cf (heq ▸ hid)
        dsimp only [stR]; rw [Function.update_of_ne hne]; exact h.hcur_full id hid,
      hlatest := fun lid hl => by
        have hne : lid ≠ sgId := fun heq => hsg_not_lat (heq ▸ hl)
        dsimp only [stR]; rw [Function.update_of_ne hne]; exact h.hlatest lid hl,
      hextra := fun did hd => by
        simp only [Option.some.injEq] at hd; subst did
        have := h.hw13
        exact ⟨hv'_lt, e', by simp [stR], he_inv, rfl, he_pos, by dsimp only [e']; omega⟩,
      hwf := fun id1 e1 s1 bu1 hsg1 hv1 => by
        have hpair : ∃ e0, st.sgMap id1 = some e0 ∧ e0.idx.vals s1 = some bu1 ∧
            e1.partner s1 = e0.partner s1 ∧ e1.ver = if id1 = sgId then v' else e0.ver := by
          dsimp only [stR] at hsg1
          by_cases hid : id1 = sgId
          · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
            exact ⟨e, hsg, hv1, rfl, by simp [e']⟩
          · rw [Function.update_of_ne hid] at hsg1; exact ⟨e1, hsg1, hv1, rfl, by simp [hid]⟩
        obtain ⟨e0, hsg0, hv0, hp_eq, hver_eq⟩ := hpair
        have hw0 := h.hwf id1 e0 s1 bu1 hsg0 hv0
        refine ⟨by rw [hp_eq]; exact hw0.1, by rw [hp_eq]; exact hw0.2.1,
          by rw [hp_eq]; exact hw0.2.2.1,
          fun Bu' h1 h2 h3 => by rw [hp_eq]; exact hw0.2.2.2.1 Bu' h1 h2 h3,
          fun id2 e2 s2 bu2 hsg2 hv2 hp2 => ?_, fun hlive1 => ?_⟩
        · dsimp only [stR] at hsg2
          by_cases hid2 : id2 = sgId
          · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
            exact hw0.2.2.2.2.1 sgId e s2 bu2 hsg hv2 (hp2.trans hp_eq)
          · rw [Function.update_of_ne hid2] at hsg2
            exact hw0.2.2.2.2.1 id2 e2 s2 bu2 hsg2 hv2 (hp2.trans hp_eq)
        · have hlive0 : isChainLive st e0.ver bu1 = true := by
            by_cases hid : id1 = sgId
            · subst id1; rw [hsg] at hsg0; cases hsg0; rw [he_ver]; exact hlive_all s1 bu1 hv0
            · simp only [hid, ↓reduceIte] at hver_eq
              simp only [isChainLive_eq] at hlive1 ⊢; rw [hver_eq] at hlive1; exact hlive1
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hlive0
          refine ⟨h1, h2, by rw [hp_eq]; exact h3, by rw [hp_eq]; exact h4, h5,
            fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
          dsimp only [stR] at hsg2
          by_cases hid2 : id2 = sgId
          · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
            exact h6 sgId e s2 hsg hv2 (by rw [he_ver]; exact hlive_all s2 bu1 hv2)
          · rw [Function.update_of_ne hid2] at hsg2
            exact h6 id2 e2 s2 hsg2 hv2 hlive2 }
  have hlw_iff : ∀ B', (lookupSgWritten stR B').isSome ↔ (lookupSgWritten st B').isSome := by
    intro B'; constructor <;> intro hs
    · cases hm : lookupSgWritten stR B' with
      | none => rw [hm] at hs; simp at hs
      | some val =>
        rcases val with ⟨id1, s1, e1, bu1⟩
        obtain ⟨hsg1, hv1, hp1⟩ :=
          (sgStore_lookupSgWritten_some_iff hinvR B' id1 s1 e1 bu1).mp hm
        dsimp only [stR] at hsg1
        by_cases hid : id1 = sgId
        · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
          rw [(sgStore_lookupSgWritten_some_iff h B' sgId s1 e bu1).mpr ⟨hsg, hv1, hp1⟩]; simp
        · rw [Function.update_of_ne hid] at hsg1
          rw [(sgStore_lookupSgWritten_some_iff h B' id1 s1 e1 bu1).mpr ⟨hsg1, hv1, hp1⟩]; simp
    · cases hm : lookupSgWritten st B' with
      | none => rw [hm] at hs; simp at hs
      | some val =>
        rcases val with ⟨id0, s0, e0, bu0⟩
        obtain ⟨hsg0, hv0, hp0⟩ :=
          (sgStore_lookupSgWritten_some_iff h B' id0 s0 e0 bu0).mp hm
        by_cases hid : id0 = sgId
        · subst id0; rw [hsg] at hsg0; cases hsg0
          rw [(sgStore_lookupSgWritten_some_iff hinvR B' sgId s0 e' bu0).mpr
            ⟨by simp [stR], hv0, hp0⟩]; simp
        · rw [(sgStore_lookupSgWritten_some_iff hinvR B' id0 s0 e0 bu0).mpr
            ⟨by dsimp only [stR]; rw [Function.update_of_ne hid]; exact hsg0, hv0, hp0⟩]; simp
  have hpurR : PurMemRel st stR :=
    { ht := rfl, hinit := rfl, hmem_ge := fun _ _ => rfl,
      hmem_none := fun a _ hn2 =>
        ⟨fun _ => rfl, fun hs0 => by
          have hs2 := (hlw_iff _).mpr hs0; rw [hn2] at hs2; simp at hs2⟩,
      hmem_some := fun B' hs2 => ⟨(hlw_iff B').mp hs2, rfl, fun _ _ _ _ _ => rfl⟩ }
  have hv_mem : v ∈ Finset.range st.vCur := Finset.mem_range.mpr hv_lt
  have hold_ch_eq : oldChains stR + e.idx.size = oldChains st := by
    simp only [oldChains_eq]
    change (Finset.range st.vCur).sum (fun u => sgListChains stR.sgMap (stR.verSgs u)) +
        e.idx.size =
      (Finset.range st.vCur).sum (fun u => sgListChains st.sgMap (st.verSgs u))
    rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
    have hrest : ((Finset.range st.vCur).erase v).sum
        (fun u => sgListChains stR.sgMap (stR.verSgs u)) =
        ((Finset.range st.vCur).erase v).sum (fun u => sgListChains st.sgMap (st.verSgs u)) :=
      Finset.sum_congr rfl fun u hu => by
        have h1 := Finset.mem_erase.mp hu
        exact hsg_list_o u (Finset.mem_range.mp h1.2) h1.1
    rw [hrest]; omega
  have hmiss_eq : sgMissingSlots stR + (w - e.idx.size) = sgMissingSlots st := by
    simp only [sgMissingSlots_eq]
    have hcf_m : sgListMissing stR.sgMap stR.curFull = sgListMissing st.sgMap st.curFull :=
      sgListMissing_update_not_mem hsg_not_cf _
    rw [hcf_m]
    have hs : (Finset.range st.vCur).sum (fun u => sgListMissing stR.sgMap (stR.verSgs u)) +
        (w - e.idx.size) =
        (Finset.range st.vCur).sum (fun u => sgListMissing st.sgMap (st.verSgs u)) := by
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
      have hrest : ((Finset.range st.vCur).erase v).sum
          (fun u => sgListMissing stR.sgMap (stR.verSgs u)) =
          ((Finset.range st.vCur).erase v).sum (fun u => sgListMissing st.sgMap (st.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          have h1 := Finset.mem_erase.mp hu
          exact hmiss_o u (Finset.mem_range.mp h1.2) h1.1
      rw [hrest]; omega
    change ((Finset.range st.vCur).sum (fun u => sgListMissing stR.sgMap (stR.verSgs u)) +
        sgListMissing st.sgMap st.curFull) + (w - e.idx.size) =
      (Finset.range st.vCur).sum (fun u => sgListMissing st.sgMap (st.verSgs u)) +
        sgListMissing st.sgMap st.curFull
    omega
  have hgold_drop : sgGoldNum stR + v * e.idx.size = sgGoldNum st := by
    simp only [sgGoldNum_eq]; rw [hcur_eq]
    have hs : (Finset.range st.vCur).sum (fun u => u * sgListChains stR.sgMap (stR.verSgs u)) +
        v * e.idx.size =
        (Finset.range st.vCur).sum (fun u => u * sgListChains st.sgMap (st.verSgs u)) := by
      rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
      have hrest : ((Finset.range st.vCur).erase v).sum
          (fun u => u * sgListChains stR.sgMap (stR.verSgs u)) =
          ((Finset.range st.vCur).erase v).sum
            (fun u => u * sgListChains st.sgMap (st.verSgs u)) :=
        Finset.sum_congr rfl fun u hu => by
          have h1 := Finset.mem_erase.mp hu
          rw [hsg_list_o u (Finset.mem_range.mp h1.2) h1.1]
      rw [hrest]
      have h1 : v * sgListChains st.sgMap (st.verSgs v) =
          v * sgListChains stR.sgMap (stR.verSgs v) + v * e.idx.size := by
        rw [← hsg_list_v]; ring
      rw [h1]; omega
    change ((Finset.range st.vCur).sum (fun u => u * sgListChains stR.sgMap (stR.verSgs u)) +
        st.vCur * curChains st) + v * e.idx.size =
      (Finset.range st.vCur).sum (fun u => u * sgListChains st.sgMap (st.verSgs u)) +
        st.vCur * curChains st
    omega
  have hnot_half : ¬(w / 2 < e.idx.size) := by omega
  refine ⟨hinvR, hpurR, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun u huv => Function.update_of_ne huv _ _,
    Function.update_self _ _ _,
    fun id hid => Function.update_of_ne hid _ _,
    Function.update_self _ _ _,
    fun hpl id1 e1 s1 bu1 hsg1 hv1 hlive1 => ?_,
    fun id0 e0 s0 bu0 hsg0 hv0 => ?_,
    fun id1 e1 s1 bu1 hsg1 hv1 => ?_,
    ?_, ?_, hold_sg_eq, rfl, rfl, rfl⟩
  · dsimp only at hsg1
    by_cases hid1 : id1 = sgId
    · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
      have hlive0 : purLive st v' e.ver bu1 = true := by
        rw [purLive_eq_ite, he_ver]; split_ifs
        · rfl
        · exact hlive_all s1 bu1 hv1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpl sgId e s1 bu1 hsg hv1 hlive0
      refine ⟨h1, h2, h3, h4, h5, fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
      dsimp only at hsg2
      by_cases hid2 : id2 = sgId
      · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
        have hl0 : purLive st v' e.ver bu1 = true := by
          rw [purLive_eq_ite, he_ver]; split_ifs
          · rfl
          · exact hlive_all s2 bu1 hv2
        exact h6 sgId e s2 hsg hv2 hl0
      · rw [Function.update_of_ne hid2] at hsg2
        exact h6 id2 e2 s2 hsg2 hv2 hlive2
    · rw [Function.update_of_ne hid1] at hsg1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpl id1 e1 s1 bu1 hsg1 hv1 hlive1
      refine ⟨h1, h2, h3, h4, h5, fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
      dsimp only at hsg2
      by_cases hid2 : id2 = sgId
      · subst id2; simp only [Function.update_self, Option.some.injEq] at hsg2; subst hsg2
        have hl0 : purLive st v' e.ver bu1 = true := by
          rw [purLive_eq_ite, he_ver]; split_ifs
          · rfl
          · exact hlive_all s2 bu1 hv2
        exact h6 sgId e s2 hsg hv2 hl0
      · rw [Function.update_of_ne hid2] at hsg2
        exact h6 id2 e2 s2 hsg2 hv2 hlive2
  · by_cases hid : id0 = sgId
    · subst id0; rw [hsg] at hsg0; cases hsg0
      exact ⟨e', Function.update_self _ _ _, hv0, rfl, by simp [e']⟩
    · exact ⟨e0, by dsimp only; rw [Function.update_of_ne hid]; exact hsg0, hv0, rfl,
        by simp [hid]⟩
  · dsimp only at hsg1
    by_cases hid : id1 = sgId
    · subst id1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
      exact ⟨e, hsg, hv1, rfl, by simp [e']⟩
    · rw [Function.update_of_ne hid] at hsg1
      exact ⟨e1, hsg1, hv1, rfl, by simp [hid]⟩
  · change purPotNoGold w stR (some sgId) + 1 = purPotNoGold w st none
    simp only [purPotNoGold_eq, effChains_eq, effMissing_eq, sgTotalChains_eq, extraSgChains_eq,
      extraSgMissing_eq, dstHalfFlag_eq]
    have hsg_self : stR.sgMap sgId = some e' := Function.update_self _ _ _
    simp only [hsg_self, Option.isNone_some, Option.isNone_none, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    dsimp only [e']
    simp only [hnot_half, ↓reduceIte, Nat.add_zero]
    change 40 * activeBv10Count st + 120 * (oldChains stR + curChains stR + e.idx.size) +
        40 * (sgMissingSlots stR + (w - e.idx.size)) + 40 * st.vCur +
        6 * bitsetPopcount st.verDict.R w + 1 =
      40 * activeBv10Count st + 120 * (oldChains st + curChains st) +
        40 * sgMissingSlots st + 40 * st.vCur + 6 * bitsetPopcount st.verDict.R w + 1
    rw [hcur_eq]; omega
  · change effGoldNum stR v' (some sgId) + (v - v') * e.idx.size = effGoldNum st v' none
    simp only [effGoldNum_eq, extraSgChains_eq]
    have hsg_self : stR.sgMap sgId = some e' := Function.update_self _ _ _
    simp only [hsg_self, Nat.mul_zero, Nat.add_zero]
    have hmul : v' * e.idx.size + (v - v') * e.idx.size = v * e.idx.size := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hv'_le]
    dsimp only [e']; omega

end Papers.arxiv_1803_09675
