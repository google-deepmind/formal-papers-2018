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

public import Papers.arxiv_1803_09675.DynamicBlockPurLoop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Full Purification Specification and Gold-Coin Potential Proof (`DynamicBlockPurify`)

This module proves the complete specification of `purifyState` (`main.tex` Section 5.3,
L1674–1690 & L1708–1790).

## Main results

* `purifyState_spec`: restores full `ChainCoreRep` with `st'.vCur < 2 * w`, preserves reads,
  does not increase `oldSubgroups` or `sgTotalCount`, preserves `dynFreeBlocks` and `curChains`,
  and pays its entire cost with `cPur + dynBlockPot w st' ≤ 100 + dynBlockPot w st`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-- **Full specification of `purifyState st N_new`** (`main.tex` L1674–1690 & L1708–1790):
restores full `ChainCoreRep` with `st'.vCur < 2 * w`, preserves reads and `dynFreeBlocks` and
`curChains`, does not increase `oldSubgroups` or `sgTotalCount`, and pays all work in `O(1)`
amortized steps (`cPur + dynBlockPot w st' ≤ 100 + dynBlockPot w st`). -/
theorem purifyState_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w} {N_new : ℕ}
    (hinv : SgStoreInv w st N_new none 0)
    (hN : st.numBlocks = N_new) (hN_mb : N_new = mb.numBlocks)
    (hinit : st.initVal = mb.initVal) (hinit_bd : st.initVal < 2 ^ w)
    (ht_lt : st.threshold < N_new) (hN_bd : N_new * dynBlockLayout.b < 2 ^ w)
    (hread : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i)
    (hbv_win :
      st.bvBase ≤ st.threshold ∧ st.bvBase ≤ st.bvEnd ∧ st.bvEnd ≤ N_new ∧
      st.bvEnd - st.bvBase ≤ 64 * w ∧
      (∀ k, st.bvEnd - st.bvBase ≤ k → st.bv01.testBit k = false ∧ st.bv10.testBit k = false))
    (hbv01_birth :
      ∃ birth : ℕ → ℕ,
        (∀ B, st.threshold ≤ B → B < st.bvEnd → st.bv01.testBit (B - st.bvBase) = true →
          birth B + 2 ≤ st.threshold ∧ B < birth B + 64 * w) ∧
        (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv01.testBit (B₁ - st.bvBase) = true →
          st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv01.testBit (B₂ - st.bvBase) = true →
          B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁))
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd → st.bv10.testBit (B_u - st.bvBase) = true →
        st.bv01.testBit (B_u - st.bvBase) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv10.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv10.testBit (B₂ - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    {bounds : List ℕ} (hvd_rep : VerDictRep 3 w bounds st.verDict)
    (hblen : bounds.length = 2 * w)
    (hbleN : ∀ v (hv : v < bounds.length), bounds[v]'hv ≤ N_new)
    (hbmono : ∀ v₁ v₂ (h1 : v₁ < v₂) (h2 : v₂ < bounds.length),
      bounds[v₁]'(by omega) ≤ bounds[v₂]'h2)
    (hvc : st.vCur = 2 * w) (hcf_empty : st.curFull = []) :
    let r := purifyState st N_new
    ChainCoreRep w mb r.1 ∧
    oldSubgroups r.1 ≤ oldSubgroups st ∧
    sgTotalCount r.1 ≤ sgTotalCount st ∧
    curChains r.1 = curChains st ∧
    dynFreeBlocks r.1 = dynFreeBlocks st ∧
    r.2 + dynBlockPot w r.1 ≤ 100 + dynBlockPot w st := by
  have hw13 := hinv.hw13
  have hw0 : 0 < w := by omega
  have hlat_not_old : ∀ lid, st.latestSg = some lid →
      ∀ u < st.vCur, lid ∉ st.verSgs u := fun lid hl u hu hmu => by
    obtain ⟨e1, he1, _, hv1, _, _⟩ := hinv.hlatest lid hl
    obtain ⟨e2, he2, _, hv2, _⟩ := (hinv.hver_sgs u hu).2 lid hmu
    rw [he1] at he2; cases he2; omega
  simp only [purifyState_eq]
  by_cases htop0 : st.verChainCnt (2 * w - 1) = 0
  · simp only [htop0, ↓reduceIte]
    have hvs_top : st.verSgs (2 * w - 1) = [] := by
      have hcnt := (hinv.hver_sgs (2 * w - 1) (by rw [hvc]; omega)).1
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]
        at hcnt
      rw [htop0] at hcnt
      cases hv : st.verSgs (2 * w - 1) with
      | nil => rfl
      | cons a rest =>
        obtain ⟨e, he, _, _, hpos⟩ :=
          (hinv.hver_sgs (2 * w - 1) (by rw [hvc]; omega)).2 a (by simp [hv])
        simp only [hv, sgListChains_cons, he] at hcnt; omega
    have hrem_valid : verDictValid (3 * w) bounds (.remove 1) := by
      simp only [verDictValid_remove, hblen]; omega
    have hvd_step := verDictStep_rep 3 w hw0 hvd_rep (.remove 1) hrem_valid
    have hvd_am := verDictStep_amortized 3 w hw0 hvd_rep (.remove 1) hrem_valid
    set vd1 := (verDictStep 3 w st.verDict (.remove 1)).1
    set cRem := (verDictStep 3 w st.verDict (.remove 1)).2.2
    set bounds' := bounds.take (2 * w - 1)
    have hvd1_rep : VerDictRep 3 w bounds' vd1 := by
      have h1 := hvd_step.1
      simp only [verDictStepFn_remove, hblen] at h1
      exact h1
    have hb'_len : bounds'.length = 2 * w - 1 := by simp [bounds', hblen]
    have hmin_eq : ∀ u < 2 * w - 1, vd1.minbound u = st.verDict.minbound u := fun u hu => by
      have h1 : vd1.minbound u = bounds'[u]'(by omega) :=
        verDictRep_minbound_eq hw0 hvd1_rep (by omega)
      have h2 : st.verDict.minbound u = bounds[u]'(by omega) :=
        verDictRep_minbound_eq hw0 hvd_rep (by omega)
      rw [h1, h2]; simp [bounds']
    set pL :=
      match st.latestSg with
      | none => (st.sgMap, 0)
      | some lid =>
        match st.sgMap lid with
        | none => (st.sgMap, 0)
        | some le =>
          (Function.update st.sgMap lid (some { le with ver := 2 * w - 1 }), le.idx.size)
    set sgMap' := pL.1
    set latestSz := pL.2
    set verCnt' := Function.update (Function.update st.verChainCnt (2 * w) 0) (2 * w - 1) latestSz
    set stF : DynBlockState w :=
      { st with verDict := vd1, vCur := 2 * w - 1, sgMap := sgMap', verChainCnt := verCnt' }
    have hpL_props :
        latestSz = curChains st ∧
        (∀ id, st.latestSg ≠ some id → sgMap' id = st.sgMap id) ∧
        (∀ lid le, st.latestSg = some lid → st.sgMap lid = some le →
          sgMap' lid = some { le with ver := 2 * w - 1 } ∧ latestSz = le.idx.size) ∧
        (∀ id, (sgMap' id).isSome ↔ (st.sgMap id).isSome) := by
      cases hl : st.latestSg with
      | none =>
        refine ⟨by simp only [curChains_eq]; simp [hcf_empty, hl, latestSz, pL],
          fun _ _ => by simp [sgMap', pL, hl],
          fun _ _ h => by simp at h, fun _ => by simp [sgMap', pL, hl]⟩
      | some lid =>
        obtain ⟨le, hle, _, _, _, _⟩ := hinv.hlatest lid hl
        have hcur : curChains st = le.idx.size := by
          simp only [curChains_eq]; simp [hcf_empty, hl, hle]
        have hsg_eq : sgMap' =
            Function.update st.sgMap lid (some { le with ver := 2 * w - 1 }) := by
          simp [sgMap', pL, hl, hle]
        have hsz_eq : latestSz = le.idx.size := by simp [latestSz, pL, hl, hle]
        refine ⟨hsz_eq.trans hcur.symm,
          fun id hid => by
            rw [hsg_eq]; exact Function.update_of_ne (fun heq => hid (by rw [heq])) _ _,
          fun lid' le' h1 h2 => by
            simp only [Option.some.injEq] at h1; subst lid'
            rw [hle] at h2; cases h2; exact ⟨by rw [hsg_eq]; simp, hsz_eq⟩,
          fun id => by
            rw [hsg_eq]
            by_cases hid : id = lid
            · subst id; simp [hle]
            · rw [Function.update_of_ne hid]⟩
    have hact_eq : allActiveSgIds stF = allActiveSgIds st := by
      simp only [allActiveSgIds_eq]; dsimp only [stF]
      congr 2
      have hsub : st.vCur = (2 * w - 1) + 1 := by omega
      rw [hsub, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hvs_top, List.append_nil]
    have hold_sgs_eq : oldSubgroups stF = oldSubgroups st := by
      simp only [oldSubgroups_eq]; dsimp only [stF]
      have hsub : st.vCur = (2 * w - 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, hvs_top]; simp
    have hsg_list_old : ∀ u < 2 * w - 1,
        sgListChains sgMap' (st.verSgs u) = sgListChains st.sgMap (st.verSgs u) := fun u hu =>
      sgListChains_congr fun id hid =>
        hpL_props.2.1 id fun hl => hlat_not_old id hl u (by omega) hid
    have hmiss_old : ∀ u < 2 * w - 1,
        sgListMissing sgMap' (st.verSgs u) = sgListMissing st.sgMap (st.verSgs u) := fun u hu =>
      sgListMissing_congr fun id hid =>
        hpL_props.2.1 id fun hl => hlat_not_old id hl u (by omega) hid
    have hcur_eq : curChains stF = curChains st := by
      simp only [curChains_eq]; dsimp only [stF]; rw [hcf_empty]
      simp only [sgListChains_nil, Nat.zero_add]
      cases hl : st.latestSg with
      | none => rfl
      | some lid =>
        obtain ⟨le, hle, _, _, _, _⟩ := hinv.hlatest lid hl
        dsimp only; rw [(hpL_props.2.2.1 lid le hl hle).1, hle]
    have hlive_eq : ∀ id e0 e1, st.sgMap id = some e0 → stF.sgMap id = some e1 →
        e1.idx = e0.idx ∧ e1.partner = e0.partner ∧
        ∀ bu, isChainLive stF e1.ver bu = isChainLive st e0.ver bu := by
      intro id e0 e1 he0 he1
      by_cases hl : st.latestSg = some id
      · obtain ⟨h1, _⟩ := hpL_props.2.2.1 id e0 hl he0
        dsimp only [stF] at he1; rw [h1] at he1; cases he1
        obtain ⟨e', he', _, hv', _, _⟩ := hinv.hlatest id hl
        rw [he0] at he'; cases he'
        exact ⟨rfl, rfl, fun bu => by simp only [isChainLive_eq]; simp [stF, hv']⟩
      · have heq := hpL_props.2.1 id hl
        dsimp only [stF] at he1; rw [heq, he0] at he1; cases he1
        have hdom := (hinv.hdom id).mpr (by simp [he0])
        simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hcf_empty,
          List.not_mem_nil, false_or] at hdom
        rcases hdom with ⟨u, hu, hmu⟩ | hlat
        · obtain ⟨e', he', _, hv', _⟩ := (hinv.hver_sgs u hu).2 id hmu
          rw [he0] at he'; cases he'
          have hu_lt : u < 2 * w - 1 := by
            by_contra hge; have : u = 2 * w - 1 := by omega
            rw [this, hvs_top] at hmu; simp at hmu
          exact ⟨rfl, rfl, fun bu => by
            simp only [isChainLive_eq]; dsimp only [stF]
            simp only [show e0.ver ≠ 2 * w - 1 by omega, show e0.ver ≠ st.vCur by omega,
              ↓reduceIte, hmin_eq e0.ver (by omega)]⟩
        · exact absurd hlat hl
    have hinvF : SgStoreInv w stF N_new none 0 :=
      { huc := hinv.huc, hfull := hinv.hfull, ht_le := hinv.ht_le, hw13 := hw13,
        hmax_bd := hinv.hmax_bd, hmem_bd := hinv.hmem_bd, hbv_base := hinv.hbv_base,
        hbv_end := hinv.hbv_end,
        hvd := ⟨bounds', hvd1_rep, hb'_len, by dsimp only [stF]; omega⟩,
        hnd_all := by rw [hact_eq]; exact hinv.hnd_all,
        hdom := fun id => by rw [hact_eq, hinv.hdom id]; exact (hpL_props.2.2.2 id).symm,
        hfree_nd := hinv.hfree_nd,
        hfree_disj := fun id hid => by rw [hact_eq]; exact hinv.hfree_disj id hid,
        hact_lt := fun id hid => by rw [hact_eq] at hid; exact hinv.hact_lt id hid,
        hnext_eq := by
          have : sgTotalCount stF = sgTotalCount st := by
            simp only [sgTotalCount_eq]
            change oldSubgroups stF + st.curFull.length + (if st.latestSg.isSome then 1 else 0) =
              oldSubgroups st + st.curFull.length + (if st.latestSg.isSome then 1 else 0)
            rw [hold_sgs_eq]
          rw [this]; exact hinv.hnext_eq,
        hnext_bd := hinv.hnext_bd,
        hver_hi := fun u hu => by
          dsimp only [stF] at hu ⊢
          by_cases hu1 : u = 2 * w - 1
          · rw [hu1]; exact hvs_top
          · exact hinv.hver_hi u (by omega),
        hcnt_hi := fun u hu => by
          dsimp only [stF, verCnt'] at hu ⊢
          rw [Function.update_of_ne (by omega)]
          by_cases hu1 : u = 2 * w
          · rw [hu1, Function.update_self]
          · rw [Function.update_of_ne hu1]; exact hinv.hcnt_hi u (by omega),
        hver_sgs := fun u hu => by
          dsimp only [stF, verCnt'] at hu ⊢
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsg_list_old u hu]
          constructor
          · have h0 := (hinv.hver_sgs u (by omega)).1
            simpa using h0
          · intro id hid
            rw [hpL_props.2.1 id fun hl => hlat_not_old id hl u (by omega) hid]
            exact (hinv.hver_sgs u (by omega)).2 id hid,
        hcur_cnt := by
          change verCnt' (2 * w - 1) = curChains stF
          rw [hcur_eq, ← hpL_props.1]; simp [verCnt'],
        hcur_full := fun id hid => by rw [hcf_empty] at hid; simp at hid,
        hlatest := fun lid hl => by
          obtain ⟨le, hle, hli, _, hpos, hlt⟩ := hinv.hlatest lid hl
          exact ⟨{ le with ver := 2 * w - 1 }, (hpL_props.2.2.1 lid le hl hle).1,
            hli, rfl, hpos, hlt⟩,
        hextra := fun _ h => by simp at h,
        hwf := fun id1 e1 s1 bu1 hsg1 hv1 => by
          have hs0 : (st.sgMap id1).isSome :=
            (hpL_props.2.2.2 id1).mp (by dsimp only [stF] at hsg1; simp [hsg1])
          cases hsg0 : st.sgMap id1 with
          | none => rw [hsg0] at hs0; simp at hs0
          | some e0 =>
            obtain ⟨hi_eq, hp_eq, hlv_eq⟩ := hlive_eq id1 e0 e1 hsg0 hsg1
            have hv0 : e0.idx.vals s1 = some bu1 := by rw [← hi_eq]; exact hv1
            have hw0 := hinv.hwf id1 e0 s1 bu1 hsg0 hv0
            refine ⟨by rw [hp_eq]; exact hw0.1, by rw [hp_eq]; exact hw0.2.1,
              by rw [hp_eq]; exact hw0.2.2.1,
              fun Bu' h1 h2 h3 => by rw [hp_eq]; exact hw0.2.2.2.1 Bu' h1 h2 h3,
              fun id2 e2 s2 bu2 hsg2 hv2 hp2 => ?_, fun hlv1 => ?_⟩
            · have hs2 : (st.sgMap id2).isSome :=
                (hpL_props.2.2.2 id2).mp (by dsimp only [stF] at hsg2; simp [hsg2])
              cases hsg0' : st.sgMap id2 with
              | none => rw [hsg0'] at hs2; simp at hs2
              | some e0' =>
                obtain ⟨hi2, hp2', _⟩ := hlive_eq id2 e0' e2 hsg0' hsg2
                exact hw0.2.2.2.2.1 id2 e0' s2 bu2 hsg0' (by rw [← hi2]; exact hv2)
                  (by rw [← hp2', ← hp_eq]; exact hp2)
            · rw [hlv_eq bu1] at hlv1
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hlv1
              refine ⟨h1, h2, by rw [hp_eq]; exact h3, by rw [hp_eq]; exact h4, h5,
                fun id2 e2 s2 hsg2 hv2 hlv2 => ?_⟩
              have hs2 : (st.sgMap id2).isSome :=
                (hpL_props.2.2.2 id2).mp (by dsimp only [stF] at hsg2; simp [hsg2])
              cases hsg0' : st.sgMap id2 with
              | none => rw [hsg0'] at hs2; simp at hs2
              | some e0' =>
                obtain ⟨hi2, _, hlv2'⟩ := hlive_eq id2 e0' e2 hsg0' hsg2
                rw [hlv2' bu1] at hlv2
                exact h6 id2 e0' s2 hsg0' (by rw [← hi2]; exact hv2) hlv2 }
    have hlw_iff : ∀ B', (lookupSgWritten stF B').isSome ↔ (lookupSgWritten st B').isSome := by
      intro B'; constructor <;> intro hs
      · cases hm : lookupSgWritten stF B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id1, s1, e1, bu1⟩
          obtain ⟨hsg1, hv1, hp1⟩ :=
            (sgStore_lookupSgWritten_some_iff hinvF B' id1 s1 e1 bu1).mp hm
          have hs0 : (st.sgMap id1).isSome :=
            (hpL_props.2.2.2 id1).mp (by dsimp only [stF] at hsg1; simp [hsg1])
          cases hsg0 : st.sgMap id1 with
          | none => rw [hsg0] at hs0; simp at hs0
          | some e0 =>
            obtain ⟨hi, hp, _⟩ := hlive_eq id1 e0 e1 hsg0 hsg1
            rw [(sgStore_lookupSgWritten_some_iff hinv B' id1 s1 e0 bu1).mpr
              ⟨hsg0, by rw [← hi]; exact hv1, (congrFun hp s1).symm.trans hp1⟩]; simp
      · cases hm : lookupSgWritten st B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id0, s0, e0, bu0⟩
          obtain ⟨hsg0, hv0, hp0⟩ :=
            (sgStore_lookupSgWritten_some_iff hinv B' id0 s0 e0 bu0).mp hm
          have hs1 : (stF.sgMap id0).isSome := (hpL_props.2.2.2 id0).mpr (by simp [hsg0])
          cases hsg1 : stF.sgMap id0 with
          | none => rw [hsg1] at hs1; simp at hs1
          | some e1 =>
            obtain ⟨hi, hp, _⟩ := hlive_eq id0 e0 e1 hsg0 hsg1
            rw [(sgStore_lookupSgWritten_some_iff hinvF B' id0 s0 e1 bu0).mpr
              ⟨hsg1, by rw [hi]; exact hv0, (congrFun hp s0).trans hp0⟩]; simp
    have hrelF : PurMemRel st stF :=
      { ht := rfl, hinit := rfl, hmem_ge := fun _ _ => rfl,
        hmem_none := fun _ _ hn => ⟨fun _ => rfl, fun hs0 => by
          have hs1 := (hlw_iff _).mpr hs0; rw [hn] at hs1; simp at hs1⟩,
        hmem_some := fun B' hs => ⟨(hlw_iff B').mp hs, rfl, fun _ _ _ _ _ => rfl⟩ }
    have hreadF : ∀ i < N_new * dynBlockLayout.b,
        (dynBlockRead stF i).1 = mb.val i := fun i hi => by
      have heq := purMemRel_read_eq (hN ▸ hinv) (hN ▸ hinvF) hrelF rfl rfl rfl rfl hbv10_wf.1
        (fun id0 e0 s0 bu0 hsg0 hv0 hlv0 => by
          have hs1 : (stF.sgMap id0).isSome := (hpL_props.2.2.2 id0).mpr (by simp [hsg0])
          cases hsg1 : stF.sgMap id0 with
          | none => rw [hsg1] at hs1; simp at hs1
          | some e1 =>
            obtain ⟨hi, hp, hlv⟩ := hlive_eq id0 e0 e1 hsg0 hsg1
            exact ⟨id0, e1, s0, hsg1, by rw [hi]; exact hv0, congrFun hp s0,
              by rw [hlv]; exact hlv0⟩)
        (fun id1 e1 s1 bu1 hsg1 hv1 hlv1 => by
          have hs0 : (st.sgMap id1).isSome :=
            (hpL_props.2.2.2 id1).mp (by dsimp only [stF] at hsg1; simp [hsg1])
          cases hsg0 : st.sgMap id1 with
          | none => rw [hsg0] at hs0; simp at hs0
          | some e0 =>
            obtain ⟨hi, hp, hlv⟩ := hlive_eq id1 e0 e1 hsg0 hsg1
            exact ⟨id1, e0, s1, hsg0, by rw [← hi]; exact hv1, congrFun hp s1,
              by rw [← hlv]; exact hlv1⟩)
        i
      exact heq.trans (hread i hi)
    have hcoreF : ChainCoreRep w mb stF :=
      { hN := hN.trans hN_mb, hinit := hinit, hinit_bd := hinit_bd, hfull := hinvF.hfull,
        huc := hinvF.huc, ht_lt := by dsimp only [stF]; rw [hN]; exact ht_lt,
        hN_bd := by dsimp only [stF]; rw [hN]; exact hN_bd,
        hmem_bd := hinvF.hmem_bd,
        hread := by rw [show stF.numBlocks = N_new from hN]; exact hreadF,
        hbv_win := by dsimp only [stF]; rw [hN]; exact hbv_win,
        hbv01_birth := hbv01_birth, hbv10_wf := hbv10_wf,
        hchain_ver := ⟨bounds', hvd1_rep, hb'_len, by dsimp only [stF]; omega,
          fun v hv => by
            have hv0 : v < bounds.length := by omega
            have := hbleN v hv0
            dsimp only [stF]; rw [hN]; simpa [bounds'] using this,
          fun v₁ v₂ h1 h2 => by
            simpa [bounds'] using hbmono v₁ v₂ h1 (by omega)⟩,
        hchain_inv := ⟨by simpa using hinvF.hnd_all, fun id => by simpa using hinvF.hdom id,
          hinvF.hfree_nd, fun id hid => by simpa using hinvF.hfree_disj id hid,
          fun id hid => hinvF.hact_lt id (by simpa using hid),
          by simpa using hinvF.hnext_eq, hinvF.hnext_bd, hinvF.hver_hi, hinvF.hcnt_hi,
          fun u hu => by have h0 := hinvF.hver_sgs u hu; simpa using h0,
          hinvF.hcur_cnt, hinvF.hcur_full, hinvF.hlatest⟩,
        hchain_wf := by dsimp only [stF]; rw [hN]; exact hinvF.hwf }
    have htot_ch : sgTotalChains stF = sgTotalChains st := by
      simp only [sgTotalChains_eq, oldChains_eq]; rw [hcur_eq]; congr 1
      have hsub : st.vCur = (2 * w - 1) + 1 := by omega
      change (Finset.range (2 * w - 1)).sum (fun u => sgListChains sgMap' (st.verSgs u)) =
        (Finset.range st.vCur).sum (fun u => sgListChains st.sgMap (st.verSgs u))
      rw [hsub, Finset.sum_range_succ, hvs_top, sgListChains_nil, Nat.add_zero]
      exact Finset.sum_congr rfl fun u hu => hsg_list_old u (Finset.mem_range.mp hu)
    have hmiss_eq : sgMissingSlots stF = sgMissingSlots st := by
      simp only [sgMissingSlots_eq]; dsimp only [stF]; rw [hcf_empty]
      simp only [sgListMissing_nil, Nat.add_zero]
      have hsub : st.vCur = (2 * w - 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, hvs_top, sgListMissing_nil, Nat.add_zero]
      exact Finset.sum_congr rfl fun u hu => hmiss_old u (Finset.mem_range.mp hu)
    have hgold_le : sgGoldNum stF ≤ sgGoldNum st := by
      simp only [sgGoldNum_eq]; rw [hcur_eq]
      have hsub : st.vCur = (2 * w - 1) + 1 := by omega
      have hsum_eq : (Finset.range (2 * w - 1)).sum
            (fun u => u * sgListChains sgMap' (st.verSgs u)) =
          (Finset.range st.vCur).sum (fun u => u * sgListChains st.sgMap (st.verSgs u)) := by
        rw [hsub, Finset.sum_range_succ, hvs_top, sgListChains_nil, Nat.mul_zero, Nat.add_zero]
        exact Finset.sum_congr rfl fun u hu => by rw [hsg_list_old u (Finset.mem_range.mp hu)]
      change (Finset.range (2 * w - 1)).sum (fun u => u * sgListChains sgMap' (st.verSgs u)) +
          (2 * w - 1) * curChains st ≤ _
      rw [hsum_eq]
      have hmul_le : (2 * w - 1) * curChains st ≤ st.vCur * curChains st :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hgold_div_le : (6 * sgGoldNum stF) / w ≤ (6 * sgGoldNum st) / w :=
      Nat.div_le_div_right (by omega)
    refine ⟨hcoreF, le_of_eq hold_sgs_eq, ?_, hcur_eq, rfl, ?_⟩
    · simp only [sgTotalCount_eq]
      change oldSubgroups stF + st.curFull.length + (if st.latestSg.isSome then 1 else 0) ≤
        oldSubgroups st + st.curFull.length + (if st.latestSg.isSome then 1 else 0)
      omega
    · change cRem + 2 + dynBlockPot w stF ≤ 100 + dynBlockPot w st
      simp only [dynBlockPot_eq]
      rw [htot_ch, hmiss_eq]
      have hbv10_eq : activeBv10Count stF = activeBv10Count st := rfl
      rw [hbv10_eq, show stF.vCur = 2 * w - 1 from rfl, show stF.verDict = vd1 from rfl]
      omega
  · simp only [htop0, ↓reduceIte]
    have hold_tot_lt : suffixSum st.verChainCnt (2 * w) 0 < 2 ^ w := by
      have hsum_eq : suffixSum st.verChainCnt (2 * w) 0 = oldChains st := by
        simp only [suffixSum_eq, oldChains_eq]
        simp only [Nat.sub_zero, Nat.zero_add, hvc]
        refine Finset.sum_congr rfl fun u hu => ?_
        have h0 := (hinv.hver_sgs u (by rw [hvc]; exact Finset.mem_range.mp hu)).1
        simpa using h0
      have hle_t := oldChains_le_threshold hinv
      have hb_ge1 : 1 ≤ dynBlockLayout.b := by decide
      have hN_lt : N_new < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb_ge1) hN_bd
      omega
    have hcut := findPurifyCut_spec (by omega : 2 ≤ w) st.verChainCnt (by omega) hold_tot_lt
    set v' := findPurifyCut st.verChainCnt (2 * w) (2 * w - 2)
    have hv'_le2w : v' ≤ 2 * w - 2 := hcut.1
    have hv'_cut : st.verChainCnt v' ≤ 2 * suffixSum st.verChainCnt (2 * w) (v' + 1) := hcut.2
    -- Run `purifyVersions v' v' (2 * w - v') st none` in two parts: first `v = v'`, then `v' + 1..`
    have hrem_split : 2 * w - v' = (2 * w - (v' + 1)) + 1 := by omega
    have hpur_all := purifyVersions_spec (v' := v') (v := v') (rem := 2 * w - v')
      (h := { hinv with hextra := fun _ h => by simp at h }) hinit_bd le_rfl (by omega)
      (fun _ => rfl)
    -- Also get `PurLiveWf` cleanly by splitting the first step `v = v'`!
    have hnd_v' : (st.verSgs v').Nodup := verSgs_nodup hinv (by rw [hvc]; omega)
    have hstep0 := purifySgList_spec (v := v') (v' := v') (bound := st.verDict.minbound v')
      (sgs := st.verSgs v') (dstOpt := none)
      ({ hinv with hextra := fun _ h => by simp at h }) hinit_bd (by rw [hvc]; omega) le_rfl
      rfl hnd_v' (fun _ hm => hm)
    set p0 := purifySgList v' v' (st.verDict.minbound v') (st.verSgs v') st none
    have hpl0 : PurLiveWf w p0.1 N_new v' := by
      refine purLiveWf_of_sgStoreInv_clean hstep0.hinv fun id1 e1 s1 bu1 hsg1 hev1 hv1 => ?_
      obtain ⟨id0, e0, s0, hsg0, _, _, hbd0, hver0⟩ := hstep0.hchain_bwd id1 e1 s1 bu1 hsg1 hv1
      have hmem0 : id0 ∈ st.verSgs v' := by
        by_contra hnm
        simp only [hnm, ↓reduceIte] at hver0
        have he0_ver : e0.ver = v' := hver0.symm.trans hev1
        have hdom := (hinv.hdom id0).mpr (by simp [hsg0])
        simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hcf_empty,
          List.not_mem_nil, false_or] at hdom
        rcases hdom with ⟨u, hu, hmu⟩ | hlat
        · obtain ⟨e', he', _, hv', _⟩ := (hinv.hver_sgs u hu).2 id0 hmu
          rw [hsg0] at he'; cases he'; rw [← hv', he0_ver] at hmu; exact hnm hmu
        · obtain ⟨e', he', _, hv', _, _⟩ := hinv.hlatest id0 hlat
          rw [hsg0] at he'; cases he'; omega
      simp only [isChainLive_eq]; rw [hstep0.hvc, hstep0.hvd]
      simp only [show v' ≠ st.vCur by omega, ↓reduceIte, decide_eq_true_eq]
      exact hbd0 hmem0
    have htail := purifyVersions_spec (v' := v') (v := v' + 1) (rem := 2 * w - (v' + 1))
      hstep0.hinv (by rw [hstep0.hinit]; exact hinit_bd) (by omega)
      (by rw [hstep0.hvc]; omega) (fun heq => by omega)
    set p1 := purifyVersions v' v' (2 * w - v') st none
    set st1 := p1.1
    set dstOpt1 := p1.2.1
    set cPur := p1.2.2
    have hp1_eq : p1.1 = (purifyVersions v' (v' + 1) (2 * w - (v' + 1)) p0.1 p0.2.1).1 := by
      dsimp only [p1]; rw [hrem_split]; rfl
    have hpl1 : PurLiveWf w st1 N_new v' := by
      rw [show st1 = (purifyVersions v' (v' + 1) (2 * w - (v' + 1)) p0.1 p0.2.1).1 from hp1_eq]
      exact htail.hpl_wf hpl0
    -- Step 2: attach `dstOpt1` into `verSgs v'` to form `st2` (`SgStoreInv w st2 N_new none 0`).
    set st2 : DynBlockState w :=
      match dstOpt1 with
      | none => st1
      | some did => { st1 with verSgs := Function.update st1.verSgs v' (did :: st1.verSgs v') }
    have hst2_inv : SgStoreInv w st2 N_new none 0 ∧
        st2.mem = st1.mem ∧ st2.fullInit = st.fullInit ∧ st2.numBlocks = N_new ∧
        st2.threshold = st.threshold ∧ st2.initVal = st.initVal ∧ st2.useChain = st.useChain ∧
        st2.bvBase = st.bvBase ∧ st2.bvEnd = st.bvEnd ∧ st2.bv01 = st.bv01 ∧ st2.bv10 = st.bv10 ∧
        st2.verDict = st.verDict ∧ st2.vCur = 2 * w ∧ st2.sgMap = st1.sgMap ∧
        st2.curFull = [] ∧ st2.latestSg = st.latestSg ∧
        (∀ u, v' < u → u < 2 * w → st2.verSgs u = []) ∧
        (∀ u, v' < u → u < 2 * w → st2.verChainCnt u = 0) ∧
        oldSubgroups st2 = oldSubgroups st1 + dstOpt1.toList.length ∧
        sgTotalChains st2 = effChains st1 dstOpt1 ∧
        sgMissingSlots st2 = effMissing st1 dstOpt1 ∧
        sgGoldNum st2 = effGoldNum st1 v' dstOpt1 := by
      have hv_empty1 : ∀ u, v' < u → u < 2 * w → st1.verSgs u = [] := fun u hu1 hu2 =>
        hpur_all.hvs_empty u (by omega) (by omega) (by omega)
      have hv_cnt0 : ∀ u, v' < u → u < 2 * w → st1.verChainCnt u = 0 := fun u hu1 hu2 => by
        have hc := (hpur_all.hinv.hver_sgs u (by rw [hpur_all.hvc]; omega)).1
        rw [hv_empty1 u hu1 hu2, sgListChains_nil] at hc
        simp only [show u ≠ v' by omega, and_false, ↓reduceIte, Nat.add_zero] at hc
        exact hc
      cases hdo1 : dstOpt1 with
      | none =>
        have hst2_e : st2 = st1 := by simp [st2, hdo1]
        rw [hst2_e]
        have hdo1' : p1.2.1 = none := hdo1
        have hinv1 := hpur_all.hinv; rw [hdo1'] at hinv1
        refine ⟨{ hinv1 with
            hver_sgs := fun u hu => by
              have h0 := hinv1.hver_sgs u hu
              simpa [extraSgChains_eq] using h0,
            hextra := fun _ h => by simp at h },
          rfl, hpur_all.hfull, hpur_all.hN.trans hN, hpur_all.ht, hpur_all.hinit, hpur_all.huc,
          hpur_all.hbb, hpur_all.hbe, hpur_all.hbv01, hpur_all.hbv10, hpur_all.hvd,
          hpur_all.hvc.trans hvc, rfl, hpur_all.hcf.trans hcf_empty, hpur_all.hlat,
          hv_empty1, hv_cnt0, by simp, by simp [effChains_eq, extraSgChains_eq],
          by simp [effMissing_eq, extraSgMissing_eq], by simp [effGoldNum_eq, extraSgChains_eq]⟩
      | some did =>
        have hst2_e : st2 =
            { st1 with verSgs := Function.update st1.verSgs v' (did :: st1.verSgs v') } := by
          simp [st2, hdo1]
        have hdo1' : p1.2.1 = some did := hdo1
        have hinv1 := hpur_all.hinv; rw [hdo1'] at hinv1
        obtain ⟨_, de, hde, hde_inv, hde_ver, hde_pos, _⟩ := hinv1.hextra did rfl
        have hdid_nact : did ∉ allActiveSgIds st1 := fun hm =>
          (List.nodup_append.mp hinv1.hnd_all).2.2 did hm did (by simp) rfl
        have hmem_all2 : ∀ id, id ∈ allActiveSgIds st2 ↔
            id ∈ allActiveSgIds st1 ++ (some did).toList := by
          intro id
          simp only [List.mem_append, Option.toList_some, List.mem_singleton,
            mem_allActiveSgIds_iff, hst2_e]
          constructor
          · rintro (⟨u, hu, hmu⟩ | hcf | hlat)
            · by_cases huv : u = v'
              · subst u; rw [Function.update_self, List.mem_cons] at hmu
                rcases hmu with rfl | hmu
                · exact Or.inr rfl
                · exact Or.inl (Or.inl ⟨v', hu, hmu⟩)
              · rw [Function.update_of_ne huv] at hmu; exact Or.inl (Or.inl ⟨u, hu, hmu⟩)
            · exact Or.inl (Or.inr (Or.inl hcf))
            · exact Or.inl (Or.inr (Or.inr hlat))
          · rintro ((⟨u, hu, hmu⟩ | hcf | hlat) | rfl)
            · left; refine ⟨u, hu, ?_⟩
              by_cases huv : u = v'
              · subst u; rw [Function.update_self]; exact List.mem_cons_of_mem _ hmu
              · rw [Function.update_of_ne huv]; exact hmu
            · exact Or.inr (Or.inl hcf)
            · exact Or.inr (Or.inr hlat)
            · left; exact ⟨v', by rw [hpur_all.hvc]; omega, by rw [Function.update_self]; simp⟩
        have hnd2 : (allActiveSgIds st2).Nodup := by
          have hnd1 := (List.nodup_append.mp hinv1.hnd_all).1
          simp only [allActiveSgIds_eq] at hnd1 ⊢; rw [hst2_e]; dsimp only
          have h1 := List.nodup_append.mp hnd1
          have h2 := List.nodup_append.mp h1.1
          have hdid_nfm : did ∉ (List.range st1.vCur).flatMap st1.verSgs := fun hm =>
            hdid_nact (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm))))
          have hdid_ncf : did ∉ st1.curFull := fun hm =>
            hdid_nact (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm))))
          have hdid_nlat : did ∉ st1.latestSg.toList := fun hm =>
            hdid_nact (List.mem_append.mpr (Or.inr hm))
          have hfm_nd := nodup_flatMap_cons_update (v' := v')
            (by rw [hpur_all.hvc, hvc]; omega) h2.1 hdid_nfm
          have hfm_sub : ∀ x, x ∈ (List.range st1.vCur).flatMap
              (Function.update st1.verSgs v' (did :: st1.verSgs v')) →
              x ∈ (List.range st1.vCur).flatMap st1.verSgs ∨ x = did := fun x hx => by
            obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hx
            by_cases huv : u = v'
            · subst u; rw [Function.update_self, List.mem_cons] at hmu
              rcases hmu with rfl | hmu
              · exact Or.inr rfl
              · exact Or.inl (List.mem_flatMap.mpr ⟨v', hu, hmu⟩)
            · rw [Function.update_of_ne huv] at hmu
              exact Or.inl (List.mem_flatMap.mpr ⟨u, hu, hmu⟩)
          refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hfm_nd, h2.2.1, ?_⟩, h1.2.1, ?_⟩
          · intro a ha b hb heq; subst heq
            rcases hfm_sub a ha with ha0 | rfl
            · exact h2.2.2 a ha0 a hb rfl
            · exact hdid_ncf hb
          · intro a ha b hb heq; subst heq
            rcases List.mem_append.mp ha with ha1 | ha2
            · rcases hfm_sub a ha1 with ha0 | rfl
              · exact h1.2.2 a (List.mem_append.mpr (Or.inl ha0)) a hb rfl
              · exact hdid_nlat hb
            · exact h1.2.2 a (List.mem_append.mpr (Or.inr ha2)) a hb rfl
        have hv'_mem : v' ∈ Finset.range st1.vCur :=
          Finset.mem_range.mpr (by rw [hpur_all.hvc]; omega)
        have hold_sg2 : oldSubgroups st2 = oldSubgroups st1 + 1 := by
          simp only [oldSubgroups_eq]; rw [hst2_e]; dsimp only
          rw [← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem,
            Function.update_self, List.length_cons]
          have hr : ((Finset.range st1.vCur).erase v').sum
              (fun u => (Function.update st1.verSgs v' (did :: st1.verSgs v') u).length) =
              ((Finset.range st1.vCur).erase v').sum (fun u => (st1.verSgs u).length) :=
            Finset.sum_congr rfl fun u hu => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
          rw [hr]; omega
        have hold_ch2 : oldChains st2 = oldChains st1 + de.idx.size := by
          simp only [oldChains_eq]; rw [hst2_e]; dsimp only
          rw [← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem,
            Function.update_self, sgListChains_cons, hde]
          have hr : ((Finset.range st1.vCur).erase v').sum
              (fun u => sgListChains st1.sgMap
                (Function.update st1.verSgs v' (did :: st1.verSgs v') u)) =
              ((Finset.range st1.vCur).erase v').sum
                (fun u => sgListChains st1.sgMap (st1.verSgs u)) :=
            Finset.sum_congr rfl fun u hu => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
          rw [hr]; dsimp only; omega
        have hmiss2 : sgMissingSlots st2 = sgMissingSlots st1 + (w - de.idx.size) := by
          simp only [sgMissingSlots_eq]; rw [hst2_e]; dsimp only
          rw [← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem,
            Function.update_self, sgListMissing_cons, hde]
          have hr : ((Finset.range st1.vCur).erase v').sum
              (fun u => sgListMissing st1.sgMap
                (Function.update st1.verSgs v' (did :: st1.verSgs v') u)) =
              ((Finset.range st1.vCur).erase v').sum
                (fun u => sgListMissing st1.sgMap (st1.verSgs u)) :=
            Finset.sum_congr rfl fun u hu => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
          rw [hr]; dsimp only; omega
        have hgold2 : sgGoldNum st2 = sgGoldNum st1 + v' * de.idx.size := by
          simp only [sgGoldNum_eq]; rw [hst2_e]; dsimp only
          have hce : curChains { st1 with
              verSgs := Function.update st1.verSgs v' (did :: st1.verSgs v') } =
              curChains st1 := rfl
          rw [hce, ← Finset.add_sum_erase _ _ hv'_mem, ← Finset.add_sum_erase _ _ hv'_mem,
            Function.update_self, sgListChains_cons, hde]
          have hr : ((Finset.range st1.vCur).erase v').sum
              (fun u => u * sgListChains st1.sgMap
                (Function.update st1.verSgs v' (did :: st1.verSgs v') u)) =
              ((Finset.range st1.vCur).erase v').sum
                (fun u => u * sgListChains st1.sgMap (st1.verSgs u)) :=
            Finset.sum_congr rfl fun u hu => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
          rw [hr]
          have hmul : v' * (de.idx.size + sgListChains st1.sgMap (st1.verSgs v')) =
              v' * de.idx.size + v' * sgListChains st1.sgMap (st1.verSgs v') := by ring
          rw [hmul]; omega
        have hinv2 : SgStoreInv w st2 N_new none 0 :=
          { huc := by rw [hst2_e]; exact hinv1.huc,
            hfull := by rw [hst2_e]; exact hinv1.hfull,
            ht_le := by rw [hst2_e]; exact hinv1.ht_le,
            hw13 := hw13, hmax_bd := hinv1.hmax_bd,
            hmem_bd := by rw [hst2_e]; exact hinv1.hmem_bd,
            hbv_base := by rw [hst2_e]; exact hinv1.hbv_base,
            hbv_end := by rw [hst2_e]; exact hinv1.hbv_end,
            hvd := by rw [hst2_e]; exact hinv1.hvd,
            hnd_all := by simpa using hnd2,
            hdom := fun id => by
              rw [Option.toList_none, List.append_nil, hmem_all2 id, hinv1.hdom id, hst2_e],
            hfree_nd := by rw [hst2_e]; exact hinv1.hfree_nd,
            hfree_disj := fun id hid => by
              simp only [Option.toList_none, List.append_nil, hmem_all2 id]
              rw [hst2_e] at hid ⊢; exact hinv1.hfree_disj id hid,
            hact_lt := fun id hid => by
              simp only [Option.toList_none, List.append_nil, hmem_all2 id] at hid
              rw [hst2_e]; exact hinv1.hact_lt id hid,
            hnext_eq := by
              have htot_eq : sgTotalCount st2 = sgTotalCount st1 + 1 := by
                change oldSubgroups st2 + st2.curFull.length +
                    (if st2.latestSg.isSome then 1 else 0) =
                  oldSubgroups st1 + st1.curFull.length +
                    (if st1.latestSg.isSome then 1 else 0) + 1
                have : st2.curFull = st1.curFull ∧ st2.latestSg = st1.latestSg := by
                  rw [hst2_e]; exact ⟨rfl, rfl⟩
                rw [this.1, this.2, hold_sg2]; omega
              have h0 := hinv1.hnext_eq
              simp only [Option.toList_some, List.length_singleton] at h0
              simp only [Option.toList_none, List.length_nil, Nat.add_zero]
              rw [htot_eq, hst2_e]; dsimp only; omega,
            hnext_bd := by rw [hst2_e]; exact hinv1.hnext_bd,
            hver_hi := fun u hu => by
              rw [hst2_e] at hu ⊢; dsimp only at hu ⊢
              rw [Function.update_of_ne (by rw [hpur_all.hvc] at hu; omega)]
              exact hinv1.hver_hi u hu,
            hcnt_hi := by rw [hst2_e]; exact hinv1.hcnt_hi,
            hver_sgs := fun u hu => by
              rw [hst2_e] at hu ⊢; dsimp only at hu ⊢
              obtain ⟨hcnt1, hmem1⟩ := hinv1.hver_sgs u hu
              simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte,
                Nat.add_zero]
              by_cases huv : u = v'
              · subst u; rw [Function.update_self]
                simp only [Option.isSome_some, and_self, ↓reduceIte, extraSgChains_eq, hde] at hcnt1
                refine ⟨by dsimp only [st1]; rw [sgListChains_cons, hde]; dsimp only; omega,
                  fun id hid => ?_⟩
                rcases List.mem_cons.mp hid with rfl | hid
                · exact ⟨de, hde, hde_inv, hde_ver, hde_pos⟩
                · exact hmem1 id hid
              · rw [Function.update_of_ne huv]
                simp only [huv, and_false, ↓reduceIte, Nat.add_zero] at hcnt1
                exact ⟨hcnt1, hmem1⟩,
            hcur_cnt := by rw [hst2_e]; exact hinv1.hcur_cnt,
            hcur_full := by rw [hst2_e]; exact hinv1.hcur_full,
            hlatest := by rw [hst2_e]; exact hinv1.hlatest,
            hextra := fun _ h => by simp at h,
            hwf := by rw [hst2_e]; exact hinv1.hwf }
        refine ⟨hinv2, by rw [hst2_e], by rw [hst2_e]; exact hpur_all.hfull,
          by rw [hst2_e]; exact hpur_all.hN.trans hN, by rw [hst2_e]; exact hpur_all.ht,
          by rw [hst2_e]; exact hpur_all.hinit, by rw [hst2_e]; exact hpur_all.huc,
          by rw [hst2_e]; exact hpur_all.hbb, by rw [hst2_e]; exact hpur_all.hbe,
          by rw [hst2_e]; exact hpur_all.hbv01, by rw [hst2_e]; exact hpur_all.hbv10,
          by rw [hst2_e]; exact hpur_all.hvd, by rw [hst2_e]; exact hpur_all.hvc.trans hvc,
          by rw [hst2_e], by rw [hst2_e]; exact hpur_all.hcf.trans hcf_empty,
          by rw [hst2_e]; exact hpur_all.hlat,
          fun u hu1 hu2 => by
            rw [hst2_e]; dsimp only
            rw [Function.update_of_ne (by omega)]; exact hv_empty1 u hu1 hu2,
          fun u hu1 hu2 => by rw [hst2_e]; exact hv_cnt0 u hu1 hu2,
          by simp [hold_sg2],
          by simp only [effChains_eq, sgTotalChains_eq]
             have hxc : extraSgChains st1.sgMap (some did) = de.idx.size := by
               simp [extraSgChains_eq, show st1.sgMap did = some de from hde]
             have : curChains st2 = curChains st1 := by rw [hst2_e]; rfl
             rw [this, hold_ch2, hxc]; omega,
          by simp only [effMissing_eq]
             have hxm : extraSgMissing st1.sgMap (some did) = w - de.idx.size := by
               simp [extraSgMissing_eq, show st1.sgMap did = some de from hde]
             rw [hmiss2, hxm],
          by simp only [effGoldNum_eq]
             have hxc : extraSgChains st1.sgMap (some did) = de.idx.size := by
               simp [extraSgChains_eq, show st1.sgMap did = some de from hde]
             rw [hgold2, hxc]⟩
    obtain ⟨hinv2, hmem2, hf2, hN2, ht2, hi2, hu2, hbb2, hbe2, h01_2, h10_2, hvd2, hvc2, hsg2_eq,
      hcf2, hlat2, hv_empty2, hv_cnt0_2, hold2_eq, htot2_eq, hmiss2_eq, hgold2_eq⟩ := hst2_inv
    -- Step 3: update `M` (remove `2 * w - v'`, add `N_new`) and set `vCur := v' + 1`.
    have hrem_val : verDictValid (3 * w) bounds (.remove (2 * w - v')) := by
      simp only [verDictValid_remove, hblen]; omega
    have hvd_r1 := verDictStep_rep 3 w hw0 (hvd2.symm ▸ hvd_rep) (.remove (2 * w - v')) hrem_val
    have hvd_a1 := verDictStep_amortized 3 w hw0 (hvd2.symm ▸ hvd_rep)
      (.remove (2 * w - v')) hrem_val
    set vd1 := (verDictStep 3 w st2.verDict (.remove (2 * w - v'))).1
    set cRem := (verDictStep 3 w st2.verDict (.remove (2 * w - v'))).2.2
    have htake_eq : (verDictStepFn bounds (.remove (2 * w - v'))).1 = bounds.take v' := by
      simp only [verDictStepFn_remove, hblen, show 2 * w - (2 * w - v') = v' by omega]
    have hvd1_rep : VerDictRep 3 w (bounds.take v') vd1 := htake_eq ▸ hvd_r1.1
    have hadd_val : verDictValid (3 * w) (bounds.take v') (.add N_new) := by
      simp only [verDictValid_add, List.length_take, hblen]; omega
    have hvd_r2 := verDictStep_rep 3 w hw0 hvd1_rep (.add N_new) hadd_val
    have hvd_a2 := verDictStep_amortized 3 w hw0 hvd1_rep (.add N_new) hadd_val
    set vd2 := (verDictStep 3 w vd1 (.add N_new)).1
    set cAdd := (verDictStep 3 w vd1 (.add N_new)).2.2
    set bounds' := bounds.take v' ++ [N_new]
    have hmap_take : (bounds.take v').map (min · N_new) = bounds.take v' := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      simp only [List.getElem_map]
      have hlen_t : (bounds.take v').length = v' := by simp [hblen]; omega
      have hlt : j < bounds.length := by omega
      have heq : (bounds.take v')[j]'hj2 = bounds[j]'hlt := List.getElem_take
      rw [heq]; exact Nat.min_eq_left (hbleN j hlt)
    have hvd2_rep : VerDictRep 3 w bounds' vd2 := by
      have h := hvd_r2.1
      simp only [verDictStepFn_add, hmap_take] at h
      exact h
    have hb'_len : bounds'.length = v' + 1 := by simp [bounds', hblen]; omega
    have hmin_lt : ∀ u < v', vd2.minbound u = st.verDict.minbound u := fun u hu => by
      have h1 : vd2.minbound u = bounds'[u]'(by omega) :=
        verDictRep_minbound_eq hw0 hvd2_rep (by omega)
      have h2 : st.verDict.minbound u = bounds[u]'(by omega) :=
        verDictRep_minbound_eq hw0 hvd_rep (by omega)
      have hl1 : u < (bounds.take v').length := by simp [hblen]; omega
      rw [h1, h2]
      simp only [bounds', List.getElem_append_left hl1, List.getElem_take]
    have hmin_v' : vd2.minbound v' = N_new := by
      have h1 : vd2.minbound v' = bounds'[v']'(by omega) :=
        verDictRep_minbound_eq hw0 hvd2_rep (by omega)
      have hl1 : (bounds.take v').length = v' := by simp [hblen]; omega
      rw [h1]
      simp [bounds', List.getElem_append_right (le_of_eq hl1), hl1]
    set pL :=
      match st2.latestSg with
      | none => (st2.sgMap, 0)
      | some lid =>
        match st2.sgMap lid with
        | none => (st2.sgMap, 0)
        | some le =>
          (Function.update st2.sgMap lid (some { le with ver := v' + 1 }), le.idx.size)
    set sgMap' := pL.1
    set latestSz := pL.2
    set verCnt' := Function.update (Function.update st2.verChainCnt (2 * w) 0) (v' + 1) latestSz
    set stF : DynBlockState w :=
      { st2 with verDict := vd2, vCur := v' + 1, sgMap := sgMap', verChainCnt := verCnt' }
    have hlat2_not_old : ∀ lid, st2.latestSg = some lid →
        ∀ u < 2 * w, lid ∉ st2.verSgs u := fun lid hl u hu hmu => by
      obtain ⟨e1, he1, _, hv1, _, _⟩ := hinv2.hlatest lid hl
      obtain ⟨e2, he2, _, hv2, _⟩ := (hinv2.hver_sgs u (by rw [hvc2]; exact hu)).2 lid hmu
      rw [he1] at he2; cases he2; rw [hvc2] at hv1; omega
    have hpL_props :
        latestSz = curChains st2 ∧
        (∀ id, st2.latestSg ≠ some id → sgMap' id = st2.sgMap id) ∧
        (∀ lid le, st2.latestSg = some lid → st2.sgMap lid = some le →
          sgMap' lid = some { le with ver := v' + 1 } ∧ latestSz = le.idx.size) ∧
        (∀ id, (sgMap' id).isSome ↔ (st2.sgMap id).isSome) := by
      cases hl : st2.latestSg with
      | none =>
        refine ⟨by simp only [curChains_eq]; simp [hcf2, hl, latestSz, pL],
          fun _ _ => by simp [sgMap', pL, hl],
          fun _ _ h => by simp at h, fun _ => by simp [sgMap', pL, hl]⟩
      | some lid =>
        obtain ⟨le, hle, _, _, _, _⟩ := hinv2.hlatest lid hl
        have hcur : curChains st2 = le.idx.size := by
          simp only [curChains_eq]; simp [hcf2, hl, hle]
        have hsg_eq : sgMap' = Function.update st2.sgMap lid (some { le with ver := v' + 1 }) := by
          simp [sgMap', pL, hl, hle]
        have hsz_eq : latestSz = le.idx.size := by simp [latestSz, pL, hl, hle]
        refine ⟨hsz_eq.trans hcur.symm,
          fun id hid => by
            rw [hsg_eq]; exact Function.update_of_ne (fun heq => hid (by rw [heq])) _ _,
          fun lid' le' h1 h2 => by
            simp only [Option.some.injEq] at h1; subst lid'
            rw [hle] at h2; cases h2; exact ⟨by rw [hsg_eq]; simp, hsz_eq⟩,
          fun id => by
            rw [hsg_eq]
            by_cases hid : id = lid
            · subst id; simp [hle]
            · rw [Function.update_of_ne hid]⟩
    have hflat_eq : (List.range (v' + 1)).flatMap st2.verSgs =
        (List.range st2.vCur).flatMap st2.verSgs := by
      rw [hvc2]
      have hsplit : 2 * w = (v' + 1) + (2 * w - (v' + 1)) := by omega
      conv_rhs => rw [hsplit, List.range_add, List.flatMap_append]
      have hnil : ((List.range (2 * w - (v' + 1))).map (v' + 1 + ·)).flatMap st2.verSgs = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
        obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
        have hk_lt := List.mem_range.mp hk
        rw [hv_empty2 (v' + 1 + k) (by omega) (by omega)] at hmu; simp at hmu
      rw [hnil, List.append_nil]
    have hact_eq : allActiveSgIds stF = allActiveSgIds st2 := by
      simp only [allActiveSgIds_eq]; dsimp only [stF]; rw [hflat_eq]
    have hsum_range_eq : ∀ f : ℕ → ℕ, (∀ u, v' < u → u < 2 * w → f u = 0) →
        (Finset.range (v' + 1)).sum f = (Finset.range (2 * w)).sum f := fun f hf => by
      have hsplit : 2 * w = (v' + 1) + (2 * w - (v' + 1)) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      have hz : (Finset.range (2 * w - (v' + 1))).sum (fun k => f (v' + 1 + k)) = 0 :=
        Finset.sum_eq_zero fun k hk => hf _ (by omega) (by have := Finset.mem_range.mp hk; omega)
      simp [hz]
    have hold_sgsF : oldSubgroups stF = oldSubgroups st2 := by
      simp only [oldSubgroups_eq]; dsimp only [stF]; rw [hvc2]
      exact hsum_range_eq (fun u => (st2.verSgs u).length)
        (fun u hu1 hu2 => by rw [hv_empty2 u hu1 hu2]; rfl)
    have hsg_list_old : ∀ u < v' + 1,
        sgListChains sgMap' (st2.verSgs u) = sgListChains st2.sgMap (st2.verSgs u) := fun u hu =>
      sgListChains_congr fun id hid =>
        hpL_props.2.1 id fun hl => hlat2_not_old id hl u (by omega) hid
    have hmiss_old : ∀ u < v' + 1,
        sgListMissing sgMap' (st2.verSgs u) = sgListMissing st2.sgMap (st2.verSgs u) := fun u hu =>
      sgListMissing_congr fun id hid =>
        hpL_props.2.1 id fun hl => hlat2_not_old id hl u (by omega) hid
    have hcurF_eq : curChains stF = curChains st2 := by
      simp only [curChains_eq]; dsimp only [stF]; rw [hcf2]
      simp only [sgListChains_nil, Nat.zero_add]
      cases hl : st2.latestSg with
      | none => rfl
      | some lid =>
        obtain ⟨le, hle, _, _, _, _⟩ := hinv2.hlatest lid hl
        dsimp only; rw [(hpL_props.2.2.1 lid le hl hle).1, hle]
    have hcur2_eq : curChains st2 = curChains st := by
      simp only [curChains_eq]; rw [hcf2, hcf_empty, hlat2]
      simp only [sgListChains_nil, Nat.zero_add]
      cases hl : st.latestSg with
      | none => rfl
      | some lid =>
        obtain ⟨le, hle, _, hlev, hpos, _⟩ := hinv.hlatest lid hl
        obtain ⟨le2, hle2, _, hlev2, _, _⟩ := hinv2.hlatest lid (hlat2.trans hl)
        have hbij : ∀ s0 bu0, le.idx.vals s0 = some bu0 →
            ∃ s2, le2.idx.vals s2 = some bu0 ∧ le2.partner s2 = le.partner s0 := by
          intro s0 bu0 hv0
          obtain ⟨id1, e1, s1, hsg1, hv1, hp1, hver1⟩ :=
            hpur_all.hchain_fwd lid le s0 bu0 hle hv0 (fun hr => by omega)
          simp only [show ¬(v' ≤ le.ver ∧ le.ver < v' + (2 * w - v')) by omega, ↓reduceIte]
            at hver1
          have hsg2 : st2.sgMap id1 = some e1 := (congrFun hsg2_eq id1).trans hsg1
          have hid1 : id1 = lid := by
            have hdom := (hinv2.hdom id1).mpr (by simp [hsg2])
            simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hcf2,
              List.not_mem_nil, false_or, hlat2, hl, Option.some.injEq] at hdom
            rcases hdom with ⟨u, hu, hmu⟩ | rfl
            · obtain ⟨e', he', _, hv', _⟩ := (hinv2.hver_sgs u hu).2 id1 hmu
              rw [hsg2] at he'; cases he'; rw [hvc2] at hu; omega
            · rfl
          subst id1; rw [hle2] at hsg2; cases hsg2; exact ⟨s1, hv1, hp1⟩
        have hbij_bwd : ∀ s2 bu2, le2.idx.vals s2 = some bu2 →
            ∃ s0, le.idx.vals s0 = some bu2 ∧ le2.partner s2 = le.partner s0 := by
          intro s2 bu2 hv2
          obtain ⟨id0, e0, s0, hsg0, hv0, hp0, _, hver0⟩ :=
            hpur_all.hchain_bwd lid le2 s2 bu2 ((congrFun hsg2_eq.symm lid).trans hle2) hv2
          have he0_ver : e0.ver = 2 * w := by
            rw [hlev2, hvc2] at hver0
            split_ifs at hver0 with hr
            · omega
            · exact hver0.symm
          have hid0 : id0 = lid := by
            have hdom := (hinv.hdom id0).mpr (by simp [hsg0])
            simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hcf_empty,
              List.not_mem_nil, false_or, hl, Option.some.injEq] at hdom
            rcases hdom with ⟨u, hu, hmu⟩ | rfl
            · obtain ⟨e', he', _, hv', _⟩ := (hinv.hver_sgs u hu).2 id0 hmu
              rw [hsg0] at he'; cases he'; rw [hvc] at hu; omega
            · rfl
          subst id0; rw [hle] at hsg0; cases hsg0; exact ⟨s0, hv0, hp0⟩
        have hsz_eq : le2.idx.size = le.idx.size := by
          have he1_i : le.idx.Inv := by
            obtain ⟨e', he', h', _, _, _⟩ := hinv.hlatest lid hl
            rw [hle] at he'; cases he'; exact h'.1
          have he2_i : le2.idx.Inv := by
            obtain ⟨e', he', h', _, _, _⟩ := hinv2.hlatest lid (hlat2.trans hl)
            rw [hle2] at he'; cases he'; exact h'.1
          rw [DynamicSubgroup.size_eq_card he2_i, DynamicSubgroup.size_eq_card he1_i]
          have hle12 : (Finset.univ.filter fun s : Fin w => (le2.idx.vals s).isSome).card ≤
              (Finset.univ.filter fun s : Fin w => (le.idx.vals s).isSome).card := by
            refine Finset.card_le_card_of_injOn
              (f := fun s2 =>
                if h : (le2.idx.vals s2).isSome then
                  (hbij_bwd s2 ((le2.idx.vals s2).get h) (Option.some_get h).symm).choose
                else s2)
              (fun s2 hs2 => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs2 ⊢
                simp only [hs2, ↓reduceDIte]
                have hsp :=
                  (hbij_bwd s2 ((le2.idx.vals s2).get hs2) (Option.some_get hs2).symm).choose_spec
                rw [hsp.1]; rfl)
              (fun s2a ha s2b hb heq => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                simp only [ha, hb, ↓reduceDIte] at heq
                have hspa :=
                  (hbij_bwd s2a ((le2.idx.vals s2a).get ha) (Option.some_get ha).symm).choose_spec
                have hspb :=
                  (hbij_bwd s2b ((le2.idx.vals s2b).get hb) (Option.some_get hb).symm).choose_spec
                have hp_eq : le2.partner s2b = le2.partner s2a := by
                  rw [hspb.2, ← heq, ← hspa.2]
                exact ((hinv2.hwf lid le2 s2a ((le2.idx.vals s2a).get ha) hle2
                  (Option.some_get ha).symm).2.2.2.2.1 lid le2 s2b ((le2.idx.vals s2b).get hb) hle2
                  (Option.some_get hb).symm hp_eq).2.symm)
          have hle21 : (Finset.univ.filter fun s : Fin w => (le.idx.vals s).isSome).card ≤
              (Finset.univ.filter fun s : Fin w => (le2.idx.vals s).isSome).card := by
            refine Finset.card_le_card_of_injOn
              (f := fun s0 =>
                if h : (le.idx.vals s0).isSome then
                  (hbij s0 ((le.idx.vals s0).get h) (Option.some_get h).symm).choose
                else s0)
              (fun s0 hs0 => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs0 ⊢
                simp only [hs0, ↓reduceDIte]
                have hsp :=
                  (hbij s0 ((le.idx.vals s0).get hs0) (Option.some_get hs0).symm).choose_spec
                rw [hsp.1]; rfl)
              (fun s0a ha s0b hb heq => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                simp only [ha, hb, ↓reduceDIte] at heq
                have hspa :=
                  (hbij s0a ((le.idx.vals s0a).get ha) (Option.some_get ha).symm).choose_spec
                have hspb :=
                  (hbij s0b ((le.idx.vals s0b).get hb) (Option.some_get hb).symm).choose_spec
                have hp_eq : le.partner s0b = le.partner s0a := by
                  rw [← hspb.2, ← heq, hspa.2]
                exact ((hinv.hwf lid le s0a ((le.idx.vals s0a).get ha) hle
                  (Option.some_get ha).symm).2.2.2.2.1 lid le s0b ((le.idx.vals s0b).get hb) hle
                  (Option.some_get hb).symm hp_eq).2.symm)
          omega
        dsimp only; rw [hle2, hle]; exact hsz_eq
    -- Key equivalence: on every stored chain in `stF`, `isChainLive stF e1.ver bu` coincides with
    -- `purLive st1 v' e2.ver bu`!
    have hlive_pur : ∀ id e2 eF s bu, st2.sgMap id = some e2 → stF.sgMap id = some eF →
        eF.idx.vals s = some bu →
        eF.idx = e2.idx ∧ eF.partner = e2.partner ∧
        isChainLive stF eF.ver bu = purLive st1 v' e2.ver bu := by
      intro id e2 eF s bu hsg2 hsgF hvF
      by_cases hl : st2.latestSg = some id
      · obtain ⟨h1, _⟩ := hpL_props.2.2.1 id e2 hl hsg2
        dsimp only [stF] at hsgF; rw [h1] at hsgF; cases hsgF
        obtain ⟨e', he', _, hv', _, _⟩ := hinv2.hlatest id hl
        rw [hsg2] at he'; cases he'
        refine ⟨rfl, rfl, ?_⟩
        rw [purLive_of_ne st1 (show e2.ver ≠ v' by rw [hv', hvc2]; omega)]
        simp only [isChainLive_eq]; dsimp only [stF]
        simp only [show e2.ver = st1.vCur by rw [hv', hvc2, hpur_all.hvc, hvc], ↓reduceIte]
      · have heq := hpL_props.2.1 id hl
        dsimp only [stF] at hsgF; rw [heq, hsg2] at hsgF; cases hsgF
        have hdom := (hinv2.hdom id).mpr (by simp [hsg2])
        simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hcf2,
          List.not_mem_nil, false_or] at hdom
        rcases hdom with ⟨u, hu, hmu⟩ | hlat
        · obtain ⟨e', he', _, hv', _⟩ := (hinv2.hver_sgs u hu).2 id hmu
          rw [hsg2] at he'; cases he'
          have hu_le : u ≤ v' := by
            by_contra hgt
            rw [hv_empty2 u (by omega) (by rw [hvc2] at hu; exact hu)] at hmu; simp at hmu
          refine ⟨rfl, rfl, ?_⟩
          by_cases huv' : u = v'
          · have he2v : e2.ver = v' := hv'.trans huv'
            -- In `st1`, `e2.ver = v'` implies `bu < st.verDict.minbound e0.ver ≤ N_new`.
            obtain ⟨id0, e0, s0, hsg0, _, _, hbd0, hver0⟩ :=
              hpur_all.hchain_bwd id e2 s bu ((congrFun hsg2_eq.symm id).trans hsg2) hvF
            have hbu_lt_N : bu < N_new := by
              by_cases hr : v' ≤ e0.ver ∧ e0.ver < v' + (2 * w - v')
              · have hlt := hbd0 hr
                have hle := hbleN e0.ver (by omega)
                have hmb : st.verDict.minbound e0.ver = bounds[e0.ver]'(by omega) :=
                  verDictRep_minbound_eq hw0 hvd_rep (by omega)
                rw [hmb] at hlt
                omega
              · simp only [hr, ↓reduceIte] at hver0; omega
            rw [he2v, purLive_self]; simp only [isChainLive_eq]; dsimp only [stF]
            simp only [show v' ≠ v' + 1 by omega, ↓reduceIte, hmin_v',
              decide_eq_true_eq]; exact hbu_lt_N
          · have hu_lt : u < v' := by omega
            rw [hv', purLive_of_ne st1 (show u ≠ v' by omega)]; simp only [isChainLive_eq]
            dsimp only [stF]
            simp only [show u ≠ v' + 1 by omega,
              show u ≠ st1.vCur by rw [hpur_all.hvc, hvc]; omega, ↓reduceIte,
              hmin_lt u hu_lt]
            dsimp only [st1]; rw [hpur_all.hvd]
        · exact absurd hlat hl
    have hinvF : SgStoreInv w stF N_new none 0 :=
      { huc := by dsimp only [stF]; exact hinv2.huc,
        hfull := by dsimp only [stF]; exact hinv2.hfull,
        ht_le := by dsimp only [stF]; exact hinv2.ht_le,
        hw13 := hw13, hmax_bd := hinv2.hmax_bd,
        hmem_bd := by dsimp only [stF]; exact hinv2.hmem_bd,
        hbv_base := by dsimp only [stF]; exact hinv2.hbv_base,
        hbv_end := by dsimp only [stF]; exact hinv2.hbv_end,
        hvd := ⟨bounds', hvd2_rep, hb'_len, by dsimp only [stF]; omega⟩,
        hnd_all := by rw [hact_eq]; exact hinv2.hnd_all,
        hdom := fun id => by rw [hact_eq, hinv2.hdom id]; exact (hpL_props.2.2.2 id).symm,
        hfree_nd := hinv2.hfree_nd,
        hfree_disj := fun id hid => by rw [hact_eq]; exact hinv2.hfree_disj id hid,
        hact_lt := fun id hid => by rw [hact_eq] at hid; exact hinv2.hact_lt id hid,
        hnext_eq := by
          have : sgTotalCount stF = sgTotalCount st2 := by
            simp only [sgTotalCount_eq]
            change oldSubgroups stF + st2.curFull.length + (if st2.latestSg.isSome then 1 else 0) =
              oldSubgroups st2 + st2.curFull.length + (if st2.latestSg.isSome then 1 else 0)
            rw [hold_sgsF]
          rw [this]; exact hinv2.hnext_eq,
        hnext_bd := hinv2.hnext_bd,
        hver_hi := fun u hu => by
          dsimp only [stF] at hu ⊢
          by_cases hu2 : u < 2 * w
          · exact hv_empty2 u (by omega) hu2
          · exact hinv2.hver_hi u (by rw [hvc2]; omega),
        hcnt_hi := fun u hu => by
          dsimp only [stF, verCnt'] at hu ⊢
          rw [Function.update_of_ne (by omega)]
          by_cases hu2 : u = 2 * w
          · rw [hu2, Function.update_self]
          · rw [Function.update_of_ne hu2]
            by_cases hlt : u < 2 * w
            · exact hv_cnt0_2 u (by omega) hlt
            · exact hinv2.hcnt_hi u (by rw [hvc2]; omega),
        hver_sgs := fun u hu => by
          dsimp only [stF, verCnt'] at hu ⊢
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsg_list_old u hu]
          constructor
          · have h0 := (hinv2.hver_sgs u (by rw [hvc2]; omega)).1
            simpa using h0
          · intro id hid
            rw [hpL_props.2.1 id fun hl => hlat2_not_old id hl u (by omega) hid]
            exact (hinv2.hver_sgs u (by rw [hvc2]; omega)).2 id hid,
        hcur_cnt := by
          change verCnt' (v' + 1) = curChains stF
          rw [hcurF_eq, ← hpL_props.1]; simp [verCnt'],
        hcur_full := fun id hid => by rw [hcf2] at hid; simp at hid,
        hlatest := fun lid hl => by
          obtain ⟨le, hle, hli, _, hpos, hlt⟩ := hinv2.hlatest lid hl
          exact ⟨{ le with ver := v' + 1 }, (hpL_props.2.2.1 lid le hl hle).1,
            hli, rfl, hpos, hlt⟩,
        hextra := fun _ h => by simp at h,
        hwf := fun id1 eF s1 bu1 hsgF hvF => by
          have hs2 : (st2.sgMap id1).isSome :=
            (hpL_props.2.2.2 id1).mp (by dsimp only [stF] at hsgF; simp [hsgF])
          cases hsg2 : st2.sgMap id1 with
          | none => rw [hsg2] at hs2; simp at hs2
          | some e2 =>
            obtain ⟨hi_eq, hp_eq, hlv_eq⟩ := hlive_pur id1 e2 eF s1 bu1 hsg2 hsgF hvF
            have hv2 : e2.idx.vals s1 = some bu1 := by rw [← hi_eq]; exact hvF
            have hw2 := hinv2.hwf id1 e2 s1 bu1 hsg2 hv2
            refine ⟨by rw [hp_eq]; exact hw2.1, by rw [hp_eq]; exact hw2.2.1,
              by rw [hp_eq]; exact hw2.2.2.1,
              fun Bu' h1 h2 h3 => by rw [hp_eq]; exact hw2.2.2.2.1 Bu' h1 h2 h3,
              fun id2 eF2 s2 bu2 hsgF2 hvF2 hp2 => ?_, fun hlvF => ?_⟩
            · have hs2' : (st2.sgMap id2).isSome :=
                (hpL_props.2.2.2 id2).mp (by dsimp only [stF] at hsgF2; simp [hsgF2])
              cases hsg2' : st2.sgMap id2 with
              | none => rw [hsg2'] at hs2'; simp at hs2'
              | some e2' =>
                obtain ⟨hi2, hp2', _⟩ := hlive_pur id2 e2' eF2 s2 bu2 hsg2' hsgF2 hvF2
                exact hw2.2.2.2.2.1 id2 e2' s2 bu2 hsg2' (by rw [← hi2]; exact hvF2)
                  (by rw [← hp2', ← hp_eq]; exact hp2)
            · rw [hlv_eq] at hlvF
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
                hpl1 id1 e2 s1 bu1 ((congrFun hsg2_eq.symm id1).trans hsg2) hv2 hlvF
              refine ⟨by dsimp only [stF]; rw [ht2, ← hpur_all.ht]; exact h1, h2,
                by dsimp only [stF]; rw [hp_eq, hmem2]; exact h3,
                by dsimp only [stF]; rw [hp_eq, hmem2]; exact h4,
                fun hb1 hb2 => by
                  dsimp only [stF] at hb1 hb2 ⊢
                  rw [hbb2, ← hpur_all.hbb] at hb1 ⊢
                  rw [hbe2, ← hpur_all.hbe] at hb2
                  rw [h01_2, ← hpur_all.hbv01, h10_2, ← hpur_all.hbv10]
                  exact h5 hb1 hb2,
                fun id2 eF2 s2 hsgF2 hvF2 hlvF2 => ?_⟩
              have hs2' : (st2.sgMap id2).isSome :=
                (hpL_props.2.2.2 id2).mp (by dsimp only [stF] at hsgF2; simp [hsgF2])
              cases hsg2' : st2.sgMap id2 with
              | none => rw [hsg2'] at hs2'; simp at hs2'
              | some e2' =>
                obtain ⟨hi2, _, hlv2'⟩ := hlive_pur id2 e2' eF2 s2 bu1 hsg2' hsgF2 hvF2
                rw [hlv2'] at hlvF2
                exact h6 id2 e2' s2 ((congrFun hsg2_eq.symm id2).trans hsg2')
                  (by rw [← hi2]; exact hvF2) hlvF2 }
    -- `PurMemRel st stF` (composing `st → st1` with unchanged-mem `st1 → stF`)!
    have hlw_1F : ∀ B', (lookupSgWritten stF B').isSome ↔ (lookupSgWritten st1 B').isSome := by
      intro B'; constructor <;> intro hs
      · cases hm : lookupSgWritten stF B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨idF, sF, eF, buF⟩
          obtain ⟨hsgF, hvF, hpF⟩ :=
            (sgStore_lookupSgWritten_some_iff hinvF B' idF sF eF buF).mp hm
          have hs2 : (st2.sgMap idF).isSome :=
            (hpL_props.2.2.2 idF).mp (by dsimp only [stF] at hsgF; simp [hsgF])
          cases hsg2 : st2.sgMap idF with
          | none => rw [hsg2] at hs2; simp at hs2
          | some e2 =>
            obtain ⟨hi, hp, _⟩ := hlive_pur idF e2 eF sF buF hsg2 hsgF hvF
            rw [(sgStore_lookupSgWritten_some_iff hpur_all.hinv B' idF sF e2 buF).mpr
              ⟨(congrFun hsg2_eq.symm idF).trans hsg2, by rw [← hi]; exact hvF,
                (congrFun hp sF).symm.trans hpF⟩]; simp
      · cases hm : lookupSgWritten st1 B' with
        | none => rw [hm] at hs; simp at hs
        | some val =>
          rcases val with ⟨id1, s1, e1, bu1⟩
          obtain ⟨hsg1, hv1, hp1⟩ :=
            (sgStore_lookupSgWritten_some_iff hpur_all.hinv B' id1 s1 e1 bu1).mp hm
          have hsg2 : st2.sgMap id1 = some e1 := (congrFun hsg2_eq id1).trans hsg1
          have hsF : (stF.sgMap id1).isSome := (hpL_props.2.2.2 id1).mpr (by simp [hsg2])
          cases hsgF : stF.sgMap id1 with
          | none => rw [hsgF] at hsF; simp at hsF
          | some eF =>
            obtain ⟨hi, hp, _⟩ := hlive_pur id1 e1 eF s1 bu1 hsg2 hsgF (by
              by_cases hl : st2.latestSg = some id1
              · obtain ⟨h1, _⟩ := hpL_props.2.2.1 id1 e1 hl hsg2
                dsimp only [stF] at hsgF; rw [h1] at hsgF; cases hsgF; exact hv1
              · have heq := hpL_props.2.1 id1 hl
                dsimp only [stF] at hsgF; rw [heq, hsg2] at hsgF; cases hsgF; exact hv1)
            rw [(sgStore_lookupSgWritten_some_iff hinvF B' id1 s1 eF bu1).mpr
              ⟨hsgF, by rw [hi]; exact hv1, (congrFun hp s1).trans hp1⟩]; simp
    have hrel_1F : PurMemRel st1 stF :=
      { ht := ht2.trans hpur_all.ht.symm, hinit := hi2.trans hpur_all.hinit.symm,
        hmem_ge := fun a _ => by dsimp only [stF]; rw [hmem2],
        hmem_none := fun a _ hn => ⟨fun _ => by dsimp only [stF]; rw [hmem2], fun hs1 => by
          have hsF := (hlw_1F _).mpr hs1; rw [hn] at hsF; simp at hsF⟩,
        hmem_some := fun B' hs => ⟨(hlw_1F B').mp hs, by dsimp only [stF]; rw [hmem2],
          fun _ _ _ _ _ => by dsimp only [stF]; rw [hmem2]⟩ }
    have hrelF : PurMemRel st stF := hpur_all.hmem.trans hrel_1F
    have hreadF : ∀ i < N_new * dynBlockLayout.b,
        (dynBlockRead stF i).1 = mb.val i := fun i hi => by
      have heq := purMemRel_read_eq (hN ▸ hinv) (hN2 ▸ hinvF) hrelF hbb2 hbe2 h01_2 h10_2
        hbv10_wf.1
        (fun id0 e0 s0 bu0 hsg0 hv0 hlv0 => by
          have hcond : (v' ≤ e0.ver ∧ e0.ver < v' + (2 * w - v')) →
              bu0 < st.verDict.minbound e0.ver := fun hr => by
            simp only [isChainLive_eq] at hlv0
            simp only [show e0.ver ≠ st.vCur by omega, ↓reduceIte, decide_eq_true_eq] at hlv0
            exact hlv0
          obtain ⟨id1, e1, s1, hsg1, hv1, hp1, hver1⟩ :=
            hpur_all.hchain_fwd id0 e0 s0 bu0 hsg0 hv0 hcond
          have hsg2 : st2.sgMap id1 = some e1 := (congrFun hsg2_eq id1).trans hsg1
          have hsF : (stF.sgMap id1).isSome := (hpL_props.2.2.2 id1).mpr (by simp [hsg2])
          cases hsgF : stF.sgMap id1 with
          | none => rw [hsgF] at hsF; simp at hsF
          | some eF =>
            have hvF : eF.idx.vals s1 = some bu0 := by
              by_cases hl : st2.latestSg = some id1
              · obtain ⟨h1, _⟩ := hpL_props.2.2.1 id1 e1 hl hsg2
                dsimp only [stF] at hsgF; rw [h1] at hsgF; cases hsgF; exact hv1
              · have heq := hpL_props.2.1 id1 hl
                dsimp only [stF] at hsgF; rw [heq, hsg2] at hsgF; cases hsgF; exact hv1
            obtain ⟨_, hpF, hlvF⟩ := hlive_pur id1 e1 eF s1 bu0 hsg2 hsgF hvF
            refine ⟨id1, eF, s1, hsgF, hvF, (congrFun hpF s1).trans hp1, ?_⟩
            rw [hlvF, hver1]
            by_cases hr : v' ≤ e0.ver ∧ e0.ver < v' + (2 * w - v')
            · simp [hr]
            · simp only [hr, ↓reduceIte]
              rw [purLive_of_ne st1 (show e0.ver ≠ v' by omega)]
              simp only [isChainLive_eq] at hlv0 ⊢; rw [hpur_all.hvc, hpur_all.hvd]; exact hlv0)
        (fun idF eF sF bu1 hsgF hvF hlvF => by
          have hs2 : (st2.sgMap idF).isSome :=
            (hpL_props.2.2.2 idF).mp (by dsimp only [stF] at hsgF; simp [hsgF])
          cases hsg2 : st2.sgMap idF with
          | none => rw [hsg2] at hs2; simp at hs2
          | some e2 =>
            obtain ⟨hiF, hpF, hlv_pur⟩ := hlive_pur idF e2 eF sF bu1 hsg2 hsgF hvF
            rw [hlv_pur] at hlvF
            have hv2 : e2.idx.vals sF = some bu1 := by rw [← hiF]; exact hvF
            obtain ⟨id0, e0, s0, hsg0, hv0, hp0, hbd0, hver0⟩ :=
              hpur_all.hchain_bwd idF e2 sF bu1 ((congrFun hsg2_eq.symm idF).trans hsg2) hv2
            refine ⟨id0, e0, s0, hsg0, hv0, (congrFun hpF sF).trans hp0, ?_⟩
            by_cases hr : v' ≤ e0.ver ∧ e0.ver < v' + (2 * w - v')
            · simp only [isChainLive_eq]
              simp only [show e0.ver ≠ st.vCur by omega, ↓reduceIte, decide_eq_true_eq]
              exact hbd0 hr
            · simp only [hr, ↓reduceIte] at hver0
              have hne : e0.ver ≠ v' := by omega
              rw [hver0, purLive_of_ne st1 hne] at hlvF
              simp only [isChainLive_eq] at hlvF ⊢
              rw [hpur_all.hvc, hpur_all.hvd] at hlvF; exact hlvF)
        i
      exact heq.trans (hread i hi)
    have hbv10_wfF :
        (∀ B_u, stF.threshold ≤ B_u → B_u < stF.bvEnd →
          stF.bv10.testBit (B_u - stF.bvBase) = true →
          stF.bv01.testBit (B_u - stF.bvBase) = false ∧
          let B_w := stF.mem (dynBlockLayout.ptrAddr B_u)
          B_w < stF.threshold ∧ stF.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, stF.threshold ≤ B₁ → B₁ < stF.bvEnd →
          stF.bv10.testBit (B₁ - stF.bvBase) = true →
          stF.threshold ≤ B₂ → B₂ < stF.bvEnd →
          stF.bv10.testBit (B₂ - stF.bvBase) = true →
          stF.mem (dynBlockLayout.ptrAddr B₁) = stF.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
      have hptrU : ∀ B_u, st.threshold ≤ B_u →
          stF.mem (dynBlockLayout.ptrAddr B_u) = st.mem (dynBlockLayout.ptrAddr B_u) :=
        fun Bu hge =>
        hrelF.hmem_ge _ (by rw [ptrAddr_div]; exact hge)
      refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
      · dsimp only [stF] at h1 h2 h3 ⊢
        rw [ht2] at h1; rw [hbe2] at h2; rw [hbb2, h10_2] at h3
        obtain ⟨h01f, hBw_lt, hptrW⟩ := hbv10_wf.1 Bu h1 h2 h3
        rw [hbb2, h01_2, hptrU Bu h1]
        have hnw0 : lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr Bu)) = none := by
          cases hm : lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr Bu)) with
          | none => rfl
          | some val =>
            rcases val with ⟨id0, s0, e0, bu0⟩
            obtain ⟨hsg0, hv0, hp0⟩ := (sgStore_lookupSgWritten_some_iff hinv _ id0 s0 e0 bu0).mp hm
            exact absurd hp0.symm ((hinv.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 Bu h1 h2 h3)
        have hnwF : lookupSgWritten stF (st.mem (dynBlockLayout.ptrAddr Bu)) = none := by
          cases hm : lookupSgWritten stF (st.mem (dynBlockLayout.ptrAddr Bu)) with
          | none => rfl
          | some _ =>
            have hs0 := (hrelF.hmem_some _ (by rw [hm]; rfl)).1
            rw [hnw0] at hs0; simp at hs0
        refine ⟨h01f, by rw [ht2]; exact hBw_lt, ?_⟩
        have heqW := (hrelF.hmem_none (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr Bu)))
          (by rw [ptrAddr_div]; exact hBw_lt) (by rw [ptrAddr_div]; exact hnwF)).1
          (by rw [ptrAddr_div]; exact hnw0)
        exact heqW.trans hptrW
      · dsimp only [stF] at h1 h2 h3 h4 h5 h6 heq
        rw [ht2] at h1 h4; rw [hbe2] at h2 h5; rw [hbb2, h10_2] at h3 h6
        rw [hptrU B1 h1, hptrU B2 h4] at heq
        exact hbv10_wf.2 B1 B2 h1 h2 h3 h4 h5 h6 heq
    have hcoreF : ChainCoreRep w mb stF :=
      { hN := hN2.trans hN_mb, hinit := hi2.trans hinit, hinit_bd := by rw [hi2]; exact hinit_bd,
        hfull := hinvF.hfull, huc := hinvF.huc,
        ht_lt := by dsimp only [stF]; rw [ht2, hN2]; exact ht_lt,
        hN_bd := by dsimp only [stF]; rw [hN2]; exact hN_bd, hmem_bd := hinvF.hmem_bd,
        hread := by rw [show stF.numBlocks = N_new from hN2]; exact hreadF,
        hbv_win := by dsimp only [stF]; rw [hbb2, ht2, hbe2, hN2, h01_2, h10_2]; exact hbv_win,
        hbv01_birth := by dsimp only [stF]; rw [ht2, hbe2, hbb2, h01_2]; exact hbv01_birth,
        hbv10_wf := hbv10_wfF,
        hchain_ver := ⟨bounds', hvd2_rep, hb'_len, by dsimp only [stF]; omega,
          fun u hu => by
            have hlt : u < v' + 1 := by omega
            by_cases huv : u < v'
            · have hl1 : u < (bounds.take v').length := by simp [hblen]; omega
              have h0 := hbleN u (by omega)
              simp only [bounds', List.getElem_append_left hl1, List.getElem_take]
              dsimp only [stF]; rw [hN2]; exact h0
            · have hu_eq : u = v' := by omega
              subst hu_eq
              have hl1 : (bounds.take v').length = v' := by simp [hblen]; omega
              simp only [bounds', List.getElem_append_right (le_of_eq hl1), hl1, Nat.sub_self,
                List.getElem_cons_zero]
              dsimp only [stF]; rw [hN2],
          fun v₁ v₂ h1 h2 => by
            have hl1 : (bounds.take v').length = v' := by simp [hblen]; omega
            by_cases hv2 : v₂ < v'
            · simp only [bounds',
                List.getElem_append_left (by omega : v₁ < (bounds.take v').length),
                List.getElem_append_left (by omega : v₂ < (bounds.take v').length),
                List.getElem_take]
              exact hbmono v₁ v₂ h1 (by omega)
            · have hv2_eq : v₂ = v' := by omega
              subst hv2_eq
              simp only [bounds',
                List.getElem_append_left (by omega : v₁ < (bounds.take v').length),
                List.getElem_append_right (le_of_eq hl1), hl1, Nat.sub_self,
                List.getElem_cons_zero, List.getElem_take]
              exact hbleN v₁ (by omega)⟩,
        hchain_inv := ⟨by simpa using hinvF.hnd_all, fun id => by simpa using hinvF.hdom id,
          hinvF.hfree_nd, fun id hid => by simpa using hinvF.hfree_disj id hid,
          fun id hid => hinvF.hact_lt id (by simpa using hid),
          by simpa using hinvF.hnext_eq, hinvF.hnext_bd, hinvF.hver_hi, hinvF.hcnt_hi,
          fun u hu => by have h0 := hinvF.hver_sgs u hu; simpa using h0,
          hinvF.hcur_cnt, hinvF.hcur_full, hinvF.hlatest⟩,
        hchain_wf := by dsimp only [stF]; rw [hN2]; exact hinvF.hwf }
    -- Step 4: Gold-coin potential bound!
    have hsum_hi_eq :
        (Finset.range (2 * w - v')).sum (fun i =>
          if v' + i = v' then 0 else sgListChains st.sgMap (st.verSgs (v' + i))) =
          suffixSum st.verChainCnt (2 * w) (v' + 1) := by
      rw [hrem_split, Finset.sum_range_succ']
      simp only [Nat.add_zero, ↓reduceIte]
      simp only [suffixSum_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt := Finset.mem_range.mp hi
      have hne : v' + (i + 1) ≠ v' := by omega
      simp only [hne, ↓reduceIte]
      have h0 := (hinv.hver_sgs (v' + 1 + i) (by omega)).1
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at h0
      rw [show v' + (i + 1) = v' + 1 + i by omega, ← h0]
    have hsum_all_eq :
        (Finset.range (2 * w - v')).sum (fun i => sgListChains st.sgMap (st.verSgs (v' + i))) =
          st.verChainCnt v' + suffixSum st.verChainCnt (2 * w) (v' + 1) := by
      rw [hrem_split, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [Nat.add_comm]
      have h0 := (hinv.hver_sgs v' (by omega)).1
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at h0
      rw [← h0]; congr 1
      simp only [suffixSum_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt := Finset.mem_range.mp hi
      have h1 := (hinv.hver_sgs (v' + 1 + i) (by omega)).1
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero] at h1
      rw [show v' + (i + 1) = v' + 1 + i by omega, ← h1]
    obtain ⟨bigCnt, hbig_le, hpot_pur⟩ := hpur_all.hcost
    rw [hsum_all_eq] at hbig_le
    have hgold_pur := hpur_all.hgold
    rw [hsum_hi_eq] at hgold_pur
    have hgold_pays := purify_gold_pays hw0 (k := bigCnt)
      (y := suffixSum st.verChainCnt (2 * w) (v' + 1))
      (goldNum := effGoldNum st v' none) (goldNum' := effGoldNum st1 v' dstOpt1)
      (by omega) hgold_pur
    have hpot_start := purPotNoGold_none_add_gold w v' st
    have htotF : sgTotalChains stF = sgTotalChains st2 := by
      simp only [sgTotalChains_eq, oldChains_eq]; rw [hcurF_eq]; congr 1
      dsimp only [stF]; rw [hvc2]
      calc (Finset.range (v' + 1)).sum (fun u => sgListChains sgMap' (st2.verSgs u))
          = (Finset.range (v' + 1)).sum (fun u => sgListChains st2.sgMap (st2.verSgs u)) :=
            Finset.sum_congr rfl fun u hu => hsg_list_old u (Finset.mem_range.mp hu)
        _ = (Finset.range (2 * w)).sum (fun u => sgListChains st2.sgMap (st2.verSgs u)) :=
            hsum_range_eq _ fun u hu1 hu2 => by rw [hv_empty2 u hu1 hu2, sgListChains_nil]
    have hmissF : sgMissingSlots stF = sgMissingSlots st2 := by
      simp only [sgMissingSlots_eq]; dsimp only [stF]; rw [hcf2, hvc2]
      simp only [sgListMissing_nil, Nat.add_zero]
      calc (Finset.range (v' + 1)).sum (fun u => sgListMissing sgMap' (st2.verSgs u))
          = (Finset.range (v' + 1)).sum (fun u => sgListMissing st2.sgMap (st2.verSgs u)) :=
            Finset.sum_congr rfl fun u hu => hmiss_old u (Finset.mem_range.mp hu)
        _ = (Finset.range (2 * w)).sum (fun u => sgListMissing st2.sgMap (st2.verSgs u)) :=
            hsum_range_eq _ fun u hu1 hu2 => by rw [hv_empty2 u hu1 hu2, sgListMissing_nil]
    have hgoldF_le : sgGoldNum stF ≤ sgGoldNum st2 := by
      simp only [sgGoldNum_eq]; rw [hcurF_eq]; dsimp only [stF]; rw [hvc2]
      have hsum_eq : (Finset.range (v' + 1)).sum
            (fun u => u * sgListChains sgMap' (st2.verSgs u)) =
          (Finset.range (2 * w)).sum (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) :=
        calc (Finset.range (v' + 1)).sum (fun u => u * sgListChains sgMap' (st2.verSgs u))
            = (Finset.range (v' + 1)).sum (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) :=
              Finset.sum_congr rfl fun u hu => by rw [hsg_list_old u (Finset.mem_range.mp hu)]
          _ = (Finset.range (2 * w)).sum (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) :=
              hsum_range_eq _ fun u hu1 hu2 => by
                rw [hv_empty2 u hu1 hu2, sgListChains_nil, Nat.mul_zero]
      rw [hsum_eq]
      have hmul_le : (v' + 1) * curChains st2 ≤ 2 * w * curChains st2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hgold_divF : (6 * sgGoldNum stF) / w ≤ (6 * effGoldNum st1 v' dstOpt1) / w := by
      rw [← hgold2_eq]; exact Nat.div_le_div_right (by omega)
    have hbv10F : activeBv10Count stF = activeBv10Count st1 := by
      simp only [activeBv10Count_eq]; dsimp only [stF]
      rw [ht2, hbb2, hbe2, h10_2, hpur_all.ht, hpur_all.hbb, hpur_all.hbe, hpur_all.hbv10]
    have hfreeF : dynFreeBlocks stF = dynFreeBlocks st := by
      simp only [dynFreeBlocks_eq, activeBv01Count_eq]; dsimp only [stF]
      rw [hN2, ht2, hbb2, hbe2, h01_2, hN]
    have hold_cntF : oldSubgroups stF ≤ oldSubgroups st := by
      have h1 := hpur_all.hold_cnt
      simp only [Option.toList_none, List.length_nil, Nat.add_zero] at h1
      dsimp only [st1, dstOpt1] at hold2_eq
      omega
    refine ⟨hcoreF, hold_cntF, ?_, hcurF_eq.trans hcur2_eq, hfreeF, ?_⟩
    · change oldSubgroups stF + stF.curFull.length + (if stF.latestSg.isSome then 1 else 0) ≤
        oldSubgroups st + st.curFull.length + (if st.latestSg.isSome then 1 else 0)
      have : stF.curFull = [] ∧ stF.latestSg = st.latestSg := ⟨hcf2, hlat2⟩
      rw [this.1, this.2, hcf_empty]; omega
    · change (2 * w - v') + cPur + cRem + cAdd + 2 + dynBlockPot w stF ≤ 100 + dynBlockPot w st
      have hpotF_eq : dynBlockPot w stF =
          120 * effChains st1 dstOpt1 + 40 * activeBv10Count st1 +
          40 * effMissing st1 dstOpt1 + 40 * (v' + 1) +
          40 * ((6 * sgGoldNum stF) / w) + 6 * bitsetPopcount vd2.R w := by
        simp only [dynBlockPot_eq]
        rw [hbv10F, htotF, htot2_eq, hmissF, hmiss2_eq]
      have hpot1_def : purPotNoGold w p1.1 p1.2.1 ≥
          120 * effChains p1.1 p1.2.1 + 40 * activeBv10Count p1.1 +
          40 * effMissing p1.1 p1.2.1 + 40 * (2 * w) +
          6 * bitsetPopcount st2.verDict.R w := by
        simp only [purPotNoGold_eq]
        rw [hvd2, ← hpur_all.hvd, hpur_all.hvc, hvc]
        omega
      rw [hpotF_eq]
      dsimp only [st1, dstOpt1, cPur, cRem, cAdd] at hgold_pays hgold_divF ⊢
      omega

end Papers.arxiv_1803_09675
