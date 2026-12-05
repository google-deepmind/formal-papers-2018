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

public import Papers.arxiv_1803_09675.DynamicBlockPurDrain
public import Papers.arxiv_1803_09675.DynamicBlockPurRelink
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Purification Loop Specifications and Read Preservation (`DynamicBlockPurLoop`)

This module proves read preservation under `PurMemRel` plus a live-chain bijection, the
specifications of `purifySgList` and `purifyVersions`, and the old-chain threshold bound
`oldChains_le_threshold`.

## Main definitions

* `PurifySgListPost`: bundled post-condition of `purifySgList v v' bound sgs st dstOpt`.
* `PurifyVersionsPost`: bundled post-condition of `purifyVersions v' v rem st dstOpt`.

## Main results

* `purMemRel_read_eq`: `PurMemRel` plus a live-chain bijection preserves `(dynBlockRead st i).1`.
* `purifySgList_spec`: invariant, `PurMemRel`, `PurLiveWf`, chain-bijection, and gold-coin
  potential accounting for `purifySgList`.
* `purifyVersions_spec`: multi-version sweep over `v' .. 2 * w - 1`.
* `oldChains_le_threshold`: `oldChains st ≤ st.threshold`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Read Preservation Under `PurMemRel` + Live-Chain Bijection -/

/-- A chained-data address with offset `< userInWritten` lies inside block `B_w`. -/
theorem chainedDataAddr_div_lt (B_w B_u r : ℕ) (hr : r < dynBlockLayout.userInWritten) :
    dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B_w := by
  simp only [BlockLayout.chainedDataAddr_eq_ite, BlockLayout.cell_eq]
  rw [ite_eq_left hr]
  simp only [dynBlockLayout_b, dynBlockLayout_cW, dynBlockLayout_userInWritten] at hr ⊢
  omega

/-- A chained-data address with offset `userInWritten ≤ r < b` lies inside block `B_u`. -/
theorem chainedDataAddr_div_ge (B_w B_u r : ℕ)
    (hr1 : dynBlockLayout.userInWritten ≤ r) (hr2 : r < dynBlockLayout.b) :
    dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B_u := by
  simp only [BlockLayout.chainedDataAddr_eq_ite, BlockLayout.cell_eq]
  rw [ite_eq_right (by omega)]
  simp only [dynBlockLayout_b, dynBlockLayout_cU, dynBlockLayout_userInWritten] at hr1 hr2 ⊢
  omega

/-- `PurMemRel st0 st1` together with identical bitvector/header fields and a live-chain bijection
preserves `(dynBlockRead st i).1` at every address `i < st0.numBlocks * dynBlockLayout.b`. -/
theorem purMemRel_read_eq {w : ℕ} {st0 st1 : DynBlockState w}
    (h0 : SgStoreInv w st0 st0.numBlocks none 0)
    (h1 : SgStoreInv w st1 st1.numBlocks none 0)
    (hrel : PurMemRel st0 st1)
    (hbb : st1.bvBase = st0.bvBase) (hbe : st1.bvEnd = st0.bvEnd)
    (hbv01 : st1.bv01 = st0.bv01) (hbv10 : st1.bv10 = st0.bv10)
    (hbv10_wf0 :
      ∀ B_u, st0.threshold ≤ B_u → B_u < st0.bvEnd → st0.bv10.testBit (B_u - st0.bvBase) = true →
        st0.bv01.testBit (B_u - st0.bvBase) = false ∧
        let B_w := st0.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st0.threshold ∧ st0.mem (dynBlockLayout.ptrAddr B_w) = B_u)
    (hlive_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st0.sgMap id0 = some e0 →
      e0.idx.vals s0 = some bu0 → isChainLive st0 e0.ver bu0 = true →
      ∃ id1 e1 s1, st1.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
        e1.partner s1 = e0.partner s0 ∧ isChainLive st1 e1.ver bu0 = true)
    (hlive_bwd : ∀ id1 e1 (s1 : Fin w) bu1, st1.sgMap id1 = some e1 →
      e1.idx.vals s1 = some bu1 → isChainLive st1 e1.ver bu1 = true →
      ∃ id0 e0 s0, st0.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
        e1.partner s1 = e0.partner s0 ∧ isChainLive st0 e0.ver bu1 = true)
    (i : ℕ) :
    (dynBlockRead st1 i).1 = (dynBlockRead st0 i).1 := by
  have hb_pos : 0 < dynBlockLayout.b := by decide
  set B := i / dynBlockLayout.b
  have hfull0 := h0.hfull; have hfull1 := h1.hfull
  by_cases hlt : B < st0.threshold
  · have hlt1 : B < st1.threshold := by rw [hrel.ht]; exact hlt
    have his10_eq : isBv10Written st1 B = isBv10Written st0 B := by
      simp only [isBv10Written_eq]
      rw [hrel.ht, hbb, hbe, hbv10, decide_eq_decide]
      constructor
      · rintro ⟨hB1, hBu1, hBu2, hBu3, htb, hptrU⟩
        have hnw1 : lookupSgWritten st1 B = none := by
          cases hm : lookupSgWritten st1 B with
          | none => rfl
          | some val =>
            rcases val with ⟨id1, s1, e1, bu1⟩
            obtain ⟨hsg1, hv1, hp1⟩ :=
              (sgStore_lookupSgWritten_some_iff h1 B id1 s1 e1 bu1).mp hm
            exact absurd (hptrU.trans hp1.symm)
              ((h1.hwf id1 e1 s1 bu1 hsg1 hv1).2.2.2.1 _ (by rw [hrel.ht]; exact hBu1)
                (by rw [hbe]; exact hBu3) (by rw [hbb, hbv10]; exact htb))
        have hptrU0 : st0.mem (dynBlockLayout.ptrAddr
            (st1.mem (dynBlockLayout.ptrAddr B))) = B := by
          rw [← hrel.hmem_ge _ (by rw [ptrAddr_div]; exact hBu1)]; exact hptrU
        have hnw0 : lookupSgWritten st0 B = none := by
          cases hm : lookupSgWritten st0 B with
          | none => rfl
          | some val =>
            rcases val with ⟨id0, s0, e0, bu0⟩
            obtain ⟨hsg0, hv0, hp0⟩ :=
              (sgStore_lookupSgWritten_some_iff h0 B id0 s0 e0 bu0).mp hm
            exact absurd (hptrU0.trans hp0.symm)
              ((h0.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 _ hBu1 hBu3 htb)
        have hptrW : st1.mem (dynBlockLayout.ptrAddr B) = st0.mem (dynBlockLayout.ptrAddr B) :=
          (hrel.hmem_none (dynBlockLayout.ptrAddr B) (by rw [ptrAddr_div]; exact hlt)
            (by rw [ptrAddr_div]; exact hnw1)).1 (by rw [ptrAddr_div]; exact hnw0)
        rw [hptrW] at hBu1 hBu2 hBu3 htb hptrU0
        exact ⟨hB1, hBu1, hBu2, hBu3, htb, hptrU0⟩
      · rintro ⟨hB1, hBu1, hBu2, hBu3, htb, hptrU⟩
        have hnw0 : lookupSgWritten st0 B = none := by
          cases hm : lookupSgWritten st0 B with
          | none => rfl
          | some val =>
            rcases val with ⟨id0, s0, e0, bu0⟩
            obtain ⟨hsg0, hv0, hp0⟩ :=
              (sgStore_lookupSgWritten_some_iff h0 B id0 s0 e0 bu0).mp hm
            exact absurd (hptrU.trans hp0.symm)
              ((h0.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 _ hBu1 hBu3 htb)
        have hnw1 : lookupSgWritten st1 B = none := by
          cases hm : lookupSgWritten st1 B with
          | none => rfl
          | some _ =>
            have hs0 := (hrel.hmem_some B (by rw [hm]; rfl)).1
            rw [hnw0] at hs0; simp at hs0
        have hptrW : st1.mem (dynBlockLayout.ptrAddr B) = st0.mem (dynBlockLayout.ptrAddr B) :=
          (hrel.hmem_none (dynBlockLayout.ptrAddr B) (by rw [ptrAddr_div]; exact hlt)
            (by rw [ptrAddr_div]; exact hnw1)).1 (by rw [ptrAddr_div]; exact hnw0)
        rw [hptrW]
        exact ⟨hB1, hBu1, hBu2, hBu3, htb,
          (hrel.hmem_ge _ (by rw [ptrAddr_div]; exact hBu1)).trans hptrU⟩
    cases h10 : isBv10Written st0 B with
    | true =>
      rw [chainRead_lt_bv10 st1 hfull1 hlt1 (his10_eq.trans h10),
        chainRead_lt_bv10 st0 hfull0 hlt h10, hrel.hinit]
    | false =>
      have h10_1 : isBv10Written st1 B = false := his10_eq.trans h10
      cases hlw1 : lookupSgWritten st1 B with
      | some val1 =>
        rcases val1 with ⟨id1, s1, e1, bu1⟩
        have hs0 := (hrel.hmem_some B (by rw [hlw1]; rfl)).1
        cases hlw0 : lookupSgWritten st0 B with
        | none => rw [hlw0] at hs0; simp at hs0
        | some val0 =>
          rcases val0 with ⟨id0, s0, e0, bu0⟩
          rw [chainRead_lt_sg st1 hfull1 hlt1 h10_1 hlw1,
            chainRead_lt_sg st0 hfull0 hlt h10 hlw0, hrel.hinit]
      | none =>
        rw [chainRead_lt_plain st1 hfull1 hlt1 h10_1 hlw1]
        cases hlw0 : lookupSgWritten st0 B with
        | none =>
          rw [chainRead_lt_plain st0 hfull0 hlt h10 hlw0]
          exact (hrel.hmem_none i hlt hlw1).1 hlw0
        | some val0 =>
          rcases val0 with ⟨id0, s0, e0, bu0⟩
          rw [chainRead_lt_sg st0 hfull0 hlt h10 hlw0]
          exact (hrel.hmem_none i hlt hlw1).2 (by rw [hlw0]; rfl)
  · have hge : st0.threshold ≤ B := by omega
    have hge1 : st1.threshold ≤ B := by rw [hrel.ht]; exact hge
    by_cases h01 : st0.bvBase ≤ B ∧ B < st0.bvEnd ∧ st0.bv01.testBit (B - st0.bvBase) = true
    · have h01' : st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv01.testBit (B - st1.bvBase) = true := by
        rw [hbb, hbe, hbv01]; exact h01
      rw [chainRead_ge_bv01 st1 hfull1 hge1 h01'.1 h01'.2.1 h01'.2.2,
        chainRead_ge_bv01 st0 hfull0 hge h01.1 h01.2.1 h01.2.2]
      exact hrel.hmem_ge i hge
    · have h01' : ¬(st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv01.testBit (B - st1.bvBase) = true) := by
        rw [hbb, hbe, hbv01]; exact h01
      by_cases h10 : st0.bvBase ≤ B ∧ B < st0.bvEnd ∧ st0.bv10.testBit (B - st0.bvBase) = true
      · have h10' : st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv10.testBit (B - st1.bvBase) = true := by
          rw [hbb, hbe, hbv10]; exact h10
        have h01f : st0.bv01.testBit (B - st0.bvBase) = false := by
          cases hb : st0.bv01.testBit (B - st0.bvBase) with
          | false => rfl
          | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
        have h01f' : st1.bv01.testBit (B - st1.bvBase) = false := by rw [hbb, hbv01]; exact h01f
        rw [chainRead_ge_bv10 st1 hfull1 hge1 h10'.1 h10'.2.1 h01f' h10'.2.2,
          chainRead_ge_bv10 st0 hfull0 hge h10.1 h10.2.1 h01f h10.2.2]
        have hptrB : st1.mem (dynBlockLayout.ptrAddr B) = st0.mem (dynBlockLayout.ptrAddr B) :=
          hrel.hmem_ge _ (by rw [ptrAddr_div]; exact hge)
        rw [hptrB]
        set B_w := st0.mem (dynBlockLayout.ptrAddr B)
        obtain ⟨_, hBw_lt, _⟩ := hbv10_wf0 B hge h10.2.1 h10.2.2
        have hnw0 : lookupSgWritten st0 B_w = none := by
          cases hm : lookupSgWritten st0 B_w with
          | none => rfl
          | some val =>
            rcases val with ⟨id0, s0, e0, bu0⟩
            obtain ⟨hsg0, hv0, hp0⟩ :=
              (sgStore_lookupSgWritten_some_iff h0 B_w id0 s0 e0 bu0).mp hm
            exact absurd hp0.symm ((h0.hwf id0 e0 s0 bu0 hsg0 hv0).2.2.2.1 B hge h10.2.1 h10.2.2)
        have hnw1 : lookupSgWritten st1 B_w = none := by
          cases hm : lookupSgWritten st1 B_w with
          | none => rfl
          | some _ =>
            have hs0 := (hrel.hmem_some B_w (by rw [hm]; rfl)).1
            rw [hnw0] at hs0; simp at hs0
        by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
        · exact (hrel.hmem_none _ (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hBw_lt)
            (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hnw1)).1
            (by rw [chainedDataAddr_div_lt _ _ _ hr]; exact hnw0)
        · exact hrel.hmem_ge _
            (by rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ hb_pos)]; exact hge)
      · have h10' : ¬(st1.bvBase ≤ B ∧ B < st1.bvEnd ∧
            st1.bv10.testBit (B - st1.bvBase) = true) := by rw [hbb, hbe, hbv10]; exact h10
        cases hlu1 : lookupSgUnwritten st1 B with
        | some val1 =>
          rcases val1 with ⟨id1, s1, e1, bw1⟩
          obtain ⟨hB_lt1, hsg1, hv1, hp1, hlv1⟩ :=
            (sgStore_lookupSgUnwritten_some_iff h1 B id1 s1 e1 bw1).mp hlu1
          obtain ⟨id0, e0, s0, hsg0, hv0, hp_eq, hlv0⟩ := hlive_bwd id1 e1 s1 B hsg1 hv1 hlv1
          have hB_lt0 : B < st0.numBlocks := ((h0.hwf id0 e0 s0 B hsg0 hv0).2.2.2.2.2 hlv0).2.1
          have hlu0 : lookupSgUnwritten st0 B = some (id0, s0, e0, bw1) :=
            (sgStore_lookupSgUnwritten_some_iff h0 B id0 s0 e0 bw1).mpr
              ⟨hB_lt0, hsg0, hv0, hp_eq.symm.trans hp1, hlv0⟩
          rw [chainRead_ge_sg st1 hfull1 hge1 h01' h10' hlu1,
            chainRead_ge_sg st0 hfull0 hge h01 h10 hlu0]
          have hs1_w : (lookupSgWritten st1 bw1).isSome := by
            rw [(sgStore_lookupSgWritten_some_iff h1 bw1 id1 s1 e1 B).mpr ⟨hsg1, hv1, hp1⟩]
            simp
          have hne_wB : bw1 ≠ B := by
            have := (h1.hwf id1 e1 s1 B hsg1 hv1).1; rw [hp1, hrel.ht] at this; omega
          exact (hrel.hmem_some bw1 hs1_w).2.2 B (i % dynBlockLayout.b) hge
            hne_wB (Nat.mod_lt _ hb_pos)
        | none =>
          have hlu0 : lookupSgUnwritten st0 B = none := by
            cases hm : lookupSgUnwritten st0 B with
            | none => rfl
            | some val0 =>
              rcases val0 with ⟨id0, s0, e0, bw0⟩
              obtain ⟨_, hsg0, hv0, hp0, hlv0⟩ :=
                (sgStore_lookupSgUnwritten_some_iff h0 B id0 s0 e0 bw0).mp hm
              obtain ⟨id1, e1, s1, hsg1, hv1, hp_eq, hlv1⟩ := hlive_fwd id0 e0 s0 B hsg0 hv0 hlv0
              have hB_lt1 : B < st1.numBlocks := ((h1.hwf id1 e1 s1 B hsg1 hv1).2.2.2.2.2 hlv1).2.1
              have hm1 := (sgStore_lookupSgUnwritten_some_iff h1 B id1 s1 e1 bw0).mpr
                ⟨hB_lt1, hsg1, hv1, hp_eq.trans hp0, hlv1⟩
              rw [hlu1] at hm1; simp at hm1
          rw [chainRead_ge_00 st1 hfull1 hge1 h01' h10' hlu1,
            chainRead_ge_00 st0 hfull0 hge h01 h10 hlu0, hrel.hinit]

/-! ## Section 2: `purifySgList` Specification -/

/-- Bundled post-condition of `purifySgList v v' bound sgs st dstOpt`. -/
structure PurifySgListPost (w maxBu v v' bound : ℕ) (sgs : List ℕ)
    (st : DynBlockState w) (dstOpt : Option ℕ)
    (st' : DynBlockState w) (dstOpt' : Option ℕ) (cost : ℕ) : Prop where
  hinv : SgStoreInv w st' maxBu dstOpt' v'
  hfull : st'.fullInit = st.fullInit
  hN : st'.numBlocks = st.numBlocks
  ht : st'.threshold = st.threshold
  hinit : st'.initVal = st.initVal
  huc : st'.useChain = st.useChain
  hbb : st'.bvBase = st.bvBase
  hbe : st'.bvEnd = st.bvEnd
  hbv01 : st'.bv01 = st.bv01
  hbv10 : st'.bv10 = st.bv10
  hvd : st'.verDict = st.verDict
  hvc : st'.vCur = st.vCur
  hcf : st'.curFull = st.curFull
  hlat : st'.latestSg = st.latestSg
  hmem : PurMemRel st st'
  hvs_other : ∀ u, u ≠ v → u ≠ v' → st'.verSgs u = st.verSgs u
  hvs_v_ne : v ≠ v' → ∀ id, id ∈ st'.verSgs v ↔ id ∈ st.verSgs v ∧ id ∉ sgs
  hsg_other_ver : ∀ id e0, st.sgMap id = some e0 → id ∉ sgs → dstOpt ≠ some id →
    st'.sgMap id = some e0
  hpl_wf : PurLiveWf w st maxBu v' → PurLiveWf w st' maxBu v'
  hchain_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
    (id0 ∉ sgs ∨ bu0 < bound) →
    ∃ id1 e1 s1, st'.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
      e1.partner s1 = e0.partner s0 ∧
      e1.ver = if id0 ∈ sgs then v' else e0.ver
  hchain_bwd : ∀ id1 e1 (s1 : Fin w) bu1, st'.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
    ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
      e1.partner s1 = e0.partner s0 ∧
      (id0 ∈ sgs → bu1 < bound) ∧
      e1.ver = if id0 ∈ sgs then v' else e0.ver
  hcost : ∃ bigCnt : ℕ,
    bigCnt * w ≤ 2 * sgListChains st.sgMap sgs ∧
    cost + purPotNoGold w st' dstOpt' ≤ bigCnt + purPotNoGold w st dstOpt
  hgold : effGoldNum st' v' dstOpt' + (if v = v' then 0 else sgListChains st.sgMap sgs) ≤
    effGoldNum st v' dstOpt
  hold_cnt : oldSubgroups st' + dstOpt'.toList.length ≤ oldSubgroups st + dstOpt.toList.length
  hbv01_cnt : activeBv01Count st' = activeBv01Count st
  hbv10_cnt : activeBv10Count st' = activeBv10Count st
  hfree : dynFreeBlocks st' = dynFreeBlocks st

/-- Complete specification of `purifySgList v v' bound sgs st dstOpt`. -/
theorem purifySgList_spec {w maxBu v v' bound : ℕ} {sgs : List ℕ}
    {dstOpt : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu dstOpt v') (hinit_bd : st.initVal < 2 ^ w)
    (hv_lt : v < st.vCur) (hv'_le : v' ≤ v)
    (hbound : bound = st.verDict.minbound v)
    (hnd : sgs.Nodup) (hsub : ∀ id ∈ sgs, id ∈ st.verSgs v) :
    let r := purifySgList v v' bound sgs st dstOpt
    PurifySgListPost w maxBu v v' bound sgs st dstOpt r.1 r.2.1 r.2.2 := by
  induction sgs generalizing st dstOpt with
  | nil =>
    rw [purifySgList_nil]
    exact
      { hinv := h, hfull := rfl, hN := rfl, ht := rfl, hinit := rfl, huc := rfl, hbb := rfl,
        hbe := rfl, hbv01 := rfl, hbv10 := rfl, hvd := rfl, hvc := rfl, hcf := rfl, hlat := rfl,
        hmem := PurMemRel.refl st, hvs_other := fun _ _ _ => rfl,
        hvs_v_ne := fun _ id => by simp,
        hsg_other_ver := fun _ _ hsg0 _ _ => hsg0, hpl_wf := id,
        hchain_fwd := fun id0 e0 s0 bu0 hsg0 hv0 _ => ⟨id0, e0, s0, hsg0, hv0, rfl, by simp⟩,
        hchain_bwd := fun id1 e1 s1 bu1 hsg1 hv1 =>
          ⟨id1, e1, s1, hsg1, hv1, rfl, fun hm => by simp at hm, by simp⟩,
        hcost := ⟨0, by simp, by simp⟩,
        hgold := by simp, hold_cnt := le_rfl,
        hbv01_cnt := rfl, hbv10_cnt := rfl, hfree := rfl }
  | cons sgId rest ih =>
    obtain ⟨hsg_nrest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hmem_v : sgId ∈ st.verSgs v := hsub sgId (by simp)
    obtain ⟨e0, hsg0, he0_inv, he0_ver, he0_pos⟩ := (h.hver_sgs v hv_lt).2 sgId hmem_v
    have hact0 : sgId ∈ allActiveSgIds st :=
      (mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, hv_lt, hmem_v⟩)
    have hncf0 : sgId ∉ st.curFull := fun hm => by
      obtain ⟨e2, he2, _, hv2, _⟩ := h.hcur_full sgId hm
      rw [hsg0] at he2; cases he2; omega
    have he0_sz_le : e0.idx.size ≤ w := SubgroupEntry.size_le_w he0_inv
    have hcl := cleanInvalidInSg_spec (bound := bound) h hinit_bd hact0 hncf0 hsg0 he0_sz_le
    set p1 := cleanInvalidInSg sgId bound w st
    set st1 := p1.1
    set d := p1.2
    have hpot1 := purPotNoGold_cleanInvalid_le h hact0 (by omega) hcl
    rw [he0_ver] at hpot1
    have hcl_old := hcl.hold_sgs (by omega)
    rw [he0_ver] at hcl_old
    have hcl_pl : PurLiveWf w st maxBu v' → PurLiveWf w st1 maxBu v' := fun hpl =>
      cleanInvalidInSg_purLiveWf hpl hcl
    have hrest_sg1 : ∀ id ∈ rest, st1.sgMap id = st.sgMap id := fun id hid =>
      hcl.hsg_other id (fun heq => hsg_nrest (heq ▸ hid))
    have hhead_chains : sgListChains st.sgMap (sgId :: rest) =
        e0.idx.size + sgListChains st.sgMap rest := by simp [hsg0]
    have hv_lt1 : v < st1.vCur := by rw [hcl.hvc]; exact hv_lt
    set mid : DynBlockState w × Option ℕ × ℕ :=
      match st1.sgMap sgId with
      | none => (st1, dstOpt, 0)
      | some e =>
        if w ≤ 2 * e.idx.size then
          let e' : SubgroupEntry w := { e with ver := v' }
          let stR :=
            if v = v' then
              { st1 with sgMap := Function.update st1.sgMap sgId (some e') }
            else
              { st1 with
                  sgMap := Function.update st1.sgMap sgId (some e'),
                  verSgs := Function.update
                    (Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)))
                    v' (sgId :: st1.verSgs v'),
                  verChainCnt := Function.update
                    (Function.update st1.verChainCnt v (st1.verChainCnt v - e.idx.size))
                    v' (st1.verChainCnt v' + e.idx.size) }
          (stR, dstOpt, 0)
        else
          match (generalizing := false) dstOpt with
          | none =>
            let e' : SubgroupEntry w := { e with ver := v' }
            let verCnt' :=
              if v = v' then st1.verChainCnt
              else Function.update
                (Function.update st1.verChainCnt v (st1.verChainCnt v - e.idx.size))
                v' (st1.verChainCnt v' + e.idx.size)
            let stR :=
              { st1 with
                  sgMap := Function.update st1.sgMap sgId (some e'),
                  verSgs := Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)),
                  verChainCnt := verCnt' }
            (stR, some sgId, 0)
          | some _ =>
            drainSgIntoVer sgId v' w st1 dstOpt
    set st2 := mid.1
    set dstOpt2 := mid.2.1
    set m := mid.2.2
    have hmid_spec :
        SgStoreInv w st2 maxBu dstOpt2 v' ∧
        PurMemRel st st2 ∧
        st2.fullInit = st.fullInit ∧ st2.numBlocks = st.numBlocks ∧
        st2.threshold = st.threshold ∧ st2.initVal = st.initVal ∧
        st2.useChain = st.useChain ∧ st2.bvBase = st.bvBase ∧
        st2.bvEnd = st.bvEnd ∧ st2.bv01 = st.bv01 ∧ st2.bv10 = st.bv10 ∧
        st2.verDict = st.verDict ∧ st2.vCur = st.vCur ∧
        st2.curFull = st.curFull ∧ st2.latestSg = st.latestSg ∧
        (∀ u, u ≠ v → u ≠ v' → st2.verSgs u = st.verSgs u) ∧
        (v ≠ v' → st2.verSgs v = listEraseOne sgId (st.verSgs v)) ∧
        (∀ id ∈ rest, id ∈ st2.verSgs v ∧ st2.sgMap id = st.sgMap id) ∧
        (∀ id e0', st.sgMap id = some e0' → id ≠ sgId → dstOpt ≠ some id →
          st2.sgMap id = some e0' ∧ dstOpt2 ≠ some id) ∧
        (PurLiveWf w st maxBu v' → PurLiveWf w st2 maxBu v') ∧
        (∀ id0 e0' (s0 : Fin w) bu0, st.sgMap id0 = some e0' → e0'.idx.vals s0 = some bu0 →
          (id0 ≠ sgId ∨ bu0 < bound) →
          ∃ id1 e1 s1, st2.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
            e1.partner s1 = e0'.partner s0 ∧ e1.ver = if id0 = sgId then v' else e0'.ver) ∧
        (∀ id1 e1 (s1 : Fin w) bu1, st2.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
          ∃ id0 e0' s0, st.sgMap id0 = some e0' ∧ e0'.idx.vals s0 = some bu1 ∧
            e1.partner s1 = e0'.partner s0 ∧ (id0 = sgId → bu1 < bound) ∧
            e1.ver = if id0 = sgId then v' else e0'.ver) ∧
        (∃ b0 : ℕ, b0 * w ≤ 2 * e0.idx.size ∧
          1 + d + m + purPotNoGold w st2 dstOpt2 ≤ b0 + purPotNoGold w st dstOpt) ∧
        effGoldNum st2 v' dstOpt2 + (if v = v' then 0 else e0.idx.size) ≤
          effGoldNum st v' dstOpt ∧
        oldSubgroups st2 + dstOpt2.toList.length ≤ oldSubgroups st + dstOpt.toList.length ∧
        activeBv01Count st2 = activeBv01Count st ∧
        activeBv10Count st2 = activeBv10Count st ∧
        dynFreeBlocks st2 = dynFreeBlocks st := by
      have hnd_v := verSgs_nodup h hv_lt
      cases hsg1 : st1.sgMap sgId with
      | none =>
        have hd_eq : d = e0.idx.size := by have := hcl.hdel_sz; rw [hsg1] at this; simpa using this
        have hst2_eq : st2 = st1 := by dsimp only [st2, mid]; rw [hsg1]
        have hdo2_eq : dstOpt2 = dstOpt := by dsimp only [dstOpt2, mid]; rw [hsg1]
        have hm_eq : m = 0 := by dsimp only [m, mid]; rw [hsg1]
        rw [hst2_eq, hdo2_eq, hm_eq]
        have hvs_v1 : st1.verSgs v = listEraseOne sgId (st.verSgs v) := by
          rw [hcl_old.2, hsg1]; rfl
        refine ⟨hcl.hinv, hcl.hmem, hcl.hfull, hcl.hN, hcl.ht, hcl.hinit, hcl.huc, hcl.hbb,
          hcl.hbe, hcl.hbv01, hcl.hbv10, hcl.hvd, hcl.hvc, hcl.hcf, hcl_old.1,
          fun u huv _ => hcl.hvs_other u (by omega), fun _ => hvs_v1,
          fun id hid => ⟨by
              rw [hvs_v1]
              exact (listEraseOne_mem_iff hnd_v).mpr
                ⟨hsub id (List.mem_cons_of_mem _ hid), fun heq => hsg_nrest (heq ▸ hid)⟩,
            hrest_sg1 id hid⟩,
          fun id e0' he0' hne hnd => ⟨(hcl.hsg_other id hne).trans he0', hnd⟩,
          hcl_pl,
          fun id0 e0' s0 bu0 he0 hv0 hcond => by
            obtain ⟨e1, he1, hv1, hver1, hp1⟩ := hcl.hfwd id0 e0' s0 bu0 he0 hv0 hcond
            have hne : id0 ≠ sgId := fun heq => by subst id0; rw [hsg1] at he1; simp at he1
            exact ⟨id0, e1, s0, he1, hv1, hp1, by simp [hne, hver1]⟩,
          fun id1 e1 s1 bu1 he1 hv1 => by
            obtain ⟨e0', he0', hv0', hver0', hp0'⟩ := hcl.hbwd id1 e1 s1 bu1 he1 hv1
            have hne : id1 ≠ sgId := fun heq => by subst id1; rw [hsg1] at he1; simp at he1
            exact ⟨id1, e0', s1, he0', hv0', hp0'.symm, fun h => absurd h hne,
              by simp [hne, hver0']⟩,
          ⟨0, by simp, by omega⟩,
          by split_ifs with hvv
             · omega
             · have hle : e0.idx.size ≤ d * v := by
                 rw [hd_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
               omega,
          by have := hcl.hold_cnt_le; omega,
          hcl.hbv01_cnt, hcl.hbv10_cnt, hcl.hfree⟩
      | some e1 =>
        have hmem_v1 : sgId ∈ st1.verSgs v := by rw [hcl_old.2, hsg1]; exact hmem_v
        have he1_sz : d + e1.idx.size = e0.idx.size := by
          have := hcl.hdel_sz; rw [hsg1] at this; exact this
        have hlive1 : ∀ (s : Fin w) B_u, e1.idx.vals s = some B_u →
            isChainLive st1 v B_u = true := fun s B_u hv1 => by
          simp only [isChainLive_eq]; rw [hcl.hvc, hcl.hvd]
          simp only [show v ≠ st.vCur by omega, ↓reduceIte, decide_eq_true_eq, ← hbound]
          exact hcl.hclean e1 s B_u hsg1 hv1
        have hmid_eq : mid =
            if w ≤ 2 * e1.idx.size then
              let e' : SubgroupEntry w := { e1 with ver := v' }
              let stR :=
                if v = v' then { st1 with sgMap := Function.update st1.sgMap sgId (some e') }
                else
                  { st1 with
                      sgMap := Function.update st1.sgMap sgId (some e'),
                      verSgs := Function.update
                        (Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)))
                        v' (sgId :: st1.verSgs v'),
                      verChainCnt := Function.update
                        (Function.update st1.verChainCnt v (st1.verChainCnt v - e1.idx.size))
                        v' (st1.verChainCnt v' + e1.idx.size) }
              (stR, dstOpt, 0)
            else
              match dstOpt with
              | none =>
                let e' : SubgroupEntry w := { e1 with ver := v' }
                let verCnt' :=
                  if v = v' then st1.verChainCnt
                  else Function.update
                    (Function.update st1.verChainCnt v (st1.verChainCnt v - e1.idx.size))
                    v' (st1.verChainCnt v' + e1.idx.size)
                let stR :=
                  { st1 with
                      sgMap := Function.update st1.sgMap sgId (some e'),
                      verSgs := Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)),
                      verChainCnt := verCnt' }
                (stR, some sgId, 0)
              | some _ => drainSgIntoVer sgId v' w st1 dstOpt := by
          dsimp only [mid]; rw [hsg1]
        have hgold_step : ∀ g2 : ℕ,
            g2 + (v - v') * e1.idx.size = effGoldNum st1 v' dstOpt →
            g2 + (if v = v' then 0 else e0.idx.size) ≤ effGoldNum st v' dstOpt := by
          intro g2 hg2
          split_ifs with hvv
          · omega
          · have h1 : d ≤ d * v := Nat.le_mul_of_pos_right _ (by omega)
            have h2 : e1.idx.size ≤ (v - v') * e1.idx.size :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
        by_cases hbig : w ≤ 2 * e1.idx.size
        · have hsp := purifyRelinkKeep_spec hcl.hinv hv_lt1 hv'_le hmem_v1 hsg1 hlive1
          have hst2_eq : st2 = (if v = v' then
              { st1 with sgMap := Function.update st1.sgMap sgId (some { e1 with ver := v' }) }
            else
              { st1 with
                  sgMap := Function.update st1.sgMap sgId (some { e1 with ver := v' }),
                  verSgs := Function.update
                    (Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)))
                    v' (sgId :: st1.verSgs v'),
                  verChainCnt := Function.update
                    (Function.update st1.verChainCnt v (st1.verChainCnt v - e1.idx.size))
                    v' (st1.verChainCnt v' + e1.idx.size) }) := by
            dsimp only [st2]; rw [hmid_eq, ite_eq_left hbig]
          have hdo2_eq : dstOpt2 = dstOpt := by dsimp only [dstOpt2]; rw [hmid_eq, ite_eq_left hbig]
          have hm_eq : m = 0 := by dsimp only [m]; rw [hmid_eq, ite_eq_left hbig]
          rw [hst2_eq, hdo2_eq, hm_eq]
          obtain ⟨hinv2, hpur2, _, hf2, hN2, ht2, hi2, hu2, hbb2, hbe2, h01_2, h10_2, hvd2, hvc2,
            hcf2, hlat2, hvs_o2, hvs_ne2, hvs_eq2, hsg_o2, _, hpl2, hfwd2, hbwd2, hpot2, hgold2,
            hold2, h01c2, h10c2, hfree2⟩ := hsp
          refine ⟨hinv2, hcl.hmem.trans hpur2, hf2.trans hcl.hfull, hN2.trans hcl.hN,
            ht2.trans hcl.ht, hi2.trans hcl.hinit, hu2.trans hcl.huc, hbb2.trans hcl.hbb,
            hbe2.trans hcl.hbe, h01_2.trans hcl.hbv01, h10_2.trans hcl.hbv10,
            hvd2.trans hcl.hvd, hvc2.trans hcl.hvc, hcf2.trans hcl.hcf, hlat2.trans hcl_old.1,
            fun u huv huv' => (hvs_o2 u huv huv').trans (hcl.hvs_other u (by omega)),
            fun hne => by rw [(hvs_ne2 hne).1, hcl_old.2, hsg1]; rfl,
            fun id hid => by
              have hne_id : id ≠ sgId := fun heq => hsg_nrest (heq ▸ hid)
              refine ⟨?_, (hsg_o2 id hne_id).trans (hrest_sg1 id hid)⟩
              by_cases hvv : v = v'
              · simp only [hvv, ↓reduceIte]
                rw [← hvv, hcl_old.2, hsg1]
                exact hsub id (List.mem_cons_of_mem _ hid)
              · rw [(hvs_ne2 hvv).1, hcl_old.2, hsg1]
                exact (listEraseOne_mem_iff hnd_v).mpr
                  ⟨hsub id (List.mem_cons_of_mem _ hid), hne_id⟩,
            fun id e0' he0' hne hnd =>
              ⟨(hsg_o2 id hne).trans ((hcl.hsg_other id hne).trans he0'), hnd⟩,
            fun hpl => hpl2 (hcl_pl hpl),
            fun id0 e0' s0 bu0 he0 hv0 hcond => by
              obtain ⟨e1', he1', hv1', hver1', hp1'⟩ := hcl.hfwd id0 e0' s0 bu0 he0 hv0 hcond
              obtain ⟨e2, he2, hv2, hp2, hver2⟩ := hfwd2 id0 e1' s0 bu0 he1' hv1'
              exact ⟨id0, e2, s0, he2, hv2, hp2.trans hp1', by rw [hver2, hver1']⟩,
            fun id1 e2 s1 bu1 he2 hv2 => by
              obtain ⟨e1', he1', hv1', hp2, hver2⟩ := hbwd2 id1 e2 s1 bu1 he2 hv2
              obtain ⟨e0', he0', hv0', hver0', hp0'⟩ := hcl.hbwd id1 e1' s1 bu1 he1' hv1'
              exact ⟨id1, e0', s1, he0', hv0', hp2.trans hp0'.symm, fun hid => by
                subst id1; rw [hsg1] at he1'; cases he1'; exact hcl.hclean e1 s1 bu1 hsg1 hv1',
                by rw [hver2, hver0']⟩,
            ⟨1, by omega, by omega⟩,
            hgold_step _ hgold2,
            by have := hcl.hold_cnt_le; omega,
            h01c2.trans hcl.hbv01_cnt, h10c2.trans hcl.hbv10_cnt, hfree2.trans hcl.hfree⟩
        · have hsmall : 2 * e1.idx.size < w := by omega
          cases hdo : dstOpt with
          | none =>
            subst hdo
            have hsp := purifyRelinkDst_spec hcl.hinv hv_lt1 hv'_le hmem_v1 hsg1 hsmall hlive1
            have hst2_eq : st2 =
                { st1 with
                    sgMap := Function.update st1.sgMap sgId (some { e1 with ver := v' }),
                    verSgs := Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)),
                    verChainCnt :=
                      if v = v' then st1.verChainCnt
                      else Function.update
                        (Function.update st1.verChainCnt v (st1.verChainCnt v - e1.idx.size))
                        v' (st1.verChainCnt v' + e1.idx.size) } := by
              dsimp only [st2]; rw [hmid_eq, ite_eq_right hbig]
            have hdo2_eq : dstOpt2 = some sgId := by
              dsimp only [dstOpt2]; rw [hmid_eq, ite_eq_right hbig]
            have hm_eq : m = 0 := by dsimp only [m]; rw [hmid_eq, ite_eq_right hbig]
            rw [hst2_eq, hdo2_eq, hm_eq]
            obtain ⟨hinv2, hpur2, _, hf2, hN2, ht2, hi2, hu2, hbb2, hbe2, h01_2, h10_2, hvd2, hvc2,
              hcf2, hlat2, hvs_o2, hvs_v2, hsg_o2, _, hpl2, hfwd2, hbwd2, hpot2, hgold2, hold2,
              h01c2, h10c2, hfree2⟩ := hsp
            refine ⟨hinv2, hcl.hmem.trans hpur2, hf2.trans hcl.hfull, hN2.trans hcl.hN,
              ht2.trans hcl.ht, hi2.trans hcl.hinit, hu2.trans hcl.huc, hbb2.trans hcl.hbb,
              hbe2.trans hcl.hbe, h01_2.trans hcl.hbv01, h10_2.trans hcl.hbv10,
              hvd2.trans hcl.hvd, hvc2.trans hcl.hvc, hcf2.trans hcl.hcf, hlat2.trans hcl_old.1,
              fun u huv _ => (hvs_o2 u huv).trans (hcl.hvs_other u (by omega)),
              fun _ => by rw [hvs_v2, hcl_old.2, hsg1]; rfl,
              fun id hid => by
                have hne_id : id ≠ sgId := fun heq => hsg_nrest (heq ▸ hid)
                refine ⟨?_, (hsg_o2 id hne_id).trans (hrest_sg1 id hid)⟩
                rw [hvs_v2, hcl_old.2, hsg1]
                exact (listEraseOne_mem_iff hnd_v).mpr
                  ⟨hsub id (List.mem_cons_of_mem _ hid), hne_id⟩,
              fun id e0' he0' hne _ =>
                ⟨(hsg_o2 id hne).trans ((hcl.hsg_other id hne).trans he0'),
                  fun heq => hne (Option.some.inj heq).symm⟩,
              fun hpl => hpl2 (hcl_pl hpl),
              fun id0 e0' s0 bu0 he0 hv0 hcond => by
                obtain ⟨e1', he1', hv1', hver1', hp1'⟩ := hcl.hfwd id0 e0' s0 bu0 he0 hv0 hcond
                obtain ⟨e2, he2, hv2, hp2, hver2⟩ := hfwd2 id0 e1' s0 bu0 he1' hv1'
                exact ⟨id0, e2, s0, he2, hv2, hp2.trans hp1', by rw [hver2, hver1']⟩,
              fun id1 e2 s1 bu1 he2 hv2 => by
                obtain ⟨e1', he1', hv1', hp2, hver2⟩ := hbwd2 id1 e2 s1 bu1 he2 hv2
                obtain ⟨e0', he0', hv0', hver0', hp0'⟩ := hcl.hbwd id1 e1' s1 bu1 he1' hv1'
                exact ⟨id1, e0', s1, he0', hv0', hp2.trans hp0'.symm, fun hid => by
                  subst id1; rw [hsg1] at he1'; cases he1'; exact hcl.hclean e1 s1 bu1 hsg1 hv1',
                  by rw [hver2, hver0']⟩,
              ⟨0, by simp, by omega⟩,
              hgold_step _ hgold2,
              by have := hcl.hold_cnt_le; simp only [Option.toList_some, List.length_singleton,
                   Option.toList_none, List.length_nil, Nat.add_zero]; omega,
              h01c2.trans hcl.hbv01_cnt, h10c2.trans hcl.hbv10_cnt, hfree2.trans hcl.hfree⟩
          | some did =>
            subst hdo
            have hmid_dr : mid = drainSgIntoVer sgId v' w st1 (some did) := by
              rw [hmid_eq, ite_eq_right hbig]
            have hst2_eq : st2 = (drainSgIntoVer sgId v' w st1 (some did)).1 := by
              dsimp only [st2]; rw [hmid_dr]
            have hdo2_eq : dstOpt2 = (drainSgIntoVer sgId v' w st1 (some did)).2.1 := by
              dsimp only [dstOpt2]; rw [hmid_dr]
            have hm_eq : m = (drainSgIntoVer sgId v' w st1 (some did)).2.2 := by
              dsimp only [m]; rw [hmid_dr]
            rw [hst2_eq, hdo2_eq, hm_eq]
            have hdr := drainSgIntoVer_spec (fuel := w) hcl.hinv hv_lt1 hv'_le hmem_v1 hsg1
              (by have := h.hw13; omega) (by omega) hlive1
            have hdrop := drainSgIntoVer_pot_drop hcl.hinv hsmall hdr
            refine ⟨hdr.hinv, hcl.hmem.trans hdr.hmem, hdr.hfull.trans hcl.hfull,
              hdr.hN.trans hcl.hN, hdr.ht.trans hcl.ht, hdr.hinit.trans hcl.hinit,
              hdr.huc.trans hcl.huc, hdr.hbb.trans hcl.hbb, hdr.hbe.trans hcl.hbe,
              hdr.hbv01.trans hcl.hbv01, hdr.hbv10.trans hcl.hbv10, hdr.hvd.trans hcl.hvd,
              hdr.hvc.trans hcl.hvc, hdr.hcf.trans hcl.hcf, hdr.hlat.trans hcl_old.1,
              fun u huv huv' => (hdr.hvs_other u huv huv').trans (hcl.hvs_other u (by omega)),
              fun hne => by rw [hdr.hvs_v_ne hne, hcl_old.2, hsg1]; rfl,
              fun id hid => by
                have hne_id : id ≠ sgId := fun heq => hsg_nrest (heq ▸ hid)
                have hmem_id0 : id ∈ st.verSgs v := hsub id (List.mem_cons_of_mem _ hid)
                have hmem_id1 : id ∈ st1.verSgs v := by rw [hcl_old.2, hsg1]; exact hmem_id0
                have hnd_id : (some did : Option ℕ) ≠ some id := fun heq => by
                  simp only [Option.some.injEq] at heq; subst id
                  exact (List.nodup_append.mp h.hnd_all).2.2 did
                    ((mem_allActiveSgIds_iff st did).mpr (Or.inl ⟨v, hv_lt, hmem_id0⟩))
                    did (by simp) rfl
                obtain ⟨e_id, he_id, _, _, _⟩ := (h.hver_sgs v hv_lt).2 id hmem_id0
                have hsg1_id : st1.sgMap id = some e_id := (hrest_sg1 id hid).trans he_id
                refine ⟨?_, (hdr.hsg_other_ver id e_id hsg1_id hne_id hnd_id).trans he_id.symm⟩
                by_cases hvv : v = v'
                · rw [hvv] at hmem_id1 ⊢; exact (hdr.hvs_v'_keep id hmem_id1 hne_id).1
                · rw [hdr.hvs_v_ne hvv, hcl_old.2, hsg1]
                  exact (listEraseOne_mem_iff hnd_v).mpr ⟨hmem_id0, hne_id⟩,
              fun id e0' he0' hne hnd => by
                have hsg1_id : st1.sgMap id = some e0' := (hcl.hsg_other id hne).trans he0'
                have hsg2_id := hdr.hsg_other_ver id e0' hsg1_id hne hnd
                refine ⟨hsg2_id, fun hdo2 => ?_⟩
                have hnd_id2 : (allActiveSgIds (drainSgIntoVer sgId v' w st1 (some did)).1 ++
                    (some id).toList).Nodup := by
                  rw [← hdo2]; exact hdr.hinv.hnd_all
                have hact_id : id ∈ allActiveSgIds st := by
                  rcases List.mem_append.mp ((h.hdom id).mpr (by simp [he0'])) with ha | hex
                  · exact ha
                  · simp only [Option.toList_some, List.mem_singleton] at hex
                    exact absurd (by rw [hex]) hnd
                rcases (mem_allActiveSgIds_iff st id).mp hact_id with ⟨u, hu, hmu⟩ | hcf | hlat
                · have hne_did : did ≠ id := fun heq => hnd (by rw [heq])
                  have hmu2 : id ∈ (drainSgIntoVer sgId v' w st1 (some did)).1.verSgs u := by
                    by_cases huv : u = v
                    · subst u
                      by_cases hvv : v = v'
                      · subst v'
                        have hmu1 : id ∈ st1.verSgs v := by rw [hcl_old.2, hsg1]; exact hmu
                        exact (hdr.hvs_v'_keep id hmu1 hne).1
                      · rw [hdr.hvs_v_ne hvv, hcl_old.2, hsg1]
                        exact (listEraseOne_mem_iff hnd_v).mpr ⟨hmu, hne⟩
                    · by_cases huv' : u = v'
                      · subst u
                        have hmu1 : id ∈ st1.verSgs v' := by
                          rw [hcl.hvs_other v' (by omega)]; exact hmu
                        exact (hdr.hvs_v'_keep id hmu1 hne).1
                      · rw [hdr.hvs_other u huv huv', hcl.hvs_other u (by omega)]; exact hmu
                  exact (List.nodup_append.mp hnd_id2).2.2 id
                    ((mem_allActiveSgIds_iff _ id).mpr
                      (Or.inl ⟨u, by rw [hdr.hvc, hcl.hvc]; exact hu, hmu2⟩))
                    id (by simp) rfl
                · exact (List.nodup_append.mp hnd_id2).2.2 id
                    ((mem_allActiveSgIds_iff _ id).mpr
                      (Or.inr (Or.inl (by rw [hdr.hcf, hcl.hcf]; exact hcf))))
                    id (by simp) rfl
                · exact (List.nodup_append.mp hnd_id2).2.2 id
                    ((mem_allActiveSgIds_iff _ id).mpr
                      (Or.inr (Or.inr (by rw [hdr.hlat, hcl_old.1]; exact hlat))))
                    id (by simp) rfl,
              fun hpl => hdr.hpl_wf (hcl_pl hpl),
              fun id0 e0' s0 bu0 he0 hv0 hcond => by
                obtain ⟨e1', he1', hv1', hver1', hp1'⟩ := hcl.hfwd id0 e0' s0 bu0 he0 hv0 hcond
                obtain ⟨id2, e2, s2, he2, hv2, hp2, hver2⟩ :=
                  hdr.hchain_fwd id0 e1' s0 bu0 he1' hv1'
                exact ⟨id2, e2, s2, he2, hv2, hp2.trans hp1', by rw [hver2, hver1']⟩,
              fun id2 e2 s2 bu2 he2 hv2 => by
                obtain ⟨id1, e1', s1, he1', hv1', hp2, hver2⟩ :=
                  hdr.hchain_bwd id2 e2 s2 bu2 he2 hv2
                obtain ⟨e0', he0', hv0', hver0', hp0'⟩ := hcl.hbwd id1 e1' s1 bu2 he1' hv1'
                exact ⟨id1, e0', s1, he0', hv0', hp2.trans hp0'.symm, fun hid => by
                  subst id1; rw [hsg1] at he1'; cases he1'; exact hcl.hclean e1 s1 bu2 hsg1 hv1',
                  by rw [hver2, hver0']⟩,
              ⟨0, by simp, by omega⟩,
              hgold_step _ hdr.heff_gold,
              by have := hdr.hold_cnt; have := hcl.hold_cnt_le; omega,
              hdr.hbv01_cnt.trans hcl.hbv01_cnt, hdr.hbv10_cnt.trans hcl.hbv10_cnt,
              hdr.hfree.trans hcl.hfree⟩
    obtain ⟨hinv2, hmem2, hf2, hN2, ht2, hi2, hu2, hbb2, hbe2, h01_2, h10_2, hvd2, hvc2, hcf2,
      hlat2, hvs_o2, hvs_v2, hrest2, hother2, hpl2, hfwd2, hbwd2, ⟨b0, hb0_le, hpot2⟩, hgold2,
      hold2, h01c2, h10c2, hfree2⟩ := hmid_spec
    have hrec := ih hinv2 (by rw [hi2]; exact hinit_bd) (by rw [hvc2]; exact hv_lt)
      (by rw [hvd2]; exact hbound) hnd_rest (fun id hid => (hrest2 id hid).1)
    have hrest_chains2 : sgListChains st2.sgMap rest = sgListChains st.sgMap rest :=
      sgListChains_congr fun id hid => (hrest2 id hid).2
    have hbody_eq : purifySgList v v' bound (sgId :: rest) st dstOpt =
        let r := purifySgList v v' bound rest st2 dstOpt2
        (r.1, r.2.1, 1 + d + m + r.2.2) := rfl
    rw [hbody_eq]
    obtain ⟨b1, hb1_le, hpot_rec⟩ := hrec.hcost
    have hnd_v := verSgs_nodup h hv_lt
    refine
      { hinv := hrec.hinv, hfull := hrec.hfull.trans hf2, hN := hrec.hN.trans hN2,
        ht := hrec.ht.trans ht2, hinit := hrec.hinit.trans hi2, huc := hrec.huc.trans hu2,
        hbb := hrec.hbb.trans hbb2, hbe := hrec.hbe.trans hbe2, hbv01 := hrec.hbv01.trans h01_2,
        hbv10 := hrec.hbv10.trans h10_2, hvd := hrec.hvd.trans hvd2, hvc := hrec.hvc.trans hvc2,
        hcf := hrec.hcf.trans hcf2, hlat := hrec.hlat.trans hlat2, hmem := hmem2.trans hrec.hmem,
        hvs_other := fun u huv huv' => (hrec.hvs_other u huv huv').trans (hvs_o2 u huv huv'),
        hvs_v_ne := fun hne id => by
          rw [hrec.hvs_v_ne hne id, hvs_v2 hne, listEraseOne_mem_iff hnd_v, List.mem_cons]
          tauto,
        hsg_other_ver := fun id e0' he0' hnm hnd => by
          have hne : id ≠ sgId := fun heq => hnm (by simp [heq])
          have hnm_rest : id ∉ rest := fun hm => hnm (List.mem_cons_of_mem _ hm)
          obtain ⟨hsg2_id, hnd2⟩ := hother2 id e0' he0' hne hnd
          exact hrec.hsg_other_ver id e0' hsg2_id hnm_rest hnd2,
        hpl_wf := fun hpl => hrec.hpl_wf (hpl2 hpl),
        hchain_fwd := fun id0 e0' s0 bu0 he0 hv0 hcond => by
          have hcond2 : id0 ≠ sgId ∨ bu0 < bound := by
            rcases hcond with hnm | hlt
            · left; exact fun heq => hnm (by simp [heq])
            · exact Or.inr hlt
          obtain ⟨id1, e1, s1, he1, hv1, hp1, hver1⟩ := hfwd2 id0 e0' s0 bu0 he0 hv0 hcond2
          have hid1_rest : id1 ∈ rest ↔ id0 ∈ rest := by
            constructor
            · intro hm1
              have hsg0_id1 : st.sgMap id1 = some e1 := ((hrest2 id1 hm1).2).symm.trans he1
              obtain ⟨id0', e0'', s0', he0'', hv0'', hp0'', _, _⟩ :=
                hbwd2 id1 e1 s1 bu0 he1 hv1
              have h1 := (h.hwf id0 e0' s0 bu0 he0 hv0).2.2.2.2.1 id0' e0'' s0' bu0 he0'' hv0''
                (hp0''.symm.trans hp1)
              have h2 := (h.hwf id0' e0'' s0' bu0 he0'' hv0'').2.2.2.2.1 id1 e1 s1 bu0 hsg0_id1 hv1
                hp0''
              rw [h1.1.symm.trans h2.1.symm]; exact hm1
            · intro hm0
              have he1_id0 : st2.sgMap id0 = some e0' := (hrest2 id0 hm0).2.trans he0
              have hu := (hinv2.hwf id0 e0' s0 bu0 he1_id0 hv0).2.2.2.2.1 id1 e1 s1 bu0 he1 hv1 hp1
              rw [hu.1]; exact hm0
          have hcond_rec : id1 ∉ rest ∨ bu0 < bound := by
            rcases hcond with hnm | hlt
            · left; rw [hid1_rest]; exact fun hm => hnm (List.mem_cons_of_mem _ hm)
            · exact Or.inr hlt
          obtain ⟨id2, e2, s2, he2, hv2, hp2, hver2⟩ :=
            hrec.hchain_fwd id1 e1 s1 bu0 he1 hv1 hcond_rec
          refine ⟨id2, e2, s2, he2, hv2, hp2.trans hp1, ?_⟩
          rw [hver2, hver1]; simp only [hid1_rest]
          by_cases h1 : id0 ∈ rest
          · simp [h1]
          · by_cases h2 : id0 = sgId <;> simp [h1, h2],
        hchain_bwd := fun id2 e2 s2 bu2 he2 hv2 => by
          obtain ⟨id1, e1, s1, he1, hv1, hp2, hbd2, hver2⟩ :=
            hrec.hchain_bwd id2 e2 s2 bu2 he2 hv2
          obtain ⟨id0, e0', s0, he0', hv0', hp1, hbd1, hver1⟩ :=
            hbwd2 id1 e1 s1 bu2 he1 hv1
          have hid1_rest : id1 ∈ rest ↔ id0 ∈ rest := by
            constructor
            · intro hm1
              have hsg0_id1 : st.sgMap id1 = some e1 := ((hrest2 id1 hm1).2).symm.trans he1
              have h1 := (h.hwf id0 e0' s0 bu2 he0' hv0').2.2.2.2.1 id1 e1 s1 bu2 hsg0_id1 hv1 hp1
              rw [h1.1.symm]; exact hm1
            · intro hm0
              have he1_id0 : st2.sgMap id0 = some e0' := (hrest2 id0 hm0).2.trans he0'
              have hu := (hinv2.hwf id0 e0' s0 bu2 he1_id0 hv0').2.2.2.2.1 id1 e1 s1 bu2 he1 hv1 hp1
              rw [hu.1]; exact hm0
          refine ⟨id0, e0', s0, he0', hv0', hp2.trans hp1, fun hm => ?_, ?_⟩
          · rcases List.mem_cons.mp hm with rfl | hmr
            · exact hbd1 rfl
            · exact hbd2 (hid1_rest.mpr hmr)
          · rw [hver2, hver1]; simp only [hid1_rest]
            by_cases h1 : id0 ∈ rest
            · simp [h1]
            · by_cases h2 : id0 = sgId <;> simp [h1, h2],
        hcost := ⟨b0 + b1, by
            rw [hhead_chains]; rw [hrest_chains2] at hb1_le
            have hmul : (b0 + b1) * w = b0 * w + b1 * w := by ring
            omega,
          by dsimp only; omega⟩,
        hgold := by
          have hg1 := hrec.hgold
          rw [hrest_chains2] at hg1
          rw [hhead_chains]; dsimp only
          split_ifs at hg1 hgold2 ⊢ <;> omega,
        hold_cnt := le_trans hrec.hold_cnt hold2,
        hbv01_cnt := hrec.hbv01_cnt.trans h01c2,
        hbv10_cnt := hrec.hbv10_cnt.trans h10c2,
        hfree := hrec.hfree.trans hfree2 }

/-! ## Section 3: `purifyVersions` Specification -/

/-- Bundled post-condition of `purifyVersions v' v rem st dstOpt`. -/
structure PurifyVersionsPost (w maxBu v' v rem : ℕ)
    (st : DynBlockState w) (dstOpt : Option ℕ)
    (st' : DynBlockState w) (dstOpt' : Option ℕ) (cost : ℕ) : Prop where
  hinv : SgStoreInv w st' maxBu dstOpt' v'
  hfull : st'.fullInit = st.fullInit
  hN : st'.numBlocks = st.numBlocks
  ht : st'.threshold = st.threshold
  hinit : st'.initVal = st.initVal
  huc : st'.useChain = st.useChain
  hbb : st'.bvBase = st.bvBase
  hbe : st'.bvEnd = st.bvEnd
  hbv01 : st'.bv01 = st.bv01
  hbv10 : st'.bv10 = st.bv10
  hvd : st'.verDict = st.verDict
  hvc : st'.vCur = st.vCur
  hcf : st'.curFull = st.curFull
  hlat : st'.latestSg = st.latestSg
  hmem : PurMemRel st st'
  hvs_lt : ∀ u < v', st'.verSgs u = st.verSgs u
  hvs_empty : ∀ u, v ≤ u → u < v + rem → u ≠ v' → st'.verSgs u = []
  hpl_wf : PurLiveWf w st maxBu v' → PurLiveWf w st' maxBu v'
  hchain_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
    ((v ≤ e0.ver ∧ e0.ver < v + rem) → bu0 < st.verDict.minbound e0.ver) →
    ∃ id1 e1 s1, st'.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
      e1.partner s1 = e0.partner s0 ∧
      e1.ver = if v ≤ e0.ver ∧ e0.ver < v + rem then v' else e0.ver
  hchain_bwd : ∀ id1 e1 (s1 : Fin w) bu1, st'.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
    ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
      e1.partner s1 = e0.partner s0 ∧
      ((v ≤ e0.ver ∧ e0.ver < v + rem) → bu1 < st.verDict.minbound e0.ver) ∧
      e1.ver = if v ≤ e0.ver ∧ e0.ver < v + rem then v' else e0.ver
  hcost : ∃ bigCnt : ℕ,
    bigCnt * w ≤ 2 * (Finset.range rem).sum (fun i => sgListChains st.sgMap (st.verSgs (v + i))) ∧
    cost + purPotNoGold w st' dstOpt' ≤ rem + bigCnt + purPotNoGold w st dstOpt
  hgold : effGoldNum st' v' dstOpt' +
      (Finset.range rem).sum (fun i =>
        if v + i = v' then 0 else sgListChains st.sgMap (st.verSgs (v + i))) ≤
    effGoldNum st v' dstOpt
  hold_cnt : oldSubgroups st' + dstOpt'.toList.length ≤ oldSubgroups st + dstOpt.toList.length
  hbv01_cnt : activeBv01Count st' = activeBv01Count st
  hbv10_cnt : activeBv10Count st' = activeBv10Count st
  hfree : dynFreeBlocks st' = dynFreeBlocks st

/-- Complete specification of `purifyVersions v' v rem st dstOpt` for `v' ≤ v` and
`v + rem ≤ st.vCur` (requiring `dstOpt = none` when `v = v'`). -/
theorem purifyVersions_spec {w maxBu v' v rem : ℕ} {dstOpt : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu dstOpt v') (hinit_bd : st.initVal < 2 ^ w)
    (hv'_le : v' ≤ v) (hhi : v + rem ≤ st.vCur)
    (hnone_eq : v = v' → dstOpt = none) :
    let r := purifyVersions v' v rem st dstOpt
    PurifyVersionsPost w maxBu v' v rem st dstOpt r.1 r.2.1 r.2.2 := by
  induction rem generalizing v st dstOpt with
  | zero =>
    rw [purifyVersions_zero]
    exact
      { hinv := h, hfull := rfl, hN := rfl, ht := rfl, hinit := rfl, huc := rfl, hbb := rfl,
        hbe := rfl, hbv01 := rfl, hbv10 := rfl, hvd := rfl, hvc := rfl, hcf := rfl, hlat := rfl,
        hmem := PurMemRel.refl st, hvs_lt := fun _ _ => rfl,
        hvs_empty := fun _ h1 h2 => by omega, hpl_wf := id,
        hchain_fwd := fun id0 e0 s0 bu0 hsg0 hv0 _ =>
          ⟨id0, e0, s0, hsg0, hv0, rfl, by
            simp only [show ¬(v ≤ e0.ver ∧ e0.ver < v + 0) by omega, ↓reduceIte]⟩,
        hchain_bwd := fun id1 e1 s1 bu1 hsg1 hv1 =>
          ⟨id1, e1, s1, hsg1, hv1, rfl, fun hm => by omega,
            by simp only [show ¬(v ≤ e1.ver ∧ e1.ver < v + 0) by omega, ↓reduceIte]⟩,
        hcost := ⟨0, by simp, by simp⟩, hgold := by simp, hold_cnt := le_rfl,
        hbv01_cnt := rfl, hbv10_cnt := rfl, hfree := rfl }
  | succ rem ih =>
    have hv_lt : v < st.vCur := by omega
    have hnd_v : (st.verSgs v).Nodup := verSgs_nodup h hv_lt
    have h1 := purifySgList_spec h hinit_bd hv_lt hv'_le rfl hnd_v (fun _ hm => hm)
    set p1 := purifySgList v v' (st.verDict.minbound v) (st.verSgs v) st dstOpt
    set st1 := p1.1
    set dstOpt1 := p1.2.1
    set c1 := p1.2.2
    have hrec := ih (v := v + 1) h1.hinv (by rw [h1.hinit]; exact hinit_bd) (by omega)
      (by rw [h1.hvc]; omega) (fun heq => by omega)
    have hbody_eq : purifyVersions v' v (rem + 1) st dstOpt =
        let r := purifyVersions v' (v + 1) rem st1 dstOpt1
        (r.1, r.2.1, 1 + c1 + r.2.2) := rfl
    rw [hbody_eq]
    have hmem_v_iff : ∀ id0 e0, st.sgMap id0 = some e0 → (id0 ∈ st.verSgs v ↔ e0.ver = v) := by
      intro id0 e0 hsg0
      constructor
      · intro hm
        obtain ⟨e', he', _, hver, _⟩ := (h.hver_sgs v hv_lt).2 id0 hm
        rw [hsg0] at he'; cases he'; exact hver
      · intro hver
        have hdom := (h.hdom id0).mpr (by simp [hsg0])
        rw [List.mem_append, mem_allActiveSgIds_iff] at hdom
        rcases hdom with (⟨u, hu, hmu⟩ | hcf | hlat) | hex
        · obtain ⟨e', he', _, hu_ver, _⟩ := (h.hver_sgs u hu).2 id0 hmu
          rw [hsg0] at he'; cases he'; rw [← hu_ver, hver] at hmu; exact hmu
        · obtain ⟨e', he', _, hu_ver, _⟩ := h.hcur_full id0 hcf
          rw [hsg0] at he'; cases he'; omega
        · obtain ⟨e', he', _, hu_ver, _, _⟩ := h.hlatest id0 hlat
          rw [hsg0] at he'; cases he'; omega
        · cases hdo : dstOpt with
          | none => rw [hdo] at hex; simp at hex
          | some did =>
            rw [hdo] at hex; simp only [Option.toList_some, List.mem_singleton] at hex; subst hex
            obtain ⟨_, e', he', _, hu_ver, _, _⟩ := h.hextra id0 hdo
            rw [hsg0] at he'; cases he'
            have hvv : v = v' := by omega
            rw [hnone_eq hvv] at hdo; simp at hdo
    have hhi_chains : ∀ i < rem,
        sgListChains st1.sgMap (st1.verSgs (v + 1 + i)) =
        sgListChains st.sgMap (st.verSgs (v + 1 + i)) := by
      intro i hi_lt
      have huv : v + 1 + i ≠ v := by omega
      have huv' : v + 1 + i ≠ v' := by omega
      rw [h1.hvs_other _ huv huv']
      refine sgListChains_congr fun id hid => ?_
      have hult : v + 1 + i < st.vCur := by omega
      obtain ⟨e_id, he_id, _, _, _⟩ := (h.hver_sgs (v + 1 + i) hult).2 id hid
      have hnm_v : id ∉ st.verSgs v := verSgs_disj h hv_lt hult (Ne.symm huv) hid
      have hnd_id : dstOpt ≠ some id := fun hdo =>
        (List.nodup_append.mp h.hnd_all).2.2 id
          ((mem_allActiveSgIds_iff st id).mpr (Or.inl ⟨v + 1 + i, hult, hid⟩))
          id (by simp [hdo]) rfl
      exact (h1.hsg_other_ver id e_id he_id hnm_v hnd_id).trans he_id.symm
    have hsum_shift :
        (Finset.range (rem + 1)).sum (fun i => sgListChains st.sgMap (st.verSgs (v + i))) =
          sgListChains st.sgMap (st.verSgs v) +
            (Finset.range rem).sum (fun i => sgListChains st1.sgMap (st1.verSgs (v + 1 + i))) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hhi_chains i (Finset.mem_range.mp hi), show v + (i + 1) = v + 1 + i by omega]
    have hgold_shift :
        (Finset.range (rem + 1)).sum (fun i =>
          if v + i = v' then 0 else sgListChains st.sgMap (st.verSgs (v + i))) =
          (if v = v' then 0 else sgListChains st.sgMap (st.verSgs v)) +
            (Finset.range rem).sum (fun i =>
              if v + 1 + i = v' then 0
              else sgListChains st1.sgMap (st1.verSgs (v + 1 + i))) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hhi_chains i (Finset.mem_range.mp hi), show v + (i + 1) = v + 1 + i by omega]
    obtain ⟨b1, hb1_le, hpot1⟩ := h1.hcost
    obtain ⟨b2, hb2_le, hpot2⟩ := hrec.hcost
    refine
      { hinv := hrec.hinv, hfull := hrec.hfull.trans h1.hfull, hN := hrec.hN.trans h1.hN,
        ht := hrec.ht.trans h1.ht, hinit := hrec.hinit.trans h1.hinit,
        huc := hrec.huc.trans h1.huc, hbb := hrec.hbb.trans h1.hbb, hbe := hrec.hbe.trans h1.hbe,
        hbv01 := hrec.hbv01.trans h1.hbv01, hbv10 := hrec.hbv10.trans h1.hbv10,
        hvd := hrec.hvd.trans h1.hvd, hvc := hrec.hvc.trans h1.hvc, hcf := hrec.hcf.trans h1.hcf,
        hlat := hrec.hlat.trans h1.hlat, hmem := h1.hmem.trans hrec.hmem,
        hvs_lt := fun u hu => (hrec.hvs_lt u hu).trans (h1.hvs_other u (by omega) (by omega)),
        hvs_empty := fun u hu1 hu2 huv' => by
          by_cases huv : u = v
          · subst u
            have h1_empty : st1.verSgs v = [] := List.eq_nil_iff_forall_not_mem.mpr fun id hm =>
              ((h1.hvs_v_ne huv' id).mp hm).2 ((h1.hvs_v_ne huv' id).mp hm).1
            have hrec_eq :
                (purifyVersions v' (v + 1) rem st1 dstOpt1).1.verSgs v = [] := by
              -- `v < v + 1`: prove directly via `hrec.hchain_bwd` since `st1.verSgs v = []`.
              -- Any `id ∈ r.verSgs v` has `e2.ver = v` and `0 < e2.idx.size`, so `∃ s2 bu2`,
              -- then `hrec.hchain_bwd` gives `e1.ver = v`, so `id1 ∈ st1.verSgs v = []`.
              refine List.eq_nil_iff_forall_not_mem.mpr fun id2 hm2 => ?_
              obtain ⟨e2, he2, he2_inv, he2_ver, he2_pos⟩ :=
                (hrec.hinv.hver_sgs v (by rw [hrec.hvc, h1.hvc]; exact hv_lt)).2 id2 hm2
              have hfm_ne : e2.idx.findMax ≠ none := fun hnone => by
                have := (DynamicSubgroup.findMax_none_iff_size_zero he2_inv.1).mp hnone; omega
              cases hfm : e2.idx.findMax with
              | none => exact absurd hfm hfm_ne
              | some p =>
                rcases p with ⟨s2, bu2⟩
                have hv2 := ((DynamicSubgroup.findMax_spec he2_inv.1).2 s2 bu2 hfm).1
                obtain ⟨id1, e1, s1, he1, _, _, _, hver_eq⟩ :=
                  hrec.hchain_bwd id2 e2 s2 bu2 he2 hv2
                rw [he2_ver] at hver_eq
                have he1_ver : e1.ver = v := by
                  split_ifs at hver_eq with hr
                  · exact absurd hver_eq huv'
                  · exact hver_eq.symm
                have hdom1 := (h1.hinv.hdom id1).mpr (by simp [he1])
                rw [List.mem_append, mem_allActiveSgIds_iff] at hdom1
                rcases hdom1 with (⟨u1, hu1, hmu1⟩ | hcf1 | hlat1) | hex1
                · obtain ⟨e1', he1', _, hu1_ver, _⟩ := (h1.hinv.hver_sgs u1 hu1).2 id1 hmu1
                  rw [he1] at he1'; cases he1'
                  have hu1_eq : u1 = v := by omega
                  rw [hu1_eq, h1_empty] at hmu1; simp at hmu1
                · obtain ⟨e1', he1', _, hu1_ver, _⟩ := h1.hinv.hcur_full id1 hcf1
                  rw [he1] at he1'; cases he1'; rw [h1.hvc] at hu1_ver; omega
                · obtain ⟨e1', he1', _, hu1_ver, _, _⟩ := h1.hinv.hlatest id1 hlat1
                  rw [he1] at he1'; cases he1'; rw [h1.hvc] at hu1_ver; omega
                · cases hdo1 : p1.2.1 with
                  | none => rw [hdo1] at hex1; simp at hex1
                  | some did1 =>
                    rw [hdo1] at hex1; simp only [Option.toList_some, List.mem_singleton] at hex1
                    subst hex1
                    obtain ⟨_, e1', he1', _, hu1_ver, _, _⟩ := h1.hinv.hextra id1 hdo1
                    rw [he1] at he1'; cases he1'; omega
            exact hrec_eq
          · exact hrec.hvs_empty u (by omega) (by omega) huv',
        hpl_wf := fun hpl => hrec.hpl_wf (h1.hpl_wf hpl),
        hchain_fwd := fun id0 e0 s0 bu0 hsg0 hv0 hcond => by
          have hcond1 : id0 ∉ st.verSgs v ∨ bu0 < st.verDict.minbound v := by
            by_cases hm : id0 ∈ st.verSgs v
            · right
              have hev : e0.ver = v := (hmem_v_iff id0 e0 hsg0).mp hm
              rw [← hev]; exact hcond ⟨by omega, by omega⟩
            · exact Or.inl hm
          obtain ⟨id1, e1, s1, hsg1, hv1, hp1, hver1⟩ :=
            h1.hchain_fwd id0 e0 s0 bu0 hsg0 hv0 hcond1
          have hcond_rec : (v + 1 ≤ e1.ver ∧ e1.ver < v + 1 + rem) →
              bu0 < st1.verDict.minbound e1.ver := by
            intro hr1
            rw [hver1] at hr1 ⊢
            by_cases hm : id0 ∈ st.verSgs v
            · simp only [hm, ↓reduceIte] at hr1; omega
            · simp only [hm, ↓reduceIte] at hr1 ⊢
              rw [h1.hvd]; exact hcond ⟨by omega, by omega⟩
          obtain ⟨id2, e2, s2, hsg2, hv2, hp2, hver2⟩ :=
            hrec.hchain_fwd id1 e1 s1 bu0 hsg1 hv1 hcond_rec
          refine ⟨id2, e2, s2, hsg2, hv2, hp2.trans hp1, ?_⟩
          rw [hver2, hver1]
          by_cases hm : id0 ∈ st.verSgs v
          · have hev : e0.ver = v := (hmem_v_iff id0 e0 hsg0).mp hm
            simp only [hm, ↓reduceIte, show ¬(v + 1 ≤ v' ∧ v' < v + 1 + rem) by omega,
              show v ≤ e0.ver ∧ e0.ver < v + (rem + 1) by omega, and_self]
          · have hne : e0.ver ≠ v := fun heq => hm ((hmem_v_iff id0 e0 hsg0).mpr heq)
            simp only [hm, ↓reduceIte]
            by_cases hr : v + 1 ≤ e0.ver ∧ e0.ver < v + 1 + rem
            · simp only [hr, and_self, ↓reduceIte,
                show v ≤ e0.ver ∧ e0.ver < v + (rem + 1) by omega]
            · simp only [hr, ↓reduceIte,
                show ¬(v ≤ e0.ver ∧ e0.ver < v + (rem + 1)) by omega],
        hchain_bwd := fun id2 e2 s2 bu2 hsg2 hv2 => by
          obtain ⟨id1, e1, s1, hsg1, hv1, hp2, hbd2, hver2⟩ :=
            hrec.hchain_bwd id2 e2 s2 bu2 hsg2 hv2
          obtain ⟨id0, e0, s0, hsg0, hv0, hp1, hbd1, hver1⟩ :=
            h1.hchain_bwd id1 e1 s1 bu2 hsg1 hv1
          refine ⟨id0, e0, s0, hsg0, hv0, hp2.trans hp1, fun hr => ?_, ?_⟩
          · by_cases hev : e0.ver = v
            · rw [hev]; exact hbd1 ((hmem_v_iff id0 e0 hsg0).mpr hev)
            · have hnm : id0 ∉ st.verSgs v := fun hm => hev ((hmem_v_iff id0 e0 hsg0).mp hm)
              have he1v : e1.ver = e0.ver := by rw [hver1]; simp [hnm]
              have hlt := hbd2 (by rw [he1v]; omega)
              rw [h1.hvd, he1v] at hlt; exact hlt
          · rw [hver2, hver1]
            by_cases hm : id0 ∈ st.verSgs v
            · have hev : e0.ver = v := (hmem_v_iff id0 e0 hsg0).mp hm
              simp only [hm, ↓reduceIte, show ¬(v + 1 ≤ v' ∧ v' < v + 1 + rem) by omega,
                show v ≤ e0.ver ∧ e0.ver < v + (rem + 1) by omega, and_self]
            · have hne : e0.ver ≠ v := fun heq => hm ((hmem_v_iff id0 e0 hsg0).mpr heq)
              simp only [hm, ↓reduceIte]
              by_cases hr : v + 1 ≤ e0.ver ∧ e0.ver < v + 1 + rem
              · simp only [hr, and_self, ↓reduceIte,
                  show v ≤ e0.ver ∧ e0.ver < v + (rem + 1) by omega]
              · simp only [hr, ↓reduceIte,
                  show ¬(v ≤ e0.ver ∧ e0.ver < v + (rem + 1)) by omega],
        hcost := ⟨b1 + b2, by
            rw [hsum_shift]
            dsimp only [st1, dstOpt1, c1]
            have hmul : (b1 + b2) * w = b1 * w + b2 * w := by ring
            omega,
          by dsimp only [st1, dstOpt1, c1]; omega⟩,
        hgold := by
          have := h1.hgold; have := hrec.hgold
          rw [hgold_shift]; dsimp only [st1, dstOpt1, c1]; omega,
        hold_cnt := le_trans hrec.hold_cnt h1.hold_cnt,
        hbv01_cnt := hrec.hbv01_cnt.trans h1.hbv01_cnt,
        hbv10_cnt := hrec.hbv10_cnt.trans h1.hbv10_cnt,
        hfree := hrec.hfree.trans h1.hfree }

/-! ## Section 4: `purifyState` Specification -/

/-- Total chains in old versions (`oldChains st`) is bounded by `st.threshold` (each chain owns
a distinct partner block `B_w < st.threshold`). -/
theorem oldChains_le_threshold {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) :
    oldChains st ≤ st.threshold := by
  set oldIds := (List.range st.vCur).flatMap st.verSgs
  have hold_nd : oldIds.Nodup := by
    have hnd := h.hnd_all
    simp only [allActiveSgIds_eq] at hnd
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1
  have hmem_old : ∀ id ∈ oldIds, ∃ e, st.sgMap id = some e ∧ e.Inv := by
    intro id hid
    obtain ⟨v, hv, hmv⟩ := List.mem_flatMap.mp hid
    obtain ⟨e, he, hi, _, _⟩ := (h.hver_sgs v (List.mem_range.mp hv)).2 id hmv
    exact ⟨e, he, hi⟩
  have hlist_add : ∀ l₁ l₂ : List ℕ,
      sgListChains st.sgMap (l₁ ++ l₂) = sgListChains st.sgMap l₁ + sgListChains st.sgMap l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons a r ih => simp [ih, Nat.add_assoc]
  have hold_eq : oldChains st = sgListChains st.sgMap oldIds := by
    unfold oldIds; simp only [oldChains_eq]
    have haux : ∀ n, (Finset.range n).sum (fun v => sgListChains st.sgMap (st.verSgs v)) =
        sgListChains st.sgMap ((List.range n).flatMap st.verSgs) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hlist_add, ih]
    exact haux st.vCur
  set Ppred : ℕ × Fin w → Bool := fun p =>
    match st.sgMap p.1 with | none => false | some e => (e.idx.vals p.2).isSome
  set Pset := (oldIds.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true
  have hPcard : Pset.card = sgListChains st.sgMap oldIds := by
    have haux : ∀ l : List ℕ, l.Nodup → (∀ id ∈ l, ∃ e, st.sgMap id = some e ∧ e.Inv) →
        ((l.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true).card =
          sgListChains st.sgMap l := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a r ih =>
        intro hnd hmem
        obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
        obtain ⟨ea, hea, hea_inv⟩ := hmem a (by simp)
        have hdisj : Disjoint
            (({a} ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true)
            ((r.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true) := by
          refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
          have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
          have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
          rw [Finset.mem_singleton] at h1; rw [List.mem_toFinset] at h2
          exact han (h1 ▸ h2)
        have hunion : ((a :: r).toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter
              (fun p => Ppred p = true) =
            (({a} ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true) ∪
            ((r.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true) := by
          ext p; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_filter,
            Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
            and_true]
          tauto
        have hhead_card :
            (({a} ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true).card =
              ea.idx.size := by
          rw [DynamicSubgroup.size_eq_card hea_inv.1]
          refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
            (fun s hs => ?_)
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
              Finset.mem_univ, and_true] at hp ⊢
            rcases hp with ⟨rfl, hp⟩; simpa [Ppred, hea] using hp
          · have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
            have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
            rw [Finset.mem_singleton] at h1 h2
            exact Prod.ext (h1.trans h2.symm) heq
          · refine ⟨(a, s), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            simp [Ppred, hea, hs]
        rw [hunion, Finset.card_union_of_disjoint hdisj, hhead_card,
          ih hnd' (fun id hid => hmem id (List.mem_cons_of_mem _ hid))]
        simp [hea]
    exact haux oldIds hold_nd hmem_old
  rw [hold_eq, ← hPcard]
  have hle := Finset.card_le_card_of_injOn (s := Pset) (t := Finset.range st.threshold)
    (f := fun p => match st.sgMap p.1 with | none => 0 | some e => e.partner p.2)
    (fun p hp => by
      have hp' := Finset.mem_coe.mp hp
      simp only [Pset, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
        and_true] at hp'
      obtain ⟨e, he, _⟩ := hmem_old p.1 hp'.1
      have his : (e.idx.vals p.2).isSome = true := by simpa [Ppred, he] using hp'.2
      cases hv : e.idx.vals p.2 with
      | none => rw [hv] at his; simp at his
      | some bu =>
        simp only [Finset.mem_coe, Finset.mem_range, he]
        exact (h.hwf p.1 e p.2 bu he hv).1)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hp₁' := Finset.mem_coe.mp hp₁
      have hp₂' := Finset.mem_coe.mp hp₂
      simp only [Pset, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
        and_true] at hp₁' hp₂'
      obtain ⟨e₁, he₁, _⟩ := hmem_old p₁.1 hp₁'.1
      obtain ⟨e₂, he₂, _⟩ := hmem_old p₂.1 hp₂'.1
      have hs₁ : (e₁.idx.vals p₁.2).isSome = true := by simpa [Ppred, he₁] using hp₁'.2
      have hs₂ : (e₂.idx.vals p₂.2).isSome = true := by simpa [Ppred, he₂] using hp₂'.2
      cases hv₁ : e₁.idx.vals p₁.2 with
      | none => rw [hv₁] at hs₁; simp at hs₁
      | some bu₁ =>
        cases hv₂ : e₂.idx.vals p₂.2 with
        | none => rw [hv₂] at hs₂; simp at hs₂
        | some bu₂ =>
          simp only [he₁, he₂] at heq
          obtain ⟨h1, h2⟩ := (h.hwf p₁.1 e₁ p₁.2 bu₁ he₁ hv₁).2.2.2.2.1 p₂.1 e₂ p₂.2 bu₂ he₂ hv₂
            heq.symm
          exact Prod.ext h1.symm h2.symm)
  simpa using hle

end Papers.arxiv_1803_09675
