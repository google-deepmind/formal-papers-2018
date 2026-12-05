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

public import Papers.arxiv_1803_09675.DynamicBlockSweeps
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Frontier Stepping Helpers for `acquireFreshWritten` (`bvFirstZero`, `bv10`, and `S`)

This module factors out the first stage (`skipLeadingBv01`) and the two unchaining sub-cases
(`stepThreshold_bv10` and `stepThreshold_sg`) of `acquireFreshWritten` in Mode `chain`.

## Main definitions

* `skipLeadingBv01`: Step 1 of `acquireFreshWritten`, skipping leading `bv01` blocks via
  `bvFirstZero`.

## Main results

* `skipLeadingBv01_spec`: Step 1 preserves `ChainCoreRep`, `dynFreeBlocks`, and `dynBlockPot`.
* `stepThreshold_bv10`: advancing `threshold` across a `bv10` block unchains it cleanly.
* `stepThreshold_sg`: advancing `threshold` across an `S`-chained block deletes and unchains it.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Step 1 — Skipping Leading `bv01` Blocks (`bvFirstZero`) -/

/-- Step 1 of `acquireFreshWritten`: skip leading `bv01` blocks in `[threshold, bvEnd)`. -/
@[expose] def skipLeadingBv01 {w : ℕ} (st : DynBlockState w) : DynBlockState w :=
  if st.threshold < st.bvEnd then
    let off0 := bvFirstZero st.bv01 (st.bvEnd - st.bvBase) (st.threshold - st.bvBase)
    let t1 := st.bvBase + off0
    if t1 = st.bvEnd then
      { st with threshold := t1, bvBase := st.bvEnd, bvEnd := st.bvEnd, bv01 := 0, bv10 := 0 }
    else
      { st with threshold := t1 }
  else
    st

/-- Step 1 (`skipLeadingBv01`) preserves `ChainCoreRep`, `dynFreeBlocks`, `oldDrainQ`,
`curChains`, and `dynBlockPot`, and lands on a non-`bv01` block `t1 < numBlocks`. -/
theorem skipLeadingBv01_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) (hfree2 : 2 ≤ dynFreeBlocks st) :
    let st1 := skipLeadingBv01 st
    ChainCoreRep w mb st1 ∧
    st1.numBlocks = st.numBlocks ∧ st1.initVal = st.initVal ∧
    st1.mem = st.mem ∧ st1.sgMap = st.sgMap ∧
    st1.verDict = st.verDict ∧ st1.vCur = st.vCur ∧
    st.threshold ≤ st1.threshold ∧ st1.threshold + 2 ≤ st1.numBlocks ∧
    (st1.threshold < st1.bvEnd → st1.bv01.testBit (st1.threshold - st1.bvBase) = false) ∧
    (∀ B, st.threshold ≤ B → B < st1.threshold →
      st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) = true) ∧
    (∀ B, st1.threshold ≤ B →
      ((st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv01.testBit (B - st1.bvBase) = true) ↔
        (st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) = true)) ∧
      ((st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv10.testBit (B - st1.bvBase) = true) ↔
        (st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) = true))) ∧
    (st.bvBase = st.threshold ∧ st.bvEnd = st.numBlocks →
      st1.bvBase = st.bvBase ∧ st1.bvEnd = st.numBlocks ∧
      st1.bv01 = st.bv01 ∧ st1.bv10 = st.bv10) ∧
    dynFreeBlocks st1 = dynFreeBlocks st ∧
    activeBv10Count st1 = activeBv10Count st ∧
    oldDrainQ st1 = oldDrainQ st ∧ curChains st1 = curChains st ∧
    dynBlockPot w st1 = dynBlockPot w st := by
  have hw_win := h.hbv_win
  by_cases hte : st.threshold < st.bvEnd
  · set off0 := bvFirstZero st.bv01 (st.bvEnd - st.bvBase) (st.threshold - st.bvBase)
    set t1 := st.bvBase + off0
    obtain ⟨hof_ge, hof_le, hof_true, hof_zero⟩ :=
      bvFirstZero_spec st.bv01 (st.bvEnd - st.bvBase) (st.threshold - st.bvBase) (by omega)
    have ht_le_t1 : st.threshold ≤ t1 := by omega
    have ht1_le_end : t1 ≤ st.bvEnd := by omega
    have hall_01 : ∀ B, st.threshold ≤ B → B < t1 →
        st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) = true := by
      intro B h1 h2
      exact ⟨by omega, by omega, hof_true (B - st.bvBase) (by omega) (by omega)⟩
    have hno_10 : ∀ B, st.threshold ≤ B → B < t1 →
        st.bv10.testBit (B - st.bvBase) = false := by
      intro B h1 h2
      cases hb : st.bv10.testBit (B - st.bvBase) with
      | false => rfl
      | true =>
        have h01f := (h.hbv10_wf.1 B h1 (by omega) hb).1
        rw [(hall_01 B h1 h2).2.2] at h01f; simp at h01f
    have hbv01_split : activeBv01Count st = (t1 - st.threshold) +
        bvPopcount (st.bv01 >>> (t1 - st.bvBase)) (st.bvEnd - t1) := by
      simp only [activeBv01Count_eq]
      have hlen : st.bvEnd - st.threshold = (t1 - st.threshold) + (st.bvEnd - t1) := by omega
      rw [hlen, bvPopcount_add]
      have hpre : bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (t1 - st.threshold) =
          t1 - st.threshold := by
        refine bvPopcount_all_true fun k hk => ?_
        rw [bv_shiftRight_testBit]
        exact hof_true (k + (st.threshold - st.bvBase)) (by omega) (by omega)
      have hsuf : bvPopcount ((st.bv01 >>> (st.threshold - st.bvBase)) >>> (t1 - st.threshold))
          (st.bvEnd - t1) = bvPopcount (st.bv01 >>> (t1 - st.bvBase)) (st.bvEnd - t1) := by
        refine bvPopcount_congr fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]
        congr 1; omega
      rw [hpre, hsuf]
    have hbv10_split : activeBv10Count st =
        bvPopcount (st.bv10 >>> (t1 - st.bvBase)) (st.bvEnd - t1) := by
      simp only [activeBv10Count_eq]
      have hlen : st.bvEnd - st.threshold = (t1 - st.threshold) + (st.bvEnd - t1) := by omega
      rw [hlen, bvPopcount_add]
      have hpre : bvPopcount (st.bv10 >>> (st.threshold - st.bvBase)) (t1 - st.threshold) = 0 := by
        rw [← bvPopcount_zero (t1 - st.threshold)]
        refine bvPopcount_congr fun k hk => ?_
        rw [bv_shiftRight_testBit, Nat.zero_testBit]
        have hB := hno_10 (st.threshold + k) (by omega) (by omega)
        rwa [show st.threshold + k - st.bvBase = k + (st.threshold - st.bvBase) by omega] at hB
      have hsuf : bvPopcount ((st.bv10 >>> (st.threshold - st.bvBase)) >>> (t1 - st.threshold))
          (st.bvEnd - t1) = bvPopcount (st.bv10 >>> (t1 - st.bvBase)) (st.bvEnd - t1) := by
        refine bvPopcount_congr fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]
        congr 1; omega
      rw [hpre, Nat.zero_add, hsuf]
    have ht1_le_N2 : t1 + 2 ≤ st.numBlocks := by
      simp only [dynFreeBlocks_eq] at hfree2; omega
    set st1 : DynBlockState w :=
      if t1 = st.bvEnd then
        { st with threshold := t1, bvBase := st.bvEnd, bvEnd := st.bvEnd, bv01 := 0, bv10 := 0 }
      else
        { st with threshold := t1 }
    have hst1_eq : skipLeadingBv01 st = st1 := by
      unfold skipLeadingBv01; simp only [hte, ↓reduceIte]; rfl
    rw [hst1_eq]
    have hproj : st1.numBlocks = st.numBlocks ∧ st1.initVal = st.initVal ∧
        st1.fullInit = st.fullInit ∧ st1.useChain = st.useChain ∧ st1.threshold = t1 ∧
        st1.mem = st.mem ∧ st1.sgMap = st.sgMap ∧
        st1.verDict = st.verDict ∧ st1.vCur = st.vCur ∧
        st1.verSgs = st.verSgs ∧ st1.curFull = st.curFull ∧ st1.latestSg = st.latestSg ∧
        st1.nextSgId = st.nextSgId ∧ st1.freeSgIds = st.freeSgIds ∧
        st1.verChainCnt = st.verChainCnt := by
      dsimp only [st1]; split_ifs <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hbv_iff : ∀ B, st1.threshold ≤ B →
        ((st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv01.testBit (B - st1.bvBase) = true) ↔
          (st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) = true)) ∧
        ((st1.bvBase ≤ B ∧ B < st1.bvEnd ∧ st1.bv10.testBit (B - st1.bvBase) = true) ↔
          (st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) = true)) := by
      intro B hB
      rw [hproj.2.2.2.2.1] at hB
      dsimp only [st1]
      by_cases hteq : t1 = st.bvEnd
      · simp only [hteq, ↓reduceIte]
        exact ⟨⟨fun p => by omega, fun p => by omega⟩,
          ⟨fun p => by omega, fun p => by omega⟩⟩
      · simp [hteq]
    have hbv01_c : activeBv01Count st1 + (t1 - st.threshold) = activeBv01Count st := by
      rw [hbv01_split]; simp only [activeBv01Count_eq]; dsimp only [st1]
      by_cases hteq : t1 = st.bvEnd
      · simp only [hteq, ↓reduceIte, Nat.sub_self, bvPopcount_eq, Finset.range_zero,
          Finset.sum_empty]
        omega
      · simp only [hteq, ↓reduceIte]; omega
    have hbv10_c : activeBv10Count st1 = activeBv10Count st := by
      rw [hbv10_split]; simp only [activeBv10Count_eq]; dsimp only [st1]
      by_cases hteq : t1 = st.bvEnd
      · simp only [hteq, ↓reduceIte, Nat.sub_self, bvPopcount_eq, Finset.range_zero,
          Finset.sum_empty]
      · simp only [hteq, ↓reduceIte]
    have hfree_c : dynFreeBlocks st1 = dynFreeBlocks st := by
      simp only [dynFreeBlocks_eq]; rw [hproj.1, hproj.2.2.2.2.1]; omega
    have hpot_c : dynBlockPot w st1 = dynBlockPot w st := by
      have h1 : sgTotalChains st1 = sgTotalChains st := by
        simp only [sgTotalChains_eq, oldChains_eq, curChains_eq]
        rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1,
          hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.1]
      have h2 : sgMissingSlots st1 = sgMissingSlots st := by
        simp only [sgMissingSlots_eq]
        rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1,
          hproj.2.2.2.2.2.2.2.2.2.2.1]
      have h3 : sgGoldNum st1 = sgGoldNum st := by
        simp only [sgGoldNum_eq, curChains_eq]
        rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1,
          hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.1]
      simp only [dynBlockPot_eq]
      rw [h1, hbv10_c, h2, hproj.2.2.2.2.2.2.2.2.1, h3, hproj.2.2.2.2.2.2.2.1]
    have his10_eq : ∀ B', isBv10Written st1 B' = isBv10Written st B' := by
      intro B'
      simp only [isBv10Written_eq]
      rw [hproj.2.2.2.2.2.1, decide_eq_decide]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have h5' := (hbv_iff _ h2).2.mp ⟨h3, h4, h5⟩
        have hlt0 : B' < st.threshold := by
          have := (h.hbv10_wf.1 _ (by rw [hproj.2.2.2.2.1] at h2; omega) h5'.2.1 h5'.2.2).2.1
          rw [h6] at this; exact this
        exact ⟨hlt0, by rw [hproj.2.2.2.2.1] at h2; omega, h5'.1, h5'.2.1, h5'.2.2, h6⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hge1 : st1.threshold ≤ st.mem (dynBlockLayout.ptrAddr B') := by
          rw [hproj.2.2.2.2.1]
          by_contra hlt
          have hf := hno_10 _ h2 (by omega)
          rw [hf] at h5; simp at h5
        have h5' := (hbv_iff _ hge1).2.mpr ⟨h3, h4, h5⟩
        exact ⟨by rw [hproj.2.2.2.2.1]; omega, hge1, h5'.1, h5'.2.1, h5'.2.2, h6⟩
    have hlw_eq : ∀ B', lookupSgWritten st1 B' = lookupSgWritten st B' := by
      intro B'
      simp only [lookupSgWritten_eq]
      rw [hproj.2.2.2.1, hproj.2.2.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.1]
      by_cases hlt0 : B' < st.threshold
      · have hlt1 : B' < t1 := by omega
        simp only [hlt0, hlt1]
      · by_cases hlt1 : B' < t1
        · simp only [hlt0, hlt1, and_false, ↓reduceIte, h.huc, true_and]
          split_ifs with hs
          · cases hsg : st.sgMap (st.mem (dynSgIdAddr B')) with
            | none => rfl
            | some e =>
              dsimp only
              cases hv : e.idx.vals ⟨st.mem (dynSlotAddr B'), hs⟩ with
              | none => rfl
              | some bu =>
                dsimp only
                have hp_lt := (h.hchain_wf _ e ⟨st.mem (dynSlotAddr B'), hs⟩ bu hsg hv).1
                simp [show e.partner ⟨st.mem (dynSlotAddr B'), hs⟩ ≠ B' by omega]
          · rfl
        · simp only [hlt0, hlt1, and_false, ↓reduceIte]
    have hlu_eq : ∀ Bu', st1.threshold ≤ Bu' →
        lookupSgUnwritten st1 Bu' = lookupSgUnwritten st Bu' := by
      intro Bu' hge1
      simp only [lookupSgUnwritten_eq]
      rw [hproj.2.2.2.1, hproj.1, hproj.2.2.2.2.2.1, hproj.2.2.2.2.1, hlw_eq]
      rw [hproj.2.2.2.2.1] at hge1
      have hge0 : st.threshold ≤ Bu' := by omega
      simp only [h.huc, hge0, hge1, true_and]
      by_cases hBuN : Bu' < st.numBlocks
      · simp only [hBuN, ↓reduceIte]
        by_cases hlt0 : st.mem (dynBlockLayout.ptrAddr Bu') < st.threshold
        · have hlt1 : st.mem (dynBlockLayout.ptrAddr Bu') < t1 := by omega
          simp only [hlt0, hlt1, true_and]
          have hlv : ∀ ver blk, isChainLive st1 ver blk = isChainLive st ver blk :=
            fun ver blk => by
              simp only [isChainLive_eq]; rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1]
          simp only [hlv]
        · by_cases hlt1 : st.mem (dynBlockLayout.ptrAddr Bu') < t1
          · simp only [hlt0, hlt1, false_and, true_and, ↓reduceIte]
            split_ifs with hback
            · cases hlw : lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr Bu')) with
              | none => rfl
              | some val =>
                rcases val with ⟨id1, s1, e1, bu1⟩
                obtain ⟨hsg1, hv1, hp1⟩ :=
                  (sgStore_lookupSgWritten_some_iff (sgStoreInv_of_chainCoreRep h)
                    _ id1 s1 e1 bu1).mp hlw
                have hp_lt := (h.hchain_wf id1 e1 s1 bu1 hsg1 hv1).1
                rw [hp1] at hp_lt; omega
            · rfl
          · simp only [hlt0, hlt1, false_and, ↓reduceIte]
      · simp only [hBuN, ↓reduceIte]
    have hread1 : ∀ i < st1.numBlocks * dynBlockLayout.b, (dynBlockRead st1 i).1 = mb.val i := by
      intro i hi
      rw [hproj.1] at hi
      rw [← h.hread i hi]
      have hfull1 : st1.fullInit = false := hproj.2.2.1.trans h.hfull
      by_cases hlt0 : i / dynBlockLayout.b < st.threshold
      · have hlt1 : i / dynBlockLayout.b < st1.threshold := by rw [hproj.2.2.2.2.1]; omega
        cases h10 : isBv10Written st (i / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st1 hfull1 hlt1 ((his10_eq _).trans h10),
            chainRead_lt_bv10 st h.hfull hlt0 h10, hproj.2.1]
        | false =>
          cases hlw : lookupSgWritten st (i / dynBlockLayout.b) with
          | some val =>
            rcases val with ⟨id1, s1, e1, bu1⟩
            rw [chainRead_lt_sg st1 hfull1 hlt1 ((his10_eq _).trans h10) ((hlw_eq _).trans hlw),
              chainRead_lt_sg st h.hfull hlt0 h10 hlw, hproj.2.1]
          | none =>
            rw [chainRead_lt_plain st1 hfull1 hlt1 ((his10_eq _).trans h10) ((hlw_eq _).trans hlw),
              chainRead_lt_plain st h.hfull hlt0 h10 hlw, hproj.2.2.2.2.2.1]
      · by_cases hlt1 : i / dynBlockLayout.b < t1
        · have h01 := hall_01 (i / dynBlockLayout.b) (by omega) hlt1
          have h10_0 : isBv10Written st (i / dynBlockLayout.b) = false := by
            simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]; omega
          have hlw_0 : lookupSgWritten st (i / dynBlockLayout.b) = none := by
            simp only [lookupSgWritten_eq]; simp [hlt0]
          rw [chainRead_lt_plain st1 hfull1 (by rw [hproj.2.2.2.2.1]; exact hlt1)
              ((his10_eq _).trans h10_0) ((hlw_eq _).trans hlw_0),
            chainRead_ge_bv01 st h.hfull (by omega) h01.1 h01.2.1 h01.2.2, hproj.2.2.2.2.2.1]
        · have hge0 : st.threshold ≤ i / dynBlockLayout.b := by omega
          have hge1 : st1.threshold ≤ i / dynBlockLayout.b := by rw [hproj.2.2.2.2.1]; omega
          have hiff := hbv_iff (i / dynBlockLayout.b) hge1
          by_cases h01 : st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
              st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true
          · have h01' := hiff.1.mpr h01
            rw [chainRead_ge_bv01 st1 hfull1 hge1 h01'.1 h01'.2.1 h01'.2.2,
              chainRead_ge_bv01 st h.hfull hge0 h01.1 h01.2.1 h01.2.2, hproj.2.2.2.2.2.1]
          · have h01' : ¬(st1.bvBase ≤ i / dynBlockLayout.b ∧
                i / dynBlockLayout.b < st1.bvEnd ∧
                st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true) :=
              fun p => h01 (hiff.1.mp p)
            by_cases h10 : st.bvBase ≤ i / dynBlockLayout.b ∧
                i / dynBlockLayout.b < st.bvEnd ∧
                st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true
            · have h10' := hiff.2.mpr h10
              have h01f : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = false := by
                cases hb : st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) with
                | false => rfl
                | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
              have h01f' : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
                cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
                | false => rfl
                | true => exact absurd ⟨h10'.1, h10'.2.1, hb⟩ h01'
              rw [chainRead_ge_bv10 st1 hfull1 hge1 h10'.1 h10'.2.1 h01f' h10'.2.2,
                chainRead_ge_bv10 st h.hfull hge0 h10.1 h10.2.1 h01f h10.2.2, hproj.2.2.2.2.2.1]
            · have h10' : ¬(st1.bvBase ≤ i / dynBlockLayout.b ∧
                  i / dynBlockLayout.b < st1.bvEnd ∧
                  st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true) :=
                fun p => h10 (hiff.2.mp p)
              cases hlu : lookupSgUnwritten st (i / dynBlockLayout.b) with
              | none =>
                rw [chainRead_ge_00 st1 hfull1 hge1 h01' h10' ((hlu_eq _ hge1).trans hlu),
                  chainRead_ge_00 st h.hfull hge0 h01 h10 hlu, hproj.2.1]
              | some val =>
                rcases val with ⟨id1, s1, e1, bw1⟩
                rw [chainRead_ge_sg st1 hfull1 hge1 h01' h10' ((hlu_eq _ hge1).trans hlu),
                  chainRead_ge_sg st h.hfull hge0 h01 h10 hlu, hproj.2.2.2.2.2.1]
    have hbv_win1 : st1.bvBase ≤ st1.threshold ∧ st1.bvBase ≤ st1.bvEnd ∧
        st1.bvEnd ≤ st1.numBlocks ∧ st1.bvEnd - st1.bvBase ≤ 64 * w ∧
        (∀ k, st1.bvEnd - st1.bvBase ≤ k →
          st1.bv01.testBit k = false ∧ st1.bv10.testBit k = false) := by
      dsimp only [st1]; split_ifs with hteq <;> dsimp only
      · refine ⟨by omega, le_rfl, hw_win.2.2.1, by omega, fun k _ => by simp⟩
      · exact ⟨by omega, hw_win.2.1, hw_win.2.2.1, hw_win.2.2.2.1, hw_win.2.2.2.2⟩
    have hbv01_birth1 :
        ∃ birth : ℕ → ℕ,
          (∀ B, st1.threshold ≤ B → B < st1.bvEnd →
            st1.bv01.testBit (B - st1.bvBase) = true →
            birth B + 2 ≤ st1.threshold ∧ B < birth B + 64 * w) ∧
          (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd →
            st1.bv01.testBit (B₁ - st1.bvBase) = true →
            st1.threshold ≤ B₂ → B₂ < st1.bvEnd →
            st1.bv01.testBit (B₂ - st1.bvBase) = true →
            B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁) := by
      obtain ⟨birth, hb1, hb2⟩ := h.hbv01_birth
      refine ⟨birth, fun B h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 hne => ?_⟩
      · have h0 := (hbv_iff B h1).1.mp ⟨by have := hbv_win1.1; omega, h2, h3⟩
        have hb := hb1 B (by rw [hproj.2.2.2.2.1] at h1; omega) h0.2.1 h0.2.2
        exact ⟨by rw [hproj.2.2.2.2.1]; omega, hb.2⟩
      · have h01 := (hbv_iff B₁ h1).1.mp ⟨by have := hbv_win1.1; omega, h2, h3⟩
        have h02 := (hbv_iff B₂ h4).1.mp ⟨by have := hbv_win1.1; omega, h5, h6⟩
        exact hb2 B₁ B₂ (by rw [hproj.2.2.2.2.1] at h1; omega) h01.2.1 h01.2.2
          (by rw [hproj.2.2.2.2.1] at h4; omega) h02.2.1 h02.2.2 hne
    have hbv10_wf1 :
        (∀ Bu, st1.threshold ≤ Bu → Bu < st1.bvEnd →
          st1.bv10.testBit (Bu - st1.bvBase) = true →
          st1.bv01.testBit (Bu - st1.bvBase) = false ∧
          let Bw' := st1.mem (dynBlockLayout.ptrAddr Bu)
          Bw' < st1.threshold ∧ st1.mem (dynBlockLayout.ptrAddr Bw') = Bu) ∧
        (∀ B₁ B₂, st1.threshold ≤ B₁ → B₁ < st1.bvEnd →
          st1.bv10.testBit (B₁ - st1.bvBase) = true →
          st1.threshold ≤ B₂ → B₂ < st1.bvEnd →
          st1.bv10.testBit (B₂ - st1.bvBase) = true →
          st1.mem (dynBlockLayout.ptrAddr B₁) = st1.mem (dynBlockLayout.ptrAddr B₂) →
            B₁ = B₂) := by
      constructor
      · intro Bu h1 h2 h3
        have h0 := (hbv_iff Bu h1).2.mp ⟨by have := hbv_win1.1; omega, h2, h3⟩
        have h01f : st1.bv01.testBit (Bu - st1.bvBase) = false := by
          cases hb : st1.bv01.testBit (Bu - st1.bvBase) with
          | false => rfl
          | true =>
            have h01 := (hbv_iff Bu h1).1.mp ⟨by have := hbv_win1.1; omega, h2, hb⟩
            have hf := (h.hbv10_wf.1 Bu (by rw [hproj.2.2.2.2.1] at h1; omega) h0.2.1 h0.2.2).1
            rw [h01.2.2] at hf; simp at hf
        obtain ⟨_, hlt_w, hback⟩ :=
          h.hbv10_wf.1 Bu (by rw [hproj.2.2.2.2.1] at h1; omega) h0.2.1 h0.2.2
        refine ⟨h01f, by rw [hproj.2.2.2.2.2.1, hproj.2.2.2.2.1]; omega,
          by rw [hproj.2.2.2.2.2.1]; exact hback⟩
      · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
        have h01 := (hbv_iff B₁ h1).2.mp ⟨by have := hbv_win1.1; omega, h2, h3⟩
        have h02 := (hbv_iff B₂ h4).2.mp ⟨by have := hbv_win1.1; omega, h5, h6⟩
        rw [hproj.2.2.2.2.2.1] at heq
        exact h.hbv10_wf.2 B₁ B₂ (by rw [hproj.2.2.2.2.1] at h1; omega) h01.2.1 h01.2.2
          (by rw [hproj.2.2.2.2.1] at h4; omega) h02.2.1 h02.2.2 heq
    have hact_eq : allActiveSgIds st1 = allActiveSgIds st := by
      simp only [allActiveSgIds_eq]
      rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.1,
        hproj.2.2.2.2.2.2.2.2.2.2.2.1]
    have hinv1 : SgStoreInv w st1 st1.numBlocks none 0 :=
      have h0 := sgStoreInv_of_chainCoreRep h
      { huc := hproj.2.2.2.1.trans h.huc, hfull := hproj.2.2.1.trans h.hfull,
        ht_le := by rw [hproj.2.2.2.2.1, hproj.1]; omega,
        hw13 := h0.hw13, hmax_bd := by rw [hproj.1]; exact h.hN_bd,
        hmem_bd := by rw [hproj.2.2.2.2.2.1]; exact h.hmem_bd,
        hbv_base := hbv_win1.1, hbv_end := hbv_win1.2.2.1,
        hvd := by rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1]; exact h0.hvd,
        hnd_all := by rw [hact_eq]; exact h0.hnd_all,
        hdom := fun id => by rw [hact_eq, hproj.2.2.2.2.2.2.1]; exact h0.hdom id,
        hfree_nd := by rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.hfree_nd,
        hfree_disj := fun id hid => by
          rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
          rw [hact_eq, hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.hfree_disj id hid,
        hact_lt := fun id hid => by
          rw [hact_eq] at hid; rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.hact_lt id hid,
        hnext_eq := by
          have htc : sgTotalCount st1 = sgTotalCount st := by
            simp only [sgTotalCount_eq]
            rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.1,
              hproj.2.2.2.2.2.2.2.2.2.2.2.1]
          rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1, htc, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact h0.hnext_eq,
        hnext_bd := by rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h0.hnext_bd,
        hver_hi := by rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1]; exact h0.hver_hi,
        hcnt_hi := by
          rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h0.hcnt_hi,
        hver_sgs := by
          rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.1,
            hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          exact h0.hver_sgs,
        hcur_cnt := by
          have hcc : curChains st1 = curChains st := by
            simp only [curChains_eq]
            rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.1]
          rw [hproj.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcc]; exact h0.hcur_cnt,
        hcur_full := by
          rw [hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1]
          exact h0.hcur_full,
        hlatest := by
          rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1]
          exact h0.hlatest,
        hextra := fun _ he => by simp at he,
        hwf := fun sgId' e' s' B_u' hsg' hv' => by
          rw [hproj.2.2.2.2.2.2.1] at hsg'
          have hw := h.hchain_wf sgId' e' s' B_u' hsg' hv'
          rw [hproj.2.2.2.2.2.1, hproj.2.2.2.2.1, hproj.1]
          refine ⟨by omega, hw.2.1, hw.2.2.1, fun Bu2 h1 h2 h3 => ?_,
            by rw [hproj.2.2.2.2.2.2.1]; exact hw.2.2.2.2.1, fun hlive => ?_⟩
          · have h0b := (hbv_iff Bu2 (by rw [hproj.2.2.2.2.1]; exact h1)).2.mp
              ⟨by have := hbv_win1.1; rw [hproj.2.2.2.2.1] at this; omega, h2, h3⟩
            exact hw.2.2.2.1 Bu2 (by omega) h0b.2.1 h0b.2.2
          · have hlv0 : isChainLive st e'.ver B_u' = true := by
              simp only [isChainLive_eq] at hlive ⊢
              rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1] at hlive; exact hlive
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hlv0
            have hge1 : t1 ≤ B_u' := by
              by_contra hlt
              have hb01 := hall_01 B_u' h1 (by omega)
              rw [(h5 hb01.1 hb01.2.1).1] at hb01; simp at hb01
            refine ⟨hge1, h2, h3, h4, fun hb1 hb2 => ?_, fun sgId2 e2 s2 hsg2 hv2 hl2 => ?_⟩
            · have h01f : st1.bv01.testBit (B_u' - st1.bvBase) = false := by
                cases hb : st1.bv01.testBit (B_u' - st1.bvBase) with
                | false => rfl
                | true =>
                  have hp := (hbv_iff B_u' (by rw [hproj.2.2.2.2.1]; exact hge1)).1.mp
                    ⟨hb1, hb2, hb⟩
                  rw [(h5 hp.1 hp.2.1).1] at hp; simp at hp
              have h10f : st1.bv10.testBit (B_u' - st1.bvBase) = false := by
                cases hb : st1.bv10.testBit (B_u' - st1.bvBase) with
                | false => rfl
                | true =>
                  have hp := (hbv_iff B_u' (by rw [hproj.2.2.2.2.1]; exact hge1)).2.mp
                    ⟨hb1, hb2, hb⟩
                  rw [(h5 hp.1 hp.2.1).2] at hp; simp at hp
              exact ⟨h01f, h10f⟩
            · rw [hproj.2.2.2.2.2.2.1] at hsg2
              have hlv2 : isChainLive st e2.ver B_u' = true := by
                simp only [isChainLive_eq] at hl2 ⊢
                rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1] at hl2; exact hl2
              exact h6 sgId2 e2 s2 hsg2 hv2 hlv2 }
    have hcore1 : ChainCoreRep w mb st1 :=
      chainCoreRep_of_sgStoreInv hinv1 (hproj.1.trans h.hN) (hproj.2.1.trans h.hinit)
        (by rw [hproj.2.1]; exact h.hinit_bd) (by rw [hproj.2.2.2.2.1, hproj.1]; omega)
        hread1 hbv_win1 hbv01_birth1 hbv10_wf1
        (by rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1, hproj.1]; exact h.hchain_ver)
    refine ⟨hcore1, hproj.1, hproj.2.1, hproj.2.2.2.2.2.1, hproj.2.2.2.2.2.2.1,
      hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1, by rw [hproj.2.2.2.2.1]; exact ht_le_t1,
      by rw [hproj.2.2.2.2.1, hproj.1]; exact ht1_le_N2, ?_,
      fun B h1 h2 => hall_01 B h1 (by rw [hproj.2.2.2.2.1] at h2; exact h2), hbv_iff, ?_,
      hfree_c, hbv10_c, ?_, ?_, hpot_c⟩
    · intro hlt1
      dsimp only [st1] at hlt1 ⊢
      by_cases hteq : t1 = st.bvEnd
      · simp only [hteq, ↓reduceIte] at hlt1; omega
      · simp only [hteq, ↓reduceIte] at hlt1 ⊢
        rw [show t1 - st.bvBase = off0 by omega]
        exact hof_zero (by omega)
    · rintro ⟨_, hendN⟩
      have hne : t1 ≠ st.bvEnd := by omega
      dsimp only [st1]
      rw [ite_eq_right_iff.mpr fun he => (hne he).elim]
      exact ⟨rfl, hendN, rfl, rfl⟩
    · exact oldDrainQ_congr hproj.2.2.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.1
    · simp only [curChains_eq]
      rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.1]
  · have hst1_eq : skipLeadingBv01 st = st := by unfold skipLeadingBv01; simp [hte]
    rw [hst1_eq]
    have hfree_le : dynFreeBlocks st ≤ st.numBlocks - st.threshold := by
      simp only [dynFreeBlocks_eq]; omega
    exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, by omega, fun hlt => by omega,
      fun _ h1 h2 => by omega, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩,
      fun ⟨_, hendN⟩ => ⟨rfl, hendN, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Step 2 (`bv10` and `S` Frontier Unchaining) -/

/-- Step 2 when frontier `t = st1.threshold` is a `bv10` block. -/
theorem stepThreshold_bv10 {w : ℕ} {mb : DynBlockModel} {st1 : DynBlockState w}
    (h : ChainCoreRep w mb st1)
    (ht2 : st1.threshold + 2 ≤ st1.numBlocks)
    (hb10 : st1.bvBase ≤ st1.threshold ∧ st1.threshold < st1.bvEnd ∧
      st1.bv10.testBit (st1.threshold - st1.bvBase) = true) :
    let t := st1.threshold
    let B_w := st1.mem (dynBlockLayout.ptrAddr t)
    let st2 :=
      { st1 with
          mem := unchainBlockMem st1.mem B_w t st1.initVal,
          bv10 := st1.bv10 ^^^ (1 <<< (t - st1.bvBase)),
          threshold := t + 1 }
    ChainCoreRep w mb st2 ∧
    B_w < t ∧ isBv10Written st2 B_w = false ∧ lookupSgWritten st2 B_w = none ∧
    isBv10Written st2 t = false ∧ lookupSgWritten st2 t = none ∧
    (∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = true →
      st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w) ∧
    (∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = st1.bv10.testBit (Bu' - st1.bvBase)) ∧
    (∀ Bu', st2.threshold ≤ Bu' → st2.mem (dynBlockLayout.ptrAddr Bu') =
      st1.mem (dynBlockLayout.ptrAddr Bu')) ∧
    (∀ B', B' ≠ B_w → B' ≠ t →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') ∧
      lookupSgWritten st2 B' = lookupSgWritten st1 B' ∧
      isBv10Written st2 B' = isBv10Written st1 B') ∧
    (∀ Bu', st2.threshold ≤ Bu' → lookupSgUnwritten st2 Bu' = lookupSgUnwritten st1 Bu') ∧
    dynFreeBlocks st2 + 1 = dynFreeBlocks st1 ∧
    oldDrainQ st2 = oldDrainQ st1 ∧ curChains st2 = curChains st1 ∧
    dynBlockPot w st2 + 40 ≤ dynBlockPot w st1 := by
  set t := st1.threshold
  set B_w := st1.mem (dynBlockLayout.ptrAddr t)
  set st2 : DynBlockState w :=
    { st1 with
        mem := unchainBlockMem st1.mem B_w t st1.initVal,
        bv10 := st1.bv10 ^^^ (1 <<< (t - st1.bvBase)),
        threshold := t + 1 }
  obtain ⟨h01f_t, hBw_lt, hptr_Bw⟩ := h.hbv10_wf.1 t le_rfl hb10.2.1 hb10.2.2
  have hmem2_bd : ∀ a, st2.mem a < 2 ^ w := unchainBlockMem_bd h.hmem_bd h.hinit_bd
  have hmem2_other : ∀ a, a / dynBlockLayout.b ≠ t → a / dynBlockLayout.b ≠ B_w →
      st2.mem a = st1.mem a := fun a h1 h2 => unchainBlockMem_other h1 h2
  have hptr2_other : ∀ B', B' ≠ t → B' ≠ B_w →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') :=
    fun B' h1 h2 => hmem2_other _ (by rw [ptrAddr_div]; exact h1) (by rw [ptrAddr_div]; exact h2)
  have hbv10_bit : ∀ k, st2.bv10.testBit k =
      (st1.bv10.testBit k ^^ decide (k = t - st1.bvBase)) :=
    fun k => testBit_xor_one_shiftLeft st1.bv10 (t - st1.bvBase) k
  have hbv10_ge : ∀ Bu', t + 1 ≤ Bu' →
      st2.bv10.testBit (Bu' - st1.bvBase) = st1.bv10.testBit (Bu' - st1.bvBase) := by
    intro Bu' hge; rw [hbv10_bit]; have := h.hbv_win.1
    have hne : Bu' - st1.bvBase ≠ t - st1.bvBase := by omega
    simp [hne]
  have hBw_nbv10 : ∀ Bu', t + 1 ≤ Bu' → Bu' < st1.bvEnd →
      st1.bv10.testBit (Bu' - st1.bvBase) = true →
      st1.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w := fun Bu' h1 h2 h3 heq => by
    have := h.hbv10_wf.2 Bu' t (by omega) h2 h3 le_rfl hb10.2.1 hb10.2.2 heq; omega
  have hBw_nsg : ∀ sgId' e' (s' : Fin w) B_u', st1.sgMap sgId' = some e' →
      e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w := fun sgId' e' s' B_u' hsg' hv' heq =>
    (h.hchain_wf sgId' e' s' B_u' hsg' hv').2.2.2.1 t le_rfl hb10.2.1 hb10.2.2 heq.symm
  have ht_nlive : ∀ sgId' e' (s' : Fin w), st1.sgMap sgId' = some e' →
      e'.idx.vals s' = some t → isChainLive st1 e'.ver t = false := fun sgId' e' s' hsg' hv' => by
    cases hl : isChainLive st1 e'.ver t with
    | false => rfl
    | true =>
      have hf := ((h.hchain_wf sgId' e' s' t hsg' hv').2.2.2.2.2 hl).2.2.2.2.1 hb10.1 hb10.2.1 |>.2
      rw [hb10.2.2] at hf; simp at hf
  have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
    have h0 := sgStoreInv_of_chainCoreRep h
    { huc := h0.huc, hfull := h0.hfull, ht_le := by dsimp only [st2]; omega,
      hw13 := h0.hw13, hmax_bd := h0.hmax_bd, hmem_bd := hmem2_bd,
      hbv_base := by dsimp only [st2]; have := h0.hbv_base; omega, hbv_end := h0.hbv_end,
      hvd := h0.hvd, hnd_all := h0.hnd_all, hdom := h0.hdom, hfree_nd := h0.hfree_nd,
      hfree_disj := h0.hfree_disj, hact_lt := h0.hact_lt, hnext_eq := h0.hnext_eq,
      hnext_bd := h0.hnext_bd, hver_hi := h0.hver_hi, hcnt_hi := h0.hcnt_hi,
      hver_sgs := h0.hver_sgs, hcur_cnt := h0.hcur_cnt, hcur_full := h0.hcur_full,
      hlatest := h0.hlatest, hextra := h0.hextra,
      hwf := fun sgId' e' s' B_u' hsg' hv' => by
        have hw1 := h.hchain_wf sgId' e' s' B_u' hsg' hv'
        have hne_t : e'.partner s' ≠ t := by omega
        have hne_w : e'.partner s' ≠ B_w := hBw_nsg sgId' e' s' B_u' hsg' hv'
        have hsgA : st2.mem (dynSgIdAddr (e'.partner s')) = sgId' :=
          (hmem2_other _ (by rw [dynSgIdAddr_div]; exact hne_t)
            (by rw [dynSgIdAddr_div]; exact hne_w)).trans hw1.2.1
        have hslA : st2.mem (dynSlotAddr (e'.partner s')) = s'.val :=
          (hmem2_other _ (by rw [dynSlotAddr_div]; exact hne_t)
            (by rw [dynSlotAddr_div]; exact hne_w)).trans hw1.2.2.1
        refine ⟨by dsimp only [st2]; omega, hsgA, hslA, fun Bu2 h1 h2 h3 => ?_,
          hw1.2.2.2.2.1, fun hlive => ?_⟩
        · dsimp only [st2] at h1 h2
          rw [hbv10_ge Bu2 h1] at h3
          rw [hptr2_other Bu2 (by omega) (by omega)]
          exact hw1.2.2.2.1 Bu2 (by omega) h2 h3
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlive
          have hne_ut : B_u' ≠ t := fun heq => by
            subst heq; have hf := ht_nlive sgId' e' s' hsg' hv'
            have hl1 : isChainLive st1 e'.ver t = true := hlive
            rw [hf] at hl1; simp at hl1
          have hge2 : t + 1 ≤ B_u' := by omega
          refine ⟨hge2, h2, (hptr2_other _ hne_t hne_w).trans h3,
            (hptr2_other B_u' (by omega) (by omega)).trans h4, fun hb1 hb2 => ?_, h6⟩
          exact ⟨(h5 hb1 hb2).1, by rw [hbv10_ge B_u' hge2]; exact (h5 hb1 hb2).2⟩ }
  have hbv_win2 : st2.bvBase ≤ st2.threshold ∧ st2.bvBase ≤ st2.bvEnd ∧
      st2.bvEnd ≤ st2.numBlocks ∧ st2.bvEnd - st2.bvBase ≤ 64 * w ∧
      (∀ k, st2.bvEnd - st2.bvBase ≤ k →
        st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false) := by
    have hw0 := h.hbv_win
    refine ⟨by dsimp only [st2]; omega, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1, fun k hk => ?_⟩
    refine ⟨(hw0.2.2.2.2 k hk).1, ?_⟩
    rw [hbv10_bit, (hw0.2.2.2.2 k hk).2, Bool.false_xor, decide_eq_false_iff_not]
    dsimp only [st2] at hk; omega
  have hbv01_birth2 :
      ∃ birth : ℕ → ℕ,
        (∀ B, st2.threshold ≤ B → B < st2.bvEnd →
          st2.bv01.testBit (B - st2.bvBase) = true →
          birth B + 2 ≤ st2.threshold ∧ B < birth B + 64 * w) ∧
        (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
          st2.bv01.testBit (B₁ - st2.bvBase) = true →
          st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
          st2.bv01.testBit (B₂ - st2.bvBase) = true →
          B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁) := by
    obtain ⟨birth, hb1, hb2⟩ := h.hbv01_birth
    refine ⟨birth, fun B h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 hne => ?_⟩
    · dsimp only [st2] at h1 h2 h3 ⊢
      have hb := hb1 B (by omega) h2 h3; exact ⟨by omega, hb.2⟩
    · dsimp only [st2] at h1 h2 h3 h4 h5 h6
      exact hb2 B₁ B₂ (by omega) h2 h3 (by omega) h5 h6 hne
  have hbv10_wf2 :
      (∀ Bu, st2.threshold ≤ Bu → Bu < st2.bvEnd →
        st2.bv10.testBit (Bu - st2.bvBase) = true →
        st2.bv01.testBit (Bu - st2.bvBase) = false ∧
        let Bw' := st2.mem (dynBlockLayout.ptrAddr Bu)
        Bw' < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr Bw') = Bu) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
        st2.bv10.testBit (B₁ - st2.bvBase) = true →
        st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
        st2.bv10.testBit (B₂ - st2.bvBase) = true →
        st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) →
          B₁ = B₂) := by
    constructor
    · intro Bu h1 h2 h3
      dsimp only [st2] at h1 h2
      rw [hbv10_ge Bu h1] at h3
      have hp1 : st2.mem (dynBlockLayout.ptrAddr Bu) = st1.mem (dynBlockLayout.ptrAddr Bu) :=
        hptr2_other Bu (by omega) (by omega)
      have hne_w : st1.mem (dynBlockLayout.ptrAddr Bu) ≠ B_w := hBw_nbv10 Bu h1 h2 h3
      obtain ⟨h01, hlt_w, hback⟩ := h.hbv10_wf.1 Bu (by omega) h2 h3
      refine ⟨h01, by rw [hp1]; dsimp only [st2]; omega, ?_⟩
      rw [hp1, hptr2_other _ (by omega) hne_w]; exact hback
    · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
      dsimp only [st2] at h1 h2 h4 h5
      rw [hbv10_ge B₁ h1] at h3; rw [hbv10_ge B₂ h4] at h6
      rw [hptr2_other B₁ (by omega) (by omega), hptr2_other B₂ (by omega) (by omega)] at heq
      exact h.hbv10_wf.2 B₁ B₂ (by omega) h2 h3 (by omega) h5 h6 heq
  have his10_Bw : isBv10Written st2 B_w = false := by
    simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
    rintro ⟨_, hge, _, hlt, hb, hback⟩
    have hge' : t + 1 ≤ st2.mem (dynBlockLayout.ptrAddr B_w) := hge
    have hlt' : st2.mem (dynBlockLayout.ptrAddr B_w) < st1.bvEnd := hlt
    rw [hbv10_ge _ hge'] at hb
    rw [hptr2_other _ (by omega) (by omega)] at hback
    exact hBw_nbv10 _ hge' hlt' hb hback
  have his10_t : isBv10Written st2 t = false := by
    simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
    rintro ⟨_, hge, _, hlt, hb, hback⟩
    have hge' : t + 1 ≤ st2.mem (dynBlockLayout.ptrAddr t) := hge
    have hlt' : st2.mem (dynBlockLayout.ptrAddr t) < st1.bvEnd := hlt
    rw [hbv10_ge _ hge'] at hb
    rw [hptr2_other _ (by omega) (by omega)] at hback
    have := (h.hbv10_wf.1 _ (by omega) hlt' hb).2.1
    rw [hback] at this; omega
  have hlw_Bw : lookupSgWritten st2 B_w = none :=
    (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr fun id' e' s' bu' hsg' hv' =>
      hBw_nsg id' e' s' bu' hsg' hv'
  have hlw_t : lookupSgWritten st2 t = none :=
    (sgStore_lookupSgWritten_none_iff hinv2 t).mpr fun id' e' s' bu' hsg' hv' => by
      have := (h.hchain_wf id' e' s' bu' hsg' hv').1; omega
  have his10_other : ∀ B', B' ≠ B_w → B' ≠ t →
      isBv10Written st2 B' = isBv10Written st1 B' := by
    intro B' hneW hneT
    simp only [isBv10Written_eq]
    rw [hptr2_other B' hneT hneW, decide_eq_decide]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have h2' : t + 1 ≤ st1.mem (dynBlockLayout.ptrAddr B') := h2
      rw [hbv10_ge _ h2'] at h5
      rw [hptr2_other _ (by omega) (by omega)] at h6
      exact ⟨by dsimp only [st2] at h1; omega, by omega, h3, h4, h5, h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hne_u : st1.mem (dynBlockLayout.ptrAddr B') ≠ t := fun heq => by
        rw [heq] at h6; exact hneW h6.symm
      have hge2 : t + 1 ≤ st1.mem (dynBlockLayout.ptrAddr B') := by omega
      refine ⟨by dsimp only [st2]; omega, hge2, h3, h4, by rw [hbv10_ge _ hge2]; exact h5,
        by rw [hptr2_other _ (by omega) (by omega)]; exact h6⟩
  have hlw_other : ∀ B', B' ≠ B_w → B' ≠ t →
      lookupSgWritten st2 B' = lookupSgWritten st1 B' := by
    intro B' hneW hneT
    simp only [lookupSgWritten_eq]
    have h1 : st2.useChain = st1.useChain := rfl
    have h2 : st2.sgMap = st1.sgMap := rfl
    have h3 : st2.threshold = t + 1 := rfl
    rw [h1, h2, h3,
      hmem2_other (dynSgIdAddr B') (by rw [dynSgIdAddr_div]; exact hneT)
        (by rw [dynSgIdAddr_div]; exact hneW),
      hmem2_other (dynSlotAddr B') (by rw [dynSlotAddr_div]; exact hneT)
        (by rw [dynSlotAddr_div]; exact hneW)]
    have hlt_iff : (B' < t + 1) ↔ (B' < t) := by omega
    simp only [hlt_iff]; rfl
  have hlu_ge : ∀ Bu', t + 1 ≤ Bu' →
      lookupSgUnwritten st2 Bu' = lookupSgUnwritten st1 Bu' := by
    intro Bu' hge2
    simp only [lookupSgUnwritten_eq]
    have h1 : st2.useChain = st1.useChain := rfl
    have h2 : st2.numBlocks = st1.numBlocks := rfl
    have h3 : st2.threshold = t + 1 := rfl
    rw [h1, h2, h3, hptr2_other Bu' (by omega) (by omega)]
    have hge1 : t ≤ Bu' := by omega
    have hge1' : st1.threshold ≤ Bu' := hge1
    simp only [h.huc, hge2, hge1', true_and]
    by_cases hBuN : Bu' < st1.numBlocks
    · simp only [hBuN, ↓reduceIte]
      by_cases hbw_w : st1.mem (dynBlockLayout.ptrAddr Bu') = B_w
      · rw [hbw_w, hlw_Bw]
        have hlw1_Bw : lookupSgWritten st1 B_w = none :=
          (sgStore_lookupSgWritten_none_iff (sgStoreInv_of_chainCoreRep h) B_w).mpr
            fun id' e' s' bu' hsg' hv' => hBw_nsg id' e' s' bu' hsg' hv'
        rw [hlw1_Bw]; split_ifs <;> rfl
      · by_cases hbw_t : st1.mem (dynBlockLayout.ptrAddr Bu') = t
        · rw [hbw_t, hlw_t]
          have hnt : ¬(t < st1.threshold) := by omega
          simp [hnt]
        · rw [hptr2_other _ hbw_t hbw_w, hlw_other _ hbw_w hbw_t]
          have hlt_iff : (st1.mem (dynBlockLayout.ptrAddr Bu') < t + 1) ↔
              (st1.mem (dynBlockLayout.ptrAddr Bu') < st1.threshold) := by omega
          simp only [hlt_iff]; rfl
    · simp only [hBuN, ↓reduceIte]
  have hread2 : ∀ i < st2.numBlocks * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := by
    intro i hi
    rw [← h.hread i hi]
    by_cases hBt : i / dynBlockLayout.b = t
    · rw [chainRead_lt_plain st2 h.hfull (by dsimp only [st2]; omega)
          (by rw [hBt]; exact his10_t) (by rw [hBt]; exact hlw_t),
        chainRead_ge_bv10 st1 h.hfull (by omega) (by rw [hBt]; exact hb10.1)
          (by rw [hBt]; exact hb10.2.1) (by rw [hBt]; exact h01f_t) (by rw [hBt]; exact hb10.2.2)]
      dsimp only [st2]; rw [unchainBlockMem_unwritten hBt, hBt]
    · by_cases hBw_eq : i / dynBlockLayout.b = B_w
      · have h10_1 : isBv10Written st1 B_w = true := by
          simp only [isBv10Written_eq]; rw [decide_eq_true_iff, hptr_Bw]
          exact ⟨hBw_lt, le_rfl, hb10.1, hb10.2.1, hb10.2.2, rfl⟩
        rw [chainRead_lt_plain st2 h.hfull (by dsimp only [st2]; omega)
            (by rw [hBw_eq]; exact his10_Bw) (by rw [hBw_eq]; exact hlw_Bw),
          chainRead_lt_bv10 st1 h.hfull (by rw [hBw_eq]; exact hBw_lt)
            (by rw [hBw_eq]; exact h10_1)]
        dsimp only [st2]; exact unchainBlockMem_written (by omega) hBw_eq
      · by_cases hlt1 : i / dynBlockLayout.b < t
        · have hlt2 : i / dynBlockLayout.b < st2.threshold := by dsimp only [st2]; omega
          cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
          | true =>
            rw [chainRead_lt_bv10 st2 h.hfull hlt2 ((his10_other _ hBw_eq hBt).trans h10),
              chainRead_lt_bv10 st1 h.hfull hlt1 h10]
          | false =>
            cases hlw : lookupSgWritten st1 (i / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id1, s1, e1, bu1⟩
              rw [chainRead_lt_sg st2 h.hfull hlt2 ((his10_other _ hBw_eq hBt).trans h10)
                  ((hlw_other _ hBw_eq hBt).trans hlw),
                chainRead_lt_sg st1 h.hfull hlt1 h10 hlw]
            | none =>
              rw [chainRead_lt_plain st2 h.hfull hlt2 ((his10_other _ hBw_eq hBt).trans h10)
                  ((hlw_other _ hBw_eq hBt).trans hlw),
                chainRead_lt_plain st1 h.hfull hlt1 h10 hlw]
              exact hmem2_other i hBt hBw_eq
        · have hge2 : t + 1 ≤ i / dynBlockLayout.b := by omega
          by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧
              i / dynBlockLayout.b < st1.bvEnd ∧
              st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
          · rw [chainRead_ge_bv01 st2 h.hfull hge2 h01.1 h01.2.1 h01.2.2,
              chainRead_ge_bv01 st1 h.hfull (by omega) h01.1 h01.2.1 h01.2.2]
            exact hmem2_other i hBt hBw_eq
          · by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧
                i / dynBlockLayout.b < st1.bvEnd ∧
                st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
            · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
                cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
                | false => rfl
                | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
              have h10_2 : st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true := by
                dsimp only [st2]; rw [hbv10_ge _ hge2]; exact h10.2.2
              rw [chainRead_ge_bv10 st2 h.hfull hge2 h10.1 h10.2.1 h01f h10_2,
                chainRead_ge_bv10 st1 h.hfull (by omega) h10.1 h10.2.1 h01f h10.2.2,
                hptr2_other _ hBt hBw_eq]
              have hne_p : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) ≠ B_w :=
                hBw_nbv10 _ hge2 h10.2.1 h10.2.2
              have hlt_p : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) < t :=
                (h.hbv10_wf.1 _ (by omega) h10.2.1 h10.2.2).2.1
              have hdiv := chainedDataAddr_div_mem
                (B_w := st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
                (B_u := i / dynBlockLayout.b) (r := i % dynBlockLayout.b)
                (by omega) (Nat.mod_lt i (by decide))
              exact hmem2_other _ (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> omega)
                (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> assumption)
            · have h10' : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                  i / dynBlockLayout.b < st2.bvEnd ∧
                  st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                rintro ⟨h1, h2, h3⟩; dsimp only [st2] at h1 h2; rw [hbv10_ge _ hge2] at h3
                exact h10 ⟨h1, h2, h3⟩
              cases hlu : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
              | none =>
                rw [chainRead_ge_00 st2 h.hfull hge2 h01 h10' ((hlu_ge _ hge2).trans hlu),
                  chainRead_ge_00 st1 h.hfull (by omega) h01 h10 hlu]
              | some val =>
                rcases val with ⟨id1, s1, e1, bw1⟩
                rw [chainRead_ge_sg st2 h.hfull hge2 h01 h10' ((hlu_ge _ hge2).trans hlu),
                  chainRead_ge_sg st1 h.hfull (by omega) h01 h10 hlu]
                obtain ⟨_, hsg1, hv1, hp1, _⟩ :=
                  (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h)
                    _ id1 s1 e1 bw1).mp hlu
                have hne_bw1 : bw1 ≠ B_w := by rw [← hp1]; exact hBw_nsg id1 e1 s1 _ hsg1 hv1
                have hlt_bw1 : bw1 < t := by
                  rw [← hp1]; exact (h.hchain_wf id1 e1 s1 _ hsg1 hv1).1
                have hdiv := chainedDataAddr_div_mem (B_w := bw1) (B_u := i / dynBlockLayout.b)
                  (r := i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
                exact hmem2_other _
                  (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> omega)
                  (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> assumption)
  have hbv01_c : activeBv01Count st2 = activeBv01Count st1 := by
    simp only [activeBv01Count_eq]; dsimp only [st2]
    have hsplit : st1.bvEnd - t = 1 + (st1.bvEnd - (t + 1)) := by omega
    rw [hsplit, bvPopcount_add]
    have h1 : bvPopcount (st1.bv01 >>> (t - st1.bvBase)) 1 = 0 := by
      simp only [bvPopcount_eq]
      rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add, h01f_t]
      rfl
    have h2 : bvPopcount ((st1.bv01 >>> (t - st1.bvBase)) >>> 1) (st1.bvEnd - (t + 1)) =
        bvPopcount (st1.bv01 >>> (t + 1 - st1.bvBase)) (st1.bvEnd - (t + 1)) := by
      refine bvPopcount_congr fun k _ => ?_
      rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]; congr 1; omega
    rw [h1, Nat.zero_add, h2]
  have hbv10_c : activeBv10Count st2 + 1 = activeBv10Count st1 := by
    simp only [activeBv10Count_eq]; dsimp only [st2]
    have ht_eq : st1.threshold = t := rfl
    rw [ht_eq]
    have hsplit : st1.bvEnd - t = 1 + (st1.bvEnd - (t + 1)) := by omega
    rw [hsplit, bvPopcount_add]
    have h1 : bvPopcount (st1.bv10 >>> (t - st1.bvBase)) 1 = 1 := by
      simp only [bvPopcount_eq]
      rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add, hb10.2.2]
      rfl
    have h2 : bvPopcount ((st1.bv10 ^^^ (1 <<< (t - st1.bvBase))) >>> (t + 1 - st1.bvBase))
          (st1.bvEnd - (t + 1)) =
        bvPopcount ((st1.bv10 >>> (t - st1.bvBase)) >>> 1) (st1.bvEnd - (t + 1)) := by
      refine bvPopcount_congr fun k _ => ?_
      rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit,
        testBit_xor_one_shiftLeft]
      have hne : k + (t + 1 - st1.bvBase) ≠ t - st1.bvBase := by omega
      simp only [hne, decide_false, Bool.xor_false]; congr 1; omega
    rw [h1, h2]; omega
  have hfree_c : dynFreeBlocks st2 + 1 = dynFreeBlocks st1 := by
    simp only [dynFreeBlocks_eq]; rw [hbv01_c]; dsimp only [st2]
    have hle : activeBv01Count st1 ≤ st1.bvEnd - (t + 1) := by
      rw [← hbv01_c]; simp only [activeBv01Count_eq]; dsimp only [st2]; exact bvPopcount_le _ _
    have := h.hbv_win.2.2.1; omega
  have hpot_c : dynBlockPot w st2 + 40 ≤ dynBlockPot w st1 := by
    simp only [dynBlockPot_eq]
    have h1 : sgTotalChains st2 = sgTotalChains st1 := rfl
    have h2 : sgMissingSlots st2 = sgMissingSlots st1 := rfl
    have h3 : sgGoldNum st2 = sgGoldNum st1 := rfl
    have h4 : st2.vCur = st1.vCur := rfl
    have h5 : st2.verDict = st1.verDict := rfl
    rw [h1, h2, h3, h4, h5]; omega
  have hcore2 : ChainCoreRep w mb st2 :=
    chainCoreRep_of_sgStoreInv hinv2 h.hN h.hinit h.hinit_bd (by dsimp only [st2]; omega)
      hread2 hbv_win2 hbv01_birth2 hbv10_wf2 h.hchain_ver
  exact ⟨hcore2, hBw_lt, his10_Bw, hlw_Bw, his10_t, hlw_t,
    fun Bu' h1 h2 h3 => by
      dsimp only [st2] at h1 h2; rw [hbv10_ge Bu' h1] at h3
      rw [hptr2_other Bu' (by omega) (by omega)]; exact hBw_nbv10 Bu' h1 h2 h3,
    fun Bu' h1 _ => hbv10_ge Bu' h1,
    fun Bu' h1 => by dsimp only [st2] at h1; exact hptr2_other Bu' (by omega) (by omega),
    fun B' h1 h2 => ⟨hptr2_other B' h2 h1, hlw_other B' h1 h2, his10_other B' h1 h2⟩,
    fun Bu' h1 => hlu_ge Bu' h1, hfree_c, rfl, rfl, hpot_c⟩

/-- Step 2 when frontier `t = st1.threshold` is an `S`-chained block. -/
theorem stepThreshold_sg {w : ℕ} {mb : DynBlockModel} {st1 : DynBlockState w}
    {sgId B_w : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (h : ChainCoreRep w mb st1)
    (ht2 : st1.threshold + 2 ≤ st1.numBlocks)
    (h01f : st1.threshold < st1.bvEnd → st1.bv01.testBit (st1.threshold - st1.bvBase) = false)
    (h10f : ¬(st1.bvBase ≤ st1.threshold ∧ st1.threshold < st1.bvEnd ∧
      st1.bv10.testBit (st1.threshold - st1.bvBase) = true))
    (hlu : lookupSgUnwritten st1 st1.threshold = some (sgId, s, e, B_w)) :
    let t := st1.threshold
    let stD := deleteFromSg st1 sgId s
    let st2 := { stD with mem := unchainBlockMem stD.mem B_w t stD.initVal, threshold := t + 1 }
    ChainCoreRep w mb st2 ∧
    B_w < t ∧ isBv10Written st2 B_w = false ∧ lookupSgWritten st2 B_w = none ∧
    isBv10Written st2 t = false ∧ lookupSgWritten st2 t = none ∧
    (∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = true →
      st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w) ∧
    (∀ Bu', st2.threshold ≤ Bu' → st2.mem (dynBlockLayout.ptrAddr Bu') =
      st1.mem (dynBlockLayout.ptrAddr Bu')) ∧
    (∀ B', B' ≠ B_w → B' ≠ t →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') ∧
      isBv10Written st2 B' = isBv10Written st1 B') ∧
    (∀ Bu', st2.threshold ≤ Bu' →
      (lookupSgUnwritten st1 Bu' = none → lookupSgUnwritten st2 Bu' = none) ∧
      (∀ id1 s1 e1 bw1, lookupSgUnwritten st1 Bu' = some (id1, s1, e1, bw1) →
        ∃ id2 s2 e2, lookupSgUnwritten st2 Bu' = some (id2, s2, e2, bw1) ∧
          e2.ver = e1.ver ∧ lookupSgWritten st2 bw1 = some (id2, s2, e2, Bu') ∧
          isBv10Written st2 bw1 = false ∧ B_w ≠ bw1)) ∧
    st2.bvBase = st1.bvBase ∧ st2.bvEnd = st1.bvEnd ∧
    st2.bv01 = st1.bv01 ∧ st2.bv10 = st1.bv10 ∧
    st2.verDict = st1.verDict ∧ st2.vCur = st1.vCur ∧
    dynFreeBlocks st2 + 1 = dynFreeBlocks st1 ∧
    oldDrainQ st2 ≤ oldDrainQ st1 ∧ curChains st2 ≤ curChains st1 ∧
    dynBlockPot w st2 + 80 ≤ dynBlockPot w st1 := by
  set t := st1.threshold
  have hbt1 : st1.bvBase ≤ t := h.hbv_win.1
  obtain ⟨htN, hsg, hval, hpart, hlive⟩ :=
    (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h) t sgId s e B_w).mp hlu
  have hmem_act : sgId ∈ allActiveSgIds st1 := (h.hchain_inv.2.1 sgId).mpr (by simp [hsg])
  set stD := deleteFromSg st1 sgId s
  have hd : DeleteFromSgPost w st1.numBlocks none 0 st1 sgId e s t stD :=
    deleteFromSg_spec (sgStoreInv_of_chainCoreRep h) hmem_act hsg hval
  set st2 : DynBlockState w :=
    { stD with mem := unchainBlockMem stD.mem B_w t stD.initVal, threshold := t + 1 }
  have hw_orig := h.hchain_wf sgId e s t hsg hval
  have hBw_lt : B_w < t := by rw [← hpart]; exact hw_orig.1
  have hBw_nbv10 : ∀ Bu', t ≤ Bu' → Bu' < st1.bvEnd →
      st1.bv10.testBit (Bu' - st1.bvBase) = true →
      st1.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w := by
    intro Bu' h1 h2 h3; rw [← hpart]; exact hw_orig.2.2.2.1 Bu' h1 h2 h3
  have hBw_nsgD : ∀ sgId' e' (s' : Fin w) B_u', stD.sgMap sgId' = some e' →
      e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w := by
    rw [← hpart]; exact (sgStore_lookupSgWritten_none_iff hd.hinv (e.partner s)).mp hd.hlw_Bw
  have ht_nliveD : ∀ sgId' e' (s' : Fin w), stD.sgMap sgId' = some e' →
      e'.idx.vals s' = some t → isChainLive stD e'.ver t = false := by
    intro sgId' e' s' hsg' hv'
    cases hl' : isChainLive stD e'.ver t with
    | false => rfl
    | true =>
      have hsome := (sgStore_lookupSgUnwritten_some_iff hd.hinv t sgId' s' e'
        (e'.partner s')).mpr ⟨by rw [hd.hN]; exact htN, hsg', hv', rfl, hl'⟩
      rw [hd.hlu_Bu_live hlive] at hsome; simp at hsome
  have hmem2_bd : ∀ a, st2.mem a < 2 ^ w :=
    unchainBlockMem_bd hd.hinv.hmem_bd (by rw [hd.hinit]; exact h.hinit_bd)
  have hmem2_other : ∀ a, a / dynBlockLayout.b ≠ t → a / dynBlockLayout.b ≠ B_w →
      st2.mem a = stD.mem a := fun a h1 h2 => unchainBlockMem_other h1 h2
  have hptr2_other : ∀ B', B' ≠ t → B' ≠ B_w →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') :=
    fun B' h1 h2 => (hmem2_other _ (by rw [ptrAddr_div]; exact h1)
      (by rw [ptrAddr_div]; exact h2)).trans (hd.hptr B')
  have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
    { huc := hd.hinv.huc, hfull := hd.hinv.hfull,
      ht_le := by dsimp only [st2]; rw [hd.hN]; omega,
      hw13 := hd.hinv.hw13,
      hmax_bd := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.hmax_bd,
      hmem_bd := hmem2_bd,
      hbv_base := by dsimp only [st2]; have := hd.hinv.hbv_base; rw [hd.ht] at this; omega,
      hbv_end := hd.hinv.hbv_end, hvd := hd.hinv.hvd, hnd_all := hd.hinv.hnd_all,
      hdom := hd.hinv.hdom, hfree_nd := hd.hinv.hfree_nd, hfree_disj := hd.hinv.hfree_disj,
      hact_lt := hd.hinv.hact_lt, hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
      hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
      hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full, hlatest := hd.hinv.hlatest,
      hextra := hd.hinv.hextra,
      hwf := fun sgId' e' s' B_u' hsg' hv' => by
        have hwD := hd.hinv.hwf sgId' e' s' B_u' hsg' hv'
        have hne_t : e'.partner s' ≠ t := by have := hwD.1; rw [hd.ht] at this; omega
        have hne_w : e'.partner s' ≠ B_w := hBw_nsgD sgId' e' s' B_u' hsg' hv'
        have hsgA : st2.mem (dynSgIdAddr (e'.partner s')) = sgId' :=
          (hmem2_other _ (by rw [dynSgIdAddr_div]; exact hne_t)
            (by rw [dynSgIdAddr_div]; exact hne_w)).trans hwD.2.1
        have hslA : st2.mem (dynSlotAddr (e'.partner s')) = s'.val :=
          (hmem2_other _ (by rw [dynSlotAddr_div]; exact hne_t)
            (by rw [dynSlotAddr_div]; exact hne_w)).trans hwD.2.2.1
        refine ⟨by dsimp only [st2]; have := hwD.1; rw [hd.ht] at this; omega, hsgA, hslA,
          fun Bu2 h1 h2 h3 => ?_, hwD.2.2.2.2.1, fun hlive' => ?_⟩
        · dsimp only [st2] at h1 h2 h3
          rw [hptr2_other Bu2 (by omega) (by omega), ← hd.hptr Bu2]
          exact hwD.2.2.2.1 Bu2 (by rw [hd.ht]; omega) h2 h3
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hwD.2.2.2.2.2 hlive'
          have hne_ut : B_u' ≠ t := fun heq => by
            subst heq; have hf := ht_nliveD sgId' e' s' hsg' hv'
            have hlD : isChainLive stD e'.ver t = true := hlive'
            rw [hf] at hlD; simp at hlD
          rw [hd.ht] at h1
          refine ⟨by dsimp only [st2]; omega, by dsimp only [st2]; rw [hd.hN]; exact h2,
            (hptr2_other _ hne_t hne_w).trans ((hd.hptr _).symm.trans h3),
            (hptr2_other B_u' (by omega) (by omega)).trans ((hd.hptr B_u').symm.trans h4),
            h5, h6⟩ }
  have hbv_win2 : st2.bvBase ≤ st2.threshold ∧ st2.bvBase ≤ st2.bvEnd ∧
      st2.bvEnd ≤ st2.numBlocks ∧ st2.bvEnd - st2.bvBase ≤ 64 * w ∧
      (∀ k, st2.bvEnd - st2.bvBase ≤ k →
        st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false) := by
    have hw0 := h.hbv_win
    dsimp only [st2]; rw [hd.hbb, hd.hbe, hd.hN, hd.hbv01, hd.hbv10]
    exact ⟨by omega, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1, hw0.2.2.2.2⟩
  have hbv01_birth2 :
      ∃ birth : ℕ → ℕ,
        (∀ B, st2.threshold ≤ B → B < st2.bvEnd →
          st2.bv01.testBit (B - st2.bvBase) = true →
          birth B + 2 ≤ st2.threshold ∧ B < birth B + 64 * w) ∧
        (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
          st2.bv01.testBit (B₁ - st2.bvBase) = true →
          st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
          st2.bv01.testBit (B₂ - st2.bvBase) = true →
          B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁) := by
    obtain ⟨birth, hb1, hb2⟩ := h.hbv01_birth
    refine ⟨birth, fun B h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 hne => ?_⟩
    · dsimp only [st2] at h1 h2 h3 ⊢; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv01] at h3
      have hb := hb1 B (by omega) h2 h3; exact ⟨by omega, hb.2⟩
    · dsimp only [st2] at h1 h2 h3 h4 h5 h6; rw [hd.hbe] at h2 h5; rw [hd.hbb, hd.hbv01] at h3 h6
      exact hb2 B₁ B₂ (by omega) h2 h3 (by omega) h5 h6 hne
  have hbv10_wf2 :
      (∀ Bu, st2.threshold ≤ Bu → Bu < st2.bvEnd →
        st2.bv10.testBit (Bu - st2.bvBase) = true →
        st2.bv01.testBit (Bu - st2.bvBase) = false ∧
        let Bw' := st2.mem (dynBlockLayout.ptrAddr Bu)
        Bw' < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr Bw') = Bu) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
        st2.bv10.testBit (B₁ - st2.bvBase) = true →
        st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
        st2.bv10.testBit (B₂ - st2.bvBase) = true →
        st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) →
          B₁ = B₂) := by
    constructor
    · intro Bu h1 h2 h3
      dsimp only [st2] at h1 h2 h3; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3
      have hp1 := hptr2_other Bu (by omega) (by omega)
      have hne_w : st1.mem (dynBlockLayout.ptrAddr Bu) ≠ B_w := hBw_nbv10 Bu (by omega) h2 h3
      obtain ⟨h01, hlt_w, hback⟩ := h.hbv10_wf.1 Bu (by omega) h2 h3
      refine ⟨by dsimp only [st2]; rw [hd.hbb, hd.hbv01]; exact h01,
        by rw [hp1]; dsimp only [st2]; omega, ?_⟩
      rw [hp1, hptr2_other _ (by omega) hne_w]; exact hback
    · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
      dsimp only [st2] at h1 h2 h3 h4 h5 h6; rw [hd.hbe] at h2 h5; rw [hd.hbb, hd.hbv10] at h3 h6
      rw [hptr2_other B₁ (by omega) (by omega), hptr2_other B₂ (by omega) (by omega)] at heq
      exact h.hbv10_wf.2 B₁ B₂ (by omega) h2 h3 (by omega) h5 h6 heq
  have his10_Bw : isBv10Written st2 B_w = false := by
    simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
    rintro ⟨_, hge, _, hlt, hb, hback⟩
    have hge' : t + 1 ≤ st2.mem (dynBlockLayout.ptrAddr B_w) := hge
    have hlt' : st2.mem (dynBlockLayout.ptrAddr B_w) < st1.bvEnd := by
      rw [← hd.hbe]; exact hlt
    have hb' : st1.bv10.testBit (st2.mem (dynBlockLayout.ptrAddr B_w) - st1.bvBase) = true := by
      rw [← hd.hbb, ← hd.hbv10]; exact hb
    rw [hptr2_other _ (by omega) (by omega)] at hback
    exact hBw_nbv10 _ (by omega) hlt' hb' hback
  have his10_t : isBv10Written st2 t = false := by
    simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
    rintro ⟨_, hge, _, hlt, hb, hback⟩
    have hge' : t + 1 ≤ st2.mem (dynBlockLayout.ptrAddr t) := hge
    have hlt' : st2.mem (dynBlockLayout.ptrAddr t) < st1.bvEnd := by
      rw [← hd.hbe]; exact hlt
    have hb' : st1.bv10.testBit (st2.mem (dynBlockLayout.ptrAddr t) - st1.bvBase) = true := by
      rw [← hd.hbb, ← hd.hbv10]; exact hb
    rw [hptr2_other _ (by omega) (by omega)] at hback
    have := (h.hbv10_wf.1 _ (by omega) hlt' hb').2.1
    rw [hback] at this; omega
  have hlw_Bw : lookupSgWritten st2 B_w = none :=
    (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr fun id' e' s' bu' hsg' hv' =>
      hBw_nsgD id' e' s' bu' hsg' hv'
  have hlw_t : lookupSgWritten st2 t = none :=
    (sgStore_lookupSgWritten_none_iff hinv2 t).mpr fun id' e' s' bu' hsg' hv' => by
      have := (hd.hinv.hwf id' e' s' bu' hsg' hv').1; rw [hd.ht] at this; omega
  have his10_other : ∀ B', B' ≠ B_w → B' ≠ t →
      isBv10Written st2 B' = isBv10Written st1 B' := by
    intro B' hneW hneT
    simp only [isBv10Written_eq]
    rw [hptr2_other B' hneT hneW, decide_eq_decide]
    have hbb' : st2.bvBase = st1.bvBase := hd.hbb
    have hbe' : st2.bvEnd = st1.bvEnd := hd.hbe
    have hbv10' : st2.bv10 = st1.bv10 := hd.hbv10
    have ht' : st2.threshold = t + 1 := rfl
    rw [hbb', hbe', hbv10', ht']
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      rw [hptr2_other _ (by omega) (by omega)] at h6
      exact ⟨by omega, by omega, h3, h4, h5, h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have hne_u : st1.mem (dynBlockLayout.ptrAddr B') ≠ t := fun heq => by
        rw [heq] at h3 h4 h5; exact h10f ⟨h3, h4, h5⟩
      refine ⟨by omega, by omega, h3, h4, h5, ?_⟩
      rw [hptr2_other _ (by omega) (by omega)]; exact h6
  have hlw_other : ∀ B', B' ≠ B_w → B' ≠ t →
      lookupSgWritten st2 B' = lookupSgWritten stD B' := by
    intro B' hneW hneT
    simp only [lookupSgWritten_eq]
    have h1 : st2.useChain = stD.useChain := rfl
    have h2 : st2.sgMap = stD.sgMap := rfl
    have h3 : st2.threshold = t + 1 := rfl
    rw [h1, h2, h3, hd.ht,
      hmem2_other (dynSgIdAddr B') (by rw [dynSgIdAddr_div]; exact hneT)
        (by rw [dynSgIdAddr_div]; exact hneW),
      hmem2_other (dynSlotAddr B') (by rw [dynSlotAddr_div]; exact hneT)
        (by rw [dynSlotAddr_div]; exact hneW)]
    have hlt_iff : (B' < t + 1) ↔ (B' < t) := by omega
    simp only [hlt_iff]; rfl
  have hlu_ge : ∀ Bu', t + 1 ≤ Bu' →
      lookupSgUnwritten st2 Bu' = lookupSgUnwritten stD Bu' := by
    intro Bu' hge2
    simp only [lookupSgUnwritten_eq]
    have h1 : st2.useChain = stD.useChain := rfl
    have h2 : st2.numBlocks = stD.numBlocks := rfl
    have h3 : st2.threshold = t + 1 := rfl
    rw [h1, h2, h3, hd.ht, hmem2_other (dynBlockLayout.ptrAddr Bu')
      (by rw [ptrAddr_div]; omega) (by rw [ptrAddr_div]; omega)]
    have hge1 : t ≤ Bu' := by omega
    have hge1' : st1.threshold ≤ Bu' := hge1
    simp only [hd.hinv.huc, hge2, hge1', true_and]
    by_cases hBuN : Bu' < stD.numBlocks
    · simp only [hBuN, ↓reduceIte]
      by_cases hbw_w : stD.mem (dynBlockLayout.ptrAddr Bu') = B_w
      · rw [hbw_w, hlw_Bw, ← hpart, hd.hlw_Bw]; split_ifs <;> rfl
      · by_cases hbw_t : stD.mem (dynBlockLayout.ptrAddr Bu') = t
        · rw [hbw_t, hlw_t]
          have hnt : ¬(t < st1.threshold) := by omega
          simp [hnt]
        · rw [hmem2_other (dynBlockLayout.ptrAddr _) (by rw [ptrAddr_div]; exact hbw_t)
              (by rw [ptrAddr_div]; exact hbw_w),
            hlw_other _ hbw_w hbw_t]
          have hlt_iff : (stD.mem (dynBlockLayout.ptrAddr Bu') < t + 1) ↔
              (stD.mem (dynBlockLayout.ptrAddr Bu') < st1.threshold) := by omega
          simp only [hlt_iff]; rfl
    · simp only [hBuN, ↓reduceIte]
  have hread2 : ∀ i < st2.numBlocks * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := by
    intro i hi
    have hi1 : i < st1.numBlocks * dynBlockLayout.b := by
      dsimp only [st2] at hi; rw [hd.hN] at hi; exact hi
    rw [← h.hread i hi1]
    have hfullD : stD.fullInit = false := hd.hfull.trans h.hfull
    by_cases hBt : i / dynBlockLayout.b = t
    · have h01_n : ¬(st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
          st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true) := by
        rw [hBt]; rintro ⟨_, h2, h3⟩; rw [h01f h2] at h3; simp at h3
      have h10_n : ¬(st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
          st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true) := by
        rw [hBt]; exact h10f
      rw [chainRead_lt_plain st2 hfullD (by dsimp only [st2]; omega)
          (by rw [hBt]; exact his10_t) (by rw [hBt]; exact hlw_t),
        chainRead_ge_sg st1 h.hfull (by omega) h01_n h10_n (by rw [hBt]; exact hlu)]
      dsimp only [st2]; rw [unchainBlockMem_unwritten hBt, hBt]
      exact hd.hch B_w t (i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
    · by_cases hBw_eq : i / dynBlockLayout.b = B_w
      · have h10_1 : isBv10Written st1 B_w = false := by
          simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
          rintro ⟨_, hge, _, hlt, hb, hback⟩; exact hBw_nbv10 _ hge hlt hb hback
        have hlw_1 : lookupSgWritten st1 B_w = some (sgId, s, e, t) :=
          (sgStore_lookupSgWritten_some_iff (sgStoreInv_of_chainCoreRep h)
            B_w sgId s e t).mpr ⟨hsg, hval, hpart⟩
        rw [chainRead_lt_plain st2 hfullD (by dsimp only [st2]; omega)
            (by rw [hBw_eq]; exact his10_Bw) (by rw [hBw_eq]; exact hlw_Bw),
          chainRead_lt_sg st1 h.hfull (by rw [hBw_eq]; exact hBw_lt)
            (by rw [hBw_eq]; exact h10_1) (by rw [hBw_eq]; exact hlw_1)]
        dsimp only [st2]; rw [unchainBlockMem_written (by omega) hBw_eq, hd.hinit]
      · rw [← deleteFromSg_read_eq (sgStoreInv_of_chainCoreRep h)
          (fun Bu h1 h2 h3 => (h.hbv10_wf.1 Bu h1 h2 h3).2.1) hd
          (by rw [hpart]; exact hBw_eq) (Or.inr hBt)]
        by_cases hltD : i / dynBlockLayout.b < stD.threshold
        · have hlt2 : i / dynBlockLayout.b < st2.threshold := by
            rw [hd.ht] at hltD; dsimp only [st2]; omega
          have his10_D : isBv10Written stD (i / dynBlockLayout.b) =
              isBv10Written st1 (i / dynBlockLayout.b) := by
            simp only [isBv10Written_eq]
            rw [hd.ht, hd.hbb, hd.hbe, hd.hbv10, decide_eq_decide, hd.hptr, hd.hptr]
          cases h10 : isBv10Written stD (i / dynBlockLayout.b) with
          | true =>
            rw [chainRead_lt_bv10 st2 hfullD hlt2
                ((his10_other _ hBw_eq hBt).trans (his10_D.symm.trans h10)),
              chainRead_lt_bv10 stD hfullD hltD h10]
          | false =>
            have h10' : isBv10Written st2 (i / dynBlockLayout.b) = false :=
              (his10_other _ hBw_eq hBt).trans (his10_D.symm.trans h10)
            cases hlwD : lookupSgWritten stD (i / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id1, s1, e1, bu1⟩
              rw [chainRead_lt_sg st2 hfullD hlt2 h10' ((hlw_other _ hBw_eq hBt).trans hlwD),
                chainRead_lt_sg stD hfullD hltD h10 hlwD]
            | none =>
              rw [chainRead_lt_plain st2 hfullD hlt2 h10' ((hlw_other _ hBw_eq hBt).trans hlwD),
                chainRead_lt_plain stD hfullD hltD h10 hlwD]
              exact hmem2_other i hBt hBw_eq
        · have hge2 : t + 1 ≤ i / dynBlockLayout.b := by rw [hd.ht] at hltD; omega
          by_cases h01 : stD.bvBase ≤ i / dynBlockLayout.b ∧
              i / dynBlockLayout.b < stD.bvEnd ∧
              stD.bv01.testBit (i / dynBlockLayout.b - stD.bvBase) = true
          · rw [chainRead_ge_bv01 st2 hfullD hge2 h01.1 h01.2.1 h01.2.2,
              chainRead_ge_bv01 stD hfullD (by omega) h01.1 h01.2.1 h01.2.2]
            exact hmem2_other i hBt hBw_eq
          · by_cases h10 : stD.bvBase ≤ i / dynBlockLayout.b ∧
                i / dynBlockLayout.b < stD.bvEnd ∧
                stD.bv10.testBit (i / dynBlockLayout.b - stD.bvBase) = true
            · have h01fD : stD.bv01.testBit (i / dynBlockLayout.b - stD.bvBase) = false := by
                cases hb : stD.bv01.testBit (i / dynBlockLayout.b - stD.bvBase) with
                | false => rfl
                | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
              rw [chainRead_ge_bv10 st2 hfullD hge2 h10.1 h10.2.1 h01fD h10.2.2,
                chainRead_ge_bv10 stD hfullD (by omega) h10.1 h10.2.1 h01fD h10.2.2,
                hmem2_other (dynBlockLayout.ptrAddr _) (by rw [ptrAddr_div]; exact hBt)
                  (by rw [ptrAddr_div]; exact hBw_eq)]
              have hne_p : stD.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) ≠ B_w := by
                rw [hd.hptr]
                exact hBw_nbv10 _ (by omega) (by rw [← hd.hbe]; exact h10.2.1)
                  (by rw [← hd.hbb, ← hd.hbv10]; exact h10.2.2)
              have hlt_p : stD.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) < t := by
                rw [hd.hptr]
                exact (h.hbv10_wf.1 _ (by omega) (by rw [← hd.hbe]; exact h10.2.1)
                  (by rw [← hd.hbb, ← hd.hbv10]; exact h10.2.2)).2.1
              have hdiv := chainedDataAddr_div_mem
                (B_w := stD.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
                (B_u := i / dynBlockLayout.b) (r := i % dynBlockLayout.b)
                (by omega) (Nat.mod_lt i (by decide))
              exact hmem2_other _ (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> omega)
                (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> assumption)
            · cases hluD : lookupSgUnwritten stD (i / dynBlockLayout.b) with
              | none =>
                rw [chainRead_ge_00 st2 hfullD hge2 h01 h10 ((hlu_ge _ hge2).trans hluD),
                  chainRead_ge_00 stD hfullD (by omega) h01 h10 hluD]
              | some val =>
                rcases val with ⟨id1, s1, e1, bw1⟩
                rw [chainRead_ge_sg st2 hfullD hge2 h01 h10 ((hlu_ge _ hge2).trans hluD),
                  chainRead_ge_sg stD hfullD (by omega) h01 h10 hluD]
                obtain ⟨_, hsg1, hv1, hp1, _⟩ :=
                  (sgStore_lookupSgUnwritten_some_iff hd.hinv _ id1 s1 e1 bw1).mp hluD
                have hne_bw1 : bw1 ≠ B_w := by rw [← hp1]; exact hBw_nsgD id1 e1 s1 _ hsg1 hv1
                have hlt_bw1 : bw1 < t := by
                  rw [← hp1]; have := (hd.hinv.hwf id1 e1 s1 _ hsg1 hv1).1; rw [hd.ht] at this
                  exact this
                have hdiv := chainedDataAddr_div_mem (B_w := bw1) (B_u := i / dynBlockLayout.b)
                  (r := i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
                exact hmem2_other _
                  (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> omega)
                  (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> assumption)
  have hbv01_c : activeBv01Count st2 = activeBv01Count st1 := by
    simp only [activeBv01Count_eq]; dsimp only [st2]; rw [hd.hbb, hd.hbe, hd.hbv01]
    by_cases hte : t < st1.bvEnd
    · have hsplit : st1.bvEnd - t = 1 + (st1.bvEnd - (t + 1)) := by omega
      rw [hsplit, bvPopcount_add]
      have h1 : bvPopcount (st1.bv01 >>> (t - st1.bvBase)) 1 = 0 := by
        simp only [bvPopcount_eq]
        rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add, h01f hte]
        rfl
      have h2 : bvPopcount ((st1.bv01 >>> (t - st1.bvBase)) >>> 1) (st1.bvEnd - (t + 1)) =
          bvPopcount (st1.bv01 >>> (t + 1 - st1.bvBase)) (st1.bvEnd - (t + 1)) := by
        refine bvPopcount_congr fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]; congr 1; omega
      rw [h1, Nat.zero_add, h2]
    · have h0a : st1.bvEnd - (t + 1) = 0 := by omega
      have h0b : st1.bvEnd - t = 0 := by omega
      rw [h0a, h0b]; rfl
  have hbv10_c : activeBv10Count st2 = activeBv10Count st1 := by
    simp only [activeBv10Count_eq]; dsimp only [st2]; rw [hd.hbb, hd.hbe, hd.hbv10]
    by_cases hte : t < st1.bvEnd
    · have h10f_bit : st1.bv10.testBit (t - st1.bvBase) = false := by
        cases hb : st1.bv10.testBit (t - st1.bvBase) with
        | false => rfl
        | true => exact absurd ⟨hbt1, hte, hb⟩ h10f
      have hsplit : st1.bvEnd - t = 1 + (st1.bvEnd - (t + 1)) := by omega
      rw [hsplit, bvPopcount_add]
      have h1 : bvPopcount (st1.bv10 >>> (t - st1.bvBase)) 1 = 0 := by
        simp only [bvPopcount_eq]
        rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add, h10f_bit]; rfl
      have h2 : bvPopcount ((st1.bv10 >>> (t - st1.bvBase)) >>> 1) (st1.bvEnd - (t + 1)) =
          bvPopcount (st1.bv10 >>> (t + 1 - st1.bvBase)) (st1.bvEnd - (t + 1)) := by
        refine bvPopcount_congr fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]; congr 1; omega
      rw [h1, Nat.zero_add, h2]
    · have h0a : st1.bvEnd - (t + 1) = 0 := by omega
      have h0b : st1.bvEnd - t = 0 := by omega
      rw [h0a, h0b]; rfl
  have hfree_c : dynFreeBlocks st2 + 1 = dynFreeBlocks st1 := by
    simp only [dynFreeBlocks_eq]; rw [hbv01_c]; dsimp only [st2]; rw [hd.hN]
    have hle : activeBv01Count st1 ≤ st1.bvEnd - (t + 1) := by
      rw [← hbv01_c]; simp only [activeBv01Count_eq]; dsimp only [st2]; rw [hd.hbe]
      exact bvPopcount_le _ _
    have := h.hbv_win.2.2.1; omega
  have hcur_le : curChains st2 ≤ curChains st1 := by
    have hch : curChains st2 = curChains stD := rfl
    rw [hch]
    by_cases hcur : e.ver = st1.vCur
    · have := (hd.hcur_branch hcur).1; omega
    · have hlt : e.ver < st1.vCur := by
        obtain ⟨_, _, _, hloc⟩ := sgStore_entry_info (sgStoreInv_of_chainCoreRep h) hsg
        rcases hloc with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exact absurd h2 hcur
      rw [(hd.hold_branch hlt).2.1]
  have hpot_c : dynBlockPot w st2 + 80 ≤ dynBlockPot w st1 := by
    have hpD : dynBlockPot w stD + 80 ≤ dynBlockPot w st1 := by
      have := hd.hpot; split_ifs at this <;> omega
    have heq : dynBlockPot w st2 = dynBlockPot w stD := by
      simp only [dynBlockPot_eq]
      have h1 : sgTotalChains st2 = sgTotalChains stD := rfl
      have h2 : sgMissingSlots st2 = sgMissingSlots stD := rfl
      have h3 : sgGoldNum st2 = sgGoldNum stD := rfl
      rw [h1, hbv10_c, ← hd.hbv10_cnt, h2, h3]
    omega
  have hcore2 : ChainCoreRep w mb st2 :=
    chainCoreRep_of_sgStoreInv hinv2 (hd.hN.trans h.hN) (hd.hinit.trans h.hinit)
      (by dsimp only [st2]; rw [hd.hinit]; exact h.hinit_bd)
      (by dsimp only [st2]; rw [hd.hN]; omega)
      hread2 hbv_win2 hbv01_birth2 hbv10_wf2
      (by dsimp only [st2]; rw [hd.hvd, hd.hvc, hd.hN]; exact h.hchain_ver)
  refine ⟨hcore2, hBw_lt, his10_Bw, hlw_Bw, his10_t, hlw_t,
    fun Bu' h1 h2 h3 => by
      dsimp only [st2] at h1 h2 h3; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3
      rw [hptr2_other Bu' (by omega) (by omega)]; exact hBw_nbv10 Bu' (by omega) h2 h3,
    fun Bu' h1 => by dsimp only [st2] at h1; exact hptr2_other Bu' (by omega) (by omega),
    fun B' h1 h2 => ⟨hptr2_other B' h2 h1, his10_other B' h1 h2⟩,
    fun Bu' hge2 => ?_, hd.hbb, hd.hbe, hd.hbv01, hd.hbv10, hd.hvd, hd.hvc,
    hfree_c, hd.hod_le, hcur_le, hpot_c⟩
  dsimp only [st2] at hge2
  have hne_u : Bu' ≠ t := by omega
  constructor
  · intro hn1; rw [hlu_ge Bu' hge2]; exact (hd.hlu_other Bu' hne_u).2 hn1
  · intro id1 s1 e1 bw1 hlu1
    obtain ⟨id2, s2, e2, hluD, hev2⟩ := (hd.hlu_other Bu' hne_u).1 id1 s1 e1 bw1 hlu1
    have hlu2 : lookupSgUnwritten st2 Bu' = some (id2, s2, e2, bw1) :=
      (hlu_ge Bu' hge2).trans hluD
    obtain ⟨_, hsg2, hv2, hp2, _⟩ :=
      (sgStore_lookupSgUnwritten_some_iff hinv2 Bu' id2 s2 e2 bw1).mp hlu2
    have hlw2 : lookupSgWritten st2 bw1 = some (id2, s2, e2, Bu') :=
      (sgStore_lookupSgWritten_some_iff hinv2 bw1 id2 s2 e2 Bu').mpr ⟨hsg2, hv2, hp2⟩
    have hne_bw : B_w ≠ bw1 := fun heq => by subst heq; rw [hlw_Bw] at hlw2; simp at hlw2
    have his10_f : isBv10Written st2 bw1 = false := by
      simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
      rintro ⟨_, hge, _, hlt, hb, hback⟩
      exact (hinv2.hwf id2 e2 s2 Bu' hsg2 hv2).2.2.2.1 _ hge hlt hb (by rw [hp2]; exact hback)
    exact ⟨id2, s2, e2, hlu2, hev2, hlw2, his10_f, hne_bw⟩

end Papers.arxiv_1803_09675
