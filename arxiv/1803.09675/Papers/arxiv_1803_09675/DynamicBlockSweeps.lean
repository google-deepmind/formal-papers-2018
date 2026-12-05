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

public import Papers.arxiv_1803_09675.DynamicBlockSgDel
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Mode `chain` Background Sweeps: `cleanOldChains` and `drainChainsToBv10`

This module proves full `ChainCoreRep`, drain-progress, and amortized potential specifications for:

1. `initBlockMem_after_dead_delete`: initializing the freed partner `B_w` after deleting a dead
   chain preserves `ChainCoreRep` and all counts.
2. `cleanOneOldChain` and `cleanOldChains`: `O(1)` cleanup sweeps from the oldest nonempty subgroup
   (`k = 4` per normal write), strictly decreasing `oldDrainQ` (unless `0`) while preserving
   `oldDrainQ + curChains` and increasing `dynBlockPot` by at most `520` per pop.
3. `drainOneChainToBv10` and `drainChainsToBv10`: `O(1)` drain-to-`bv10` sweeps in the drain zone
   (`k = 8` per write), strictly decreasing `oldDrainQ + curChains` and `sgTotalChains` (and
   `oldDrainQ` unless `0`) while strictly dropping `dynBlockPot` by at least `40` per pop.

## Main results

* `activeBv10Count_setBit_false`, `activeBv10Count_clearBit_true`.
* `initBlockMem_after_dead_delete`.
* `cleanOneOldChain_spec`, `cleanOldChains_spec`.
* `drainOneChainToBv10_spec`, `drainChainsToBv10_spec`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Bitvector Popcount Helpers & Dead-Chain Block Init -/

/-- Setting a false bit at `B_u ∈ [threshold, bvEnd)` increments `activeBv10Count` by `1`. -/
theorem activeBv10Count_setBit_false {w : ℕ} (st : DynBlockState w) {B_u : ℕ}
    (hbt : st.bvBase ≤ st.threshold) (hge : st.threshold ≤ B_u) (hlt : B_u < st.bvEnd)
    (hf : st.bv10.testBit (B_u - st.bvBase) = false) :
    activeBv10Count { st with bv10 := st.bv10 ||| (1 <<< (B_u - st.bvBase)) } =
      activeBv10Count st + 1 := by
  simp only [activeBv10Count_eq]
  have hcongr : bvPopcount ((st.bv10 ||| (1 <<< (B_u - st.bvBase))) >>>
      (st.threshold - st.bvBase)) (st.bvEnd - st.threshold) =
      bvPopcount ((st.bv10 >>> (st.threshold - st.bvBase)) ||| (1 <<< (B_u - st.threshold)))
        (st.bvEnd - st.threshold) := by
    refine bvPopcount_congr fun k _ => ?_
    rw [bv_shiftRight_testBit, testBit_or_one_shiftLeft, testBit_or_one_shiftLeft,
      bv_shiftRight_testBit]
    congr 1; rw [decide_eq_decide]; omega
  rw [hcongr]
  refine bvPopcount_setBit_false (by omega) ?_
  rw [bv_shiftRight_testBit, show B_u - st.threshold + (st.threshold - st.bvBase) =
    B_u - st.bvBase by omega]
  exact hf

/-- Clearing a true bit at `B_u ∈ [threshold, bvEnd)` decrements `activeBv10Count` by `1`. -/
theorem activeBv10Count_clearBit_true {w : ℕ} (st : DynBlockState w) {B_u : ℕ}
    (hbt : st.bvBase ≤ st.threshold) (hge : st.threshold ≤ B_u) (hlt : B_u < st.bvEnd)
    (ht : st.bv10.testBit (B_u - st.bvBase) = true) :
    activeBv10Count { st with bv10 := st.bv10 ^^^ (1 <<< (B_u - st.bvBase)) } + 1 =
      activeBv10Count st := by
  simp only [activeBv10Count_eq]
  have hcongr : bvPopcount ((st.bv10 ^^^ (1 <<< (B_u - st.bvBase))) >>>
      (st.threshold - st.bvBase)) (st.bvEnd - st.threshold) =
      bvPopcount ((st.bv10 >>> (st.threshold - st.bvBase)) ^^^ (1 <<< (B_u - st.threshold)))
        (st.bvEnd - st.threshold) := by
    refine bvPopcount_congr fun k _ => ?_
    rw [bv_shiftRight_testBit, testBit_xor_one_shiftLeft, testBit_xor_one_shiftLeft,
      bv_shiftRight_testBit]
    congr 1; rw [decide_eq_decide]; omega
  rw [hcongr]
  refine bvPopcount_clearBit_true (by omega) ?_
  rw [bv_shiftRight_testBit, show B_u - st.threshold + (st.threshold - st.bvBase) =
    B_u - st.bvBase by omega]
  exact ht

private abbrev Bv10Wf {w : ℕ} (st : DynBlockState w) : Prop :=
  (∀ Bu, st.threshold ≤ Bu → Bu < st.bvEnd →
    st.bv10.testBit (Bu - st.bvBase) = true →
    st.bv01.testBit (Bu - st.bvBase) = false ∧
    let Bw' := st.mem (dynBlockLayout.ptrAddr Bu)
    Bw' < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr Bw') = Bu) ∧
  (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd →
    st.bv10.testBit (B₁ - st.bvBase) = true →
    st.threshold ≤ B₂ → B₂ < st.bvEnd →
    st.bv10.testBit (B₂ - st.bvBase) = true →
    st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) →
      B₁ = B₂)

/-- Helper: initializing the freed partner block `B_w = e.partner s` to `initVal` immediately after
deleting a dead chain `(sgId, s)` via `deleteFromSg` preserves `ChainCoreRep` and all counts. -/
theorem initBlockMem_after_dead_delete {w : ℕ} {mb : DynBlockModel} {st st1 : DynBlockState w}
    {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (h : ChainCoreRep w mb st)
    (hsg : st.sgMap sgId = some e) (hval : e.idx.vals s = some B_u)
    (hdead : isChainLive st e.ver B_u = false)
    (hd : DeleteFromSgPost w st.numBlocks none 0 st sgId e s B_u st1) :
    let st2 := { st1 with mem := initBlockMem st1.mem (e.partner s) st1.initVal }
    ChainCoreRep w mb st2 ∧
    st2.numBlocks = st.numBlocks ∧ st2.threshold = st.threshold ∧
    st2.bvBase = st.bvBase ∧ st2.bvEnd = st.bvEnd ∧
    st2.verDict = st.verDict ∧ st2.vCur = st.vCur ∧
    oldDrainQ st2 = oldDrainQ st1 ∧ curChains st2 = curChains st1 ∧
    oldChains st2 = oldChains st1 ∧ sgTotalChains st2 = sgTotalChains st1 ∧
    dynFreeBlocks st2 = dynFreeBlocks st1 ∧ dynBlockPot w st2 = dynBlockPot w st1 := by
  set B_w := e.partner s
  set st2 : DynBlockState w := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
  have hw_orig := h.hchain_wf sgId e s B_u hsg hval
  have hBw_lt : B_w < st.threshold := hw_orig.1
  have hBw_lt1 : B_w < st1.threshold := by rw [hd.ht]; exact hBw_lt
  have hBw_nbv10 : ∀ Bu, st1.threshold ≤ Bu → Bu < st1.bvEnd →
      st1.bv10.testBit (Bu - st1.bvBase) = true →
      st1.mem (dynBlockLayout.ptrAddr Bu) ≠ B_w := by
    intro Bu h1 h2 h3
    rw [hd.hptr]
    rw [hd.ht] at h1; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3
    exact hw_orig.2.2.2.1 Bu h1 h2 h3
  have hBw_nsg1 : ∀ sgId' e' (s' : Fin w) B_u', st1.sgMap sgId' = some e' →
      e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w :=
    (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
  have hmem2_bd : ∀ a, st2.mem a < 2 ^ w :=
    initBlockMem_bd hd.hinv.hmem_bd (by rw [hd.hinit]; exact h.hinit_bd)
  have hmem2_ne : ∀ a, a / dynBlockLayout.b ≠ B_w → st2.mem a = st1.mem a :=
    fun a hne => initBlockMem_ne hne
  have hptr2_ne : ∀ B', B' ≠ B_w →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') :=
    fun B' hne => hmem2_ne _ (by rw [ptrAddr_div]; exact hne)
  have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
    { huc := hd.hinv.huc, hfull := hd.hinv.hfull,
      ht_le := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.ht_le,
      hw13 := hd.hinv.hw13,
      hmax_bd := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.hmax_bd,
      hmem_bd := hmem2_bd, hbv_base := hd.hinv.hbv_base, hbv_end := hd.hinv.hbv_end,
      hvd := hd.hinv.hvd, hnd_all := hd.hinv.hnd_all, hdom := hd.hinv.hdom,
      hfree_nd := hd.hinv.hfree_nd, hfree_disj := hd.hinv.hfree_disj,
      hact_lt := hd.hinv.hact_lt, hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
      hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
      hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full, hlatest := hd.hinv.hlatest,
      hextra := hd.hinv.hextra,
      hwf := fun sgId' e' s' B_u' hsg' hv' => by
        have hw1 := hd.hinv.hwf sgId' e' s' B_u' hsg' hv'
        have hne_p : e'.partner s' ≠ B_w := hBw_nsg1 sgId' e' s' B_u' hsg' hv'
        have hsgA : st2.mem (dynSgIdAddr (e'.partner s')) = sgId' :=
          (hmem2_ne _ (by rw [dynSgIdAddr_div]; exact hne_p)).trans hw1.2.1
        have hslA : st2.mem (dynSlotAddr (e'.partner s')) = s'.val :=
          (hmem2_ne _ (by rw [dynSlotAddr_div]; exact hne_p)).trans hw1.2.2.1
        refine ⟨hw1.1, hsgA, hslA, fun Bu2 h1 h2 h3 => ?_, hw1.2.2.2.2.1, fun hlive => ?_⟩
        · dsimp only [st2] at h1; rw [hptr2_ne Bu2 (by omega)]; exact hw1.2.2.2.1 Bu2 h1 h2 h3
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlive
          refine ⟨h1, by dsimp only [st2]; rw [hd.hN]; exact h2,
            (hptr2_ne _ hne_p).trans h3, (hptr2_ne B_u' (by omega)).trans h4, h5, h6⟩ }
  have hbv10_wf2 : Bv10Wf st2 := by
    constructor
    · intro Bu h1 h2 h3
      have hne_u : Bu ≠ B_w := by dsimp only [st2] at h1; omega
      have hp1 : st2.mem (dynBlockLayout.ptrAddr Bu) = st.mem (dynBlockLayout.ptrAddr Bu) :=
        (hptr2_ne Bu hne_u).trans (hd.hptr Bu)
      have hne_w : st2.mem (dynBlockLayout.ptrAddr Bu) ≠ B_w := by
        rw [hptr2_ne Bu hne_u]; exact hBw_nbv10 Bu h1 h2 h3
      have h1' : st.threshold ≤ Bu := by dsimp only [st2] at h1; rw [← hd.ht]; exact h1
      have h2' : Bu < st.bvEnd := by dsimp only [st2] at h2; rw [← hd.hbe]; exact h2
      have h3' : st.bv10.testBit (Bu - st.bvBase) = true := by
        dsimp only [st2] at h3; rw [← hd.hbb, ← hd.hbv10]; exact h3
      obtain ⟨h01, hlt_w, hback⟩ := h.hbv10_wf.1 Bu h1' h2' h3'
      refine ⟨by dsimp only [st2]; rw [hd.hbb, hd.hbv01]; exact h01,
        by rw [hp1]; dsimp only [st2]; rw [hd.ht]; exact hlt_w, ?_⟩
      rw [hptr2_ne _ hne_w, hd.hptr, hp1]; exact hback
    · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
      dsimp only [st2] at h1 h2 h3 h4 h5 h6
      have hne1 : B₁ ≠ B_w := by omega
      have hne2 : B₂ ≠ B_w := by omega
      rw [hptr2_ne B₁ hne1, hptr2_ne B₂ hne2, hd.hptr, hd.hptr] at heq
      rw [hd.ht] at h1 h4; rw [hd.hbe] at h2 h5; rw [hd.hbb, hd.hbv10] at h3 h6
      exact h.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have his10_eq : ∀ B', isBv10Written st2 B' = isBv10Written st1 B' := by
    intro B'
    by_cases hB : B' = B_w
    · subst hB
      have hf1 : isBv10Written st1 B_w = false := by
        simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
        rintro ⟨_, hge, _, hlt, hb10, hback⟩
        exact hBw_nbv10 _ hge hlt hb10 hback
      have hf2 : isBv10Written st2 B_w = false := by
        simp only [isBv10Written_eq]; dsimp only [st2]; rw [decide_eq_false_iff_not]
        rintro ⟨_, hge, _, hlt, hb10, hback⟩
        rw [initBlockMem_ne (by rw [ptrAddr_div]; omega)] at hback
        exact hBw_nbv10 _ hge hlt hb10 hback
      rw [hf1, hf2]
    · simp only [isBv10Written_eq]
      rw [hptr2_ne B' hB, decide_eq_decide]
      dsimp only [st2]
      constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
      · exact ⟨h1, h2, h3, h4, h5,
          by rw [initBlockMem_ne (by rw [ptrAddr_div]; omega)] at h6; exact h6⟩
      · exact ⟨h1, h2, h3, h4, h5,
          by rw [initBlockMem_ne (by rw [ptrAddr_div]; omega)]; exact h6⟩
  have hlw_eq : ∀ B', lookupSgWritten st2 B' = lookupSgWritten st1 B' := by
    intro B'
    by_cases hB : B' = B_w
    · subst hB
      rw [hd.hlw_Bw]
      exact (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr fun id' e' s' bu' hsg' hv' =>
        hBw_nsg1 id' e' s' bu' hsg' hv'
    · simp only [lookupSgWritten_eq]
      have h1 : st2.useChain = st1.useChain := rfl
      have h2 : st2.threshold = st1.threshold := rfl
      have h3 : st2.sgMap = st1.sgMap := rfl
      rw [h1, h2, h3, hmem2_ne (dynSgIdAddr B') (by rw [dynSgIdAddr_div]; exact hB),
        hmem2_ne (dynSlotAddr B') (by rw [dynSlotAddr_div]; exact hB)]
  have hlu_eq : ∀ Bu', lookupSgUnwritten st2 Bu' = lookupSgUnwritten st1 Bu' := by
    intro Bu'
    simp only [lookupSgUnwritten_eq]
    have h1 : st2.useChain = st1.useChain := rfl
    have h2 : st2.threshold = st1.threshold := rfl
    have h3 : st2.numBlocks = st1.numBlocks := rfl
    rw [h1, h2, h3]
    by_cases hcond : st1.useChain = true ∧ st1.threshold ≤ Bu' ∧ Bu' < st1.numBlocks
    · simp only [hcond, and_self, ↓reduceIte]
      have hne_u : Bu' ≠ B_w := by omega
      rw [hptr2_ne Bu' hne_u, hlw_eq]
      by_cases hbw : st1.mem (dynBlockLayout.ptrAddr Bu') = B_w
      · rw [hbw, hd.hlw_Bw]; split_ifs <;> rfl
      · rw [hptr2_ne _ hbw]; rfl
    · simp [hcond]
  have hread2 : ∀ i < st2.numBlocks * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := by
    intro i hi
    have hi0 : i < st.numBlocks * dynBlockLayout.b := by
      dsimp only [st2] at hi; rw [hd.hN] at hi; exact hi
    rw [← h.hread i hi0]
    have hfull1 : st1.fullInit = false := hd.hfull.trans h.hfull
    by_cases hB : i / dynBlockLayout.b = B_w
    · have hlt2 : i / dynBlockLayout.b < st2.threshold := by rw [hB]; exact hBw_lt1
      have h10_1 : isBv10Written st1 B_w = false := by
        simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
        rintro ⟨_, hge, _, hlt, hb10, hback⟩
        exact hBw_nbv10 _ hge hlt hb10 hback
      have h10_2 : isBv10Written st2 (i / dynBlockLayout.b) = false := by
        rw [hB, his10_eq, h10_1]
      have hlw_2 : lookupSgWritten st2 (i / dynBlockLayout.b) = none := by
        rw [hB, hlw_eq, hd.hlw_Bw]
      rw [chainRead_lt_plain st2 hfull1 hlt2 h10_2 hlw_2]
      dsimp only [st2]
      rw [initBlockMem_eq hB, hd.hinit]
      have h10_0 : isBv10Written st (i / dynBlockLayout.b) = false := by
        rw [hB]; simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
        rintro ⟨_, hge, _, hlt, hb10, hback⟩
        exact hw_orig.2.2.2.1 _ hge hlt hb10 hback
      have hlw_0 : lookupSgWritten st (i / dynBlockLayout.b) = some (sgId, s, e, B_u) := by
        rw [hB]
        exact (sgStore_lookupSgWritten_some_iff (sgStoreInv_of_chainCoreRep h)
          B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩
      rw [chainRead_lt_sg st h.hfull (by rw [hB]; exact hBw_lt) h10_0 hlw_0]
    · rw [← deleteFromSg_read_eq (sgStoreInv_of_chainCoreRep h)
        (fun Bu h1 h2 h3 => (h.hbv10_wf.1 Bu h1 h2 h3).2.1) hd hB (Or.inl hdead)]
      by_cases hlt1 : i / dynBlockLayout.b < st1.threshold
      · cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st2 hfull1 hlt1 ((his10_eq _).trans h10),
            chainRead_lt_bv10 st1 hfull1 hlt1 h10]
        | false =>
          have h10' : isBv10Written st2 (i / dynBlockLayout.b) = false := (his10_eq _).trans h10
          cases hlw : lookupSgWritten st1 (i / dynBlockLayout.b) with
          | some val =>
            rcases val with ⟨id1, s1, e1, bu1⟩
            rw [chainRead_lt_sg st2 hfull1 hlt1 h10' ((hlw_eq _).trans hlw),
              chainRead_lt_sg st1 hfull1 hlt1 h10 hlw]
          | none =>
            rw [chainRead_lt_plain st2 hfull1 hlt1 h10' ((hlw_eq _).trans hlw),
              chainRead_lt_plain st1 hfull1 hlt1 h10 hlw]
            exact hmem2_ne i hB
      · have hge1 : st1.threshold ≤ i / dynBlockLayout.b := by omega
        by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
            st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
        · rw [chainRead_ge_bv01 st2 hfull1 hge1 h01.1 h01.2.1 h01.2.2,
            chainRead_ge_bv01 st1 hfull1 hge1 h01.1 h01.2.1 h01.2.2]
          exact hmem2_ne i hB
        · by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧
              i / dynBlockLayout.b < st1.bvEnd ∧
              st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
          · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
              cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
              | false => rfl
              | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
            rw [chainRead_ge_bv10 st2 hfull1 hge1 h10.1 h10.2.1 h01f h10.2.2,
              chainRead_ge_bv10 st1 hfull1 hge1 h10.1 h10.2.1 h01f h10.2.2, hptr2_ne _ hB]
            have hne_p : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) ≠ B_w :=
              hBw_nbv10 _ hge1 h10.2.1 h10.2.2
            have hlt_p : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) <
                st1.threshold := by
              rw [hd.hptr, hd.ht]
              exact (h.hbv10_wf.1 _ (by rw [← hd.ht]; exact hge1)
                (by rw [← hd.hbe]; exact h10.2.1)
                (by rw [← hd.hbb, ← hd.hbv10]; exact h10.2.2)).2.1
            have hdiv_mem := chainedDataAddr_div_mem (B_w := st1.mem (dynBlockLayout.ptrAddr
              (i / dynBlockLayout.b))) (B_u := i / dynBlockLayout.b)
              (r := i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
            exact hmem2_ne _
              (by rcases hdiv_mem with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> assumption)
          · cases hlu : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
            | none =>
              rw [chainRead_ge_00 st2 hfull1 hge1 h01 h10 ((hlu_eq _).trans hlu),
                chainRead_ge_00 st1 hfull1 hge1 h01 h10 hlu]
            | some val =>
              rcases val with ⟨id1, s1, e1, bw1⟩
              rw [chainRead_ge_sg st2 hfull1 hge1 h01 h10 ((hlu_eq _).trans hlu),
                chainRead_ge_sg st1 hfull1 hge1 h01 h10 hlu]
              obtain ⟨_, hsg1, hv1, hp1, _⟩ :=
                (sgStore_lookupSgUnwritten_some_iff hd.hinv _ id1 s1 e1 bw1).mp hlu
              have hne_bw1 : bw1 ≠ B_w := by
                rw [← hp1]; exact hBw_nsg1 id1 e1 s1 _ hsg1 hv1
              have hlt_bw1 : bw1 < st1.threshold := by
                rw [← hp1]; exact (hd.hinv.hwf id1 e1 s1 _ hsg1 hv1).1
              have hdiv_mem := chainedDataAddr_div_mem (B_w := bw1) (B_u := i / dynBlockLayout.b)
                (r := i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
              exact hmem2_ne _
                (by rcases hdiv_mem with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> assumption)
  have hcore2 : ChainCoreRep w mb st2 :=
    chainCoreRep_of_sgStoreInv hinv2 (hd.hN.trans h.hN) (hd.hinit.trans h.hinit)
      (by dsimp only [st2]; rw [hd.hinit]; exact h.hinit_bd)
      (by dsimp only [st2]; rw [hd.ht, hd.hN]; exact h.ht_lt)
      hread2
      (by dsimp only [st2]; rw [hd.hbb, hd.ht, hd.hbe, hd.hN, hd.hbv01, hd.hbv10]; exact h.hbv_win)
      (by dsimp only [st2]; rw [hd.ht, hd.hbe, hd.hbv01, hd.hbb]; exact h.hbv01_birth)
      hbv10_wf2 (by dsimp only [st2]; rw [hd.hvd, hd.hvc, hd.hN]; exact h.hchain_ver)
  exact ⟨hcore2, hd.hN, hd.ht, hd.hbb, hd.hbe, hd.hvd, hd.hvc, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: `cleanOneOldChain` and `cleanOldChains` -/

/-- Specification of one `cleanOneOldChain` pop from the oldest nonempty old-version subgroup. -/
theorem cleanOneOldChain_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) :
    let st' := cleanOneOldChain st
    ChainCoreRep w mb st' ∧
    st'.numBlocks = st.numBlocks ∧ st'.threshold = st.threshold ∧
    st'.bvBase = st.bvBase ∧ st'.bvEnd = st.bvEnd ∧
    st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧
    dynFreeBlocks st' = dynFreeBlocks st ∧
    oldDrainQ st' + curChains st' ≤ oldDrainQ st + curChains st ∧
    (oldDrainQ st' + 1 ≤ oldDrainQ st ∨ oldDrainQ st' = 0) ∧
    dynBlockPot w st' ≤ dynBlockPot w st + 520 := by
  have hw13 : 13 ≤ w := chainCore_w_ge h
  simp only [cleanOneOldChain_eq]
  cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
  | none =>
    dsimp only
    have hod0 : oldDrainQ st = 0 := by
      have hsub0 : oldSubgroups st = 0 := (oldSubgroups_eq_zero_iff st).mpr hfv
      simp only [oldDrainQ_eq]; simp [hsub0]
    exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, Or.inr hod0, by omega⟩
  | some v =>
    dsimp only
    obtain ⟨_, hv_lt, hv_ne, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
    have hv_lt' : v < st.vCur := by omega
    cases hvs : st.verSgs v with
    | nil => exact absurd hvs hv_ne
    | cons sgId rest =>
      dsimp only
      have hmem_v : sgId ∈ st.verSgs v := by rw [hvs]; simp
      obtain ⟨e, hsg, he_inv, he_ver, he_pos⟩ :=
        (h.hchain_inv.2.2.2.2.2.2.2.2.2.1 v hv_lt').2 sgId hmem_v
      rw [hsg]; dsimp only
      have hfm_ne : e.idx.findMax ≠ none := fun hn => by
        have := (DynamicSubgroup.findMax_none_iff_size_zero he_inv.1).mp hn; omega
      cases hfm : e.idx.findMax with
      | none => exact absurd hfm hfm_ne
      | some p =>
        rcases p with ⟨s, B_u⟩
        dsimp only
        have hval : e.idx.vals s = some B_u :=
          (DynamicSubgroup.findMax_spec he_inv.1).2 s B_u hfm |>.1
        have hmem_act : sgId ∈ allActiveSgIds st :=
          (mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, hv_lt', hmem_v⟩)
        set B_w := e.partner s
        set st1 := deleteFromSg st sgId s
        have hd : DeleteFromSgPost w st.numBlocks none 0 st sgId e s B_u st1 :=
          deleteFromSg_spec (sgStoreInv_of_chainCoreRep h) hmem_act hsg hval
        have hhead : (st.verSgs e.ver).head? = some sgId := by rw [he_ver, hvs]; rfl
        have hod1_dec : oldDrainQ st1 + 1 ≤ oldDrainQ st :=
          hd.hod_dec (by omega) (by rw [he_ver]; exact hfv) hhead
        obtain ⟨hold1, hcur1, _⟩ := hd.hold_branch (by omega)
        have hlive_eq : isChainLive st1 e.ver B_u = isChainLive st e.ver B_u := by
          simp only [isChainLive_eq]; rw [hd.hvc, hd.hvd]
        have hw_orig := h.hchain_wf sgId e s B_u hsg hval
        by_cases hcond : isChainLive st1 e.ver B_u = true ∧
            st1.threshold ≤ B_u ∧ B_u < st1.numBlocks
        · -- Live chain: reinsert `(B_u, B_w)` into `latestSg` at `vCur`.
          simp only [hcond, and_self, ↓reduceIte]
          have hlive0 : isChainLive st e.ver B_u = true := by rw [← hlive_eq]; exact hcond.1
          obtain ⟨hBu_ge0, hBu_lt0, hptr_w0, hptr_u0, hnbv0, _⟩ := hw_orig.2.2.2.2.2 hlive0
          have hBw_lt1 : B_w < st1.threshold := by rw [hd.ht]; exact hw_orig.1
          have hBw_nbv10 : ∀ Bu', st1.threshold ≤ Bu' → Bu' < st1.bvEnd →
              st1.bv10.testBit (Bu' - st1.bvBase) = true →
              st1.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w := by
            intro Bu' h1 h2 h3
            rw [hd.hptr]
            rw [hd.ht] at h1; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3
            exact hw_orig.2.2.2.1 Bu' h1 h2 h3
          have hBw_nsg1 : ∀ sgId' e' (s' : Fin w) B_u', st1.sgMap sgId' = some e' →
              e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w :=
            (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
          have hBu_nlive1 : ∀ sgId' e' (s' : Fin w), st1.sgMap sgId' = some e' →
              e'.idx.vals s' = some B_u → isChainLive st1 e'.ver B_u = false := by
            intro sgId' e' s' hsg' hv'
            cases hl' : isChainLive st1 e'.ver B_u with
            | false => rfl
            | true =>
              have hsome := (sgStore_lookupSgUnwritten_some_iff hd.hinv B_u sgId' s' e'
                (e'.partner s')).mpr ⟨by rw [hd.hN]; exact hBu_lt0, hsg', hv', rfl, hl'⟩
              rw [hd.hlu_Bu_live hlive0] at hsome; simp at hsome
          have hBu_nbv1 : st1.bvBase ≤ B_u → B_u < st1.bvEnd →
              st1.bv01.testBit (B_u - st1.bvBase) = false ∧
              st1.bv10.testBit (B_u - st1.bvBase) = false := by
            rw [hd.hbb, hd.hbe, hd.hbv01, hd.hbv10]; exact hnbv0
          have hins : InsertIntoLatestPost w st.numBlocks st1 B_u B_w
              (insertIntoLatest st1 B_u B_w).1 (insertIntoLatest st1 B_u B_w).2.1
              (insertIntoLatest st1 B_u B_w).2.2 :=
            insertIntoLatest_raw_spec hd.hinv hBw_lt1 hBu_lt0 (by rw [hd.ht]; exact hBu_ge0)
              hBw_nbv10 hBw_nsg1 hBu_nlive1 hBu_nbv1
          set st2 := (insertIntoLatest st1 B_u B_w).1
          have hmem_sp := mem_update_sgSlot_spec st1.mem B_w
            (insertIntoLatest st1 B_u B_w).2.1 (insertIntoLatest st1 B_u B_w).2.2
          have hins_ptr : ∀ B', st2.mem (dynBlockLayout.ptrAddr B') =
              st1.mem (dynBlockLayout.ptrAddr B') := fun B' => by
            rw [hins.hmem]; exact hmem_sp.2.2.1 B'
          have hins_ch : ∀ B₁ B₂ r, B₁ ≠ B₂ → r < dynBlockLayout.b →
              st2.mem (dynBlockLayout.chainedDataAddr B₁ B₂ r) =
                st1.mem (dynBlockLayout.chainedDataAddr B₁ B₂ r) := fun B₁ B₂ r hne hr => by
            rw [hins.hmem]; exact hmem_sp.2.2.2.1 B₁ B₂ r hne hr
          have hins_other : ∀ a, a / dynBlockLayout.b ≠ B_w → st2.mem a = st1.mem a :=
            fun a hne => by rw [hins.hmem]; exact hmem_sp.2.2.2.2.2 a hne
          obtain ⟨s_ins, _, e_ins, hsg_ins, _, hver_ins, hval_ins, hpart_ins, hchain_disj⟩ :=
            hins.hslot
          have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 := by
            have := hins.hinv_of_ptrs ((hd.hptr B_w).trans hptr_w0) ((hd.hptr B_u).trans hptr_u0)
            rw [hins.hN, hd.hN]; exact this
          have hbv10_wf2 : Bv10Wf st2 := by
            constructor
            · intro Bu h1 h2 h3
              dsimp only
              rw [hins.hbb, hins.hbv01, hins.ht, hins_ptr Bu, hins_ptr, hd.hbb, hd.hbv01, hd.ht,
                hd.hptr Bu, hd.hptr]
              rw [hins.ht, hd.ht] at h1; rw [hins.hbe, hd.hbe] at h2
              rw [hins.hbb, hins.hbv10, hd.hbb, hd.hbv10] at h3
              exact h.hbv10_wf.1 Bu h1 h2 h3
            · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
              rw [hins_ptr, hins_ptr, hd.hptr, hd.hptr] at heq
              rw [hins.ht, hd.ht] at h1 h4; rw [hins.hbe, hd.hbe] at h2 h5
              rw [hins.hbb, hins.hbv10, hd.hbb, hd.hbv10] at h3 h6
              exact h.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
          have his10_21 : ∀ B', isBv10Written st2 B' = isBv10Written st1 B' := fun B' => by
            simp only [isBv10Written_eq]
            rw [hins.ht, hins.hbb, hins.hbe, hins.hbv10, decide_eq_decide, hins_ptr, hins_ptr]
          have hlw2_Bw : ∃ id2 s2 e2, lookupSgWritten st2 B_w = some (id2, s2, e2, B_u) :=
            ⟨_, s_ins, e_ins, (sgStore_lookupSgWritten_some_iff hinv2 B_w _ s_ins e_ins B_u).mpr
              ⟨hsg_ins, hval_ins, hpart_ins⟩⟩
          have hlu2_Bu : ∃ id2 s2 e2, lookupSgUnwritten st2 B_u = some (id2, s2, e2, B_w) :=
            ⟨_, s_ins, e_ins, (sgStore_lookupSgUnwritten_some_iff hinv2 B_u _ s_ins e_ins B_w).mpr
              ⟨by rw [hins.hN, hd.hN]; exact hBu_lt0, hsg_ins, hval_ins, hpart_ins,
                by simp only [isChainLive_eq]; rw [hver_ins, hins.hvc]; simp⟩⟩
          have hlw2_other : ∀ B', B' ≠ B_w →
              (lookupSgWritten st2 B' = none ↔ lookupSgWritten st1 B' = none) ∧
              (∀ id1 s1 e1 bu1, lookupSgWritten st1 B' = some (id1, s1, e1, bu1) →
                ∃ id2 s2 e2, lookupSgWritten st2 B' = some (id2, s2, e2, bu1)) := by
            intro B' hneB
            have hfwd : ∀ id1 s1 e1 bu1, lookupSgWritten st1 B' = some (id1, s1, e1, bu1) →
                ∃ id2 s2 e2, lookupSgWritten st2 B' = some (id2, s2, e2, bu1) := by
              intro id1 s1 e1 bu1 hlw1
              obtain ⟨hsg1, hv1, hp1⟩ :=
                (sgStore_lookupSgWritten_some_iff hd.hinv B' id1 s1 e1 bu1).mp hlw1
              obtain ⟨e2, hsg2, hv2, _, hp2⟩ := hins.hold_entries id1 e1 s1 bu1 hsg1 hv1
              exact ⟨id1, s1, e2, (sgStore_lookupSgWritten_some_iff hinv2 B' id1 s1 e2 bu1).mpr
                ⟨hsg2, hv2, hp2.trans hp1⟩⟩
            refine ⟨⟨fun hn2 => ?_, fun hn1 => ?_⟩, hfwd⟩
            · cases hlw1 : lookupSgWritten st1 B' with
              | none => rfl
              | some val =>
                rcases val with ⟨id1, s1, e1, bu1⟩
                obtain ⟨id2, s2, e2, hlw2⟩ := hfwd id1 s1 e1 bu1 hlw1
                rw [hn2] at hlw2; simp at hlw2
            · refine (sgStore_lookupSgWritten_none_iff hinv2 B').mpr
                fun id2 e2 s2 bu2 hsg2 hv2 hp2 => ?_
              rcases hchain_disj id2 e2 s2 bu2 hsg2 hv2 with ⟨_, rfl, _, rfl⟩ |
                ⟨e0, hsg0, hv0, _, hp0⟩
              · exact hneB (hp2.symm.trans hpart_ins)
              · exact (sgStore_lookupSgWritten_none_iff hd.hinv B').mp hn1 id2 e0 s2 bu2 hsg0 hv0
                  (hp0.symm.trans hp2)
          have hlu2_other : ∀ Bu', Bu' ≠ B_u →
              (lookupSgUnwritten st2 Bu' = none ↔ lookupSgUnwritten st1 Bu' = none) ∧
              (∀ id1 s1 e1 bw1, lookupSgUnwritten st1 Bu' = some (id1, s1, e1, bw1) →
                ∃ id2 s2 e2, lookupSgUnwritten st2 Bu' = some (id2, s2, e2, bw1)) := by
            intro Bu' hneU
            have hlv_eq : ∀ ver blk, isChainLive st2 ver blk = isChainLive st1 ver blk :=
              fun ver blk => by simp only [isChainLive_eq]; rw [hins.hvc, hins.hvd]
            have hfwd : ∀ id1 s1 e1 bw1, lookupSgUnwritten st1 Bu' = some (id1, s1, e1, bw1) →
                ∃ id2 s2 e2, lookupSgUnwritten st2 Bu' = some (id2, s2, e2, bw1) := by
              intro id1 s1 e1 bw1 hlu1
              obtain ⟨hN1, hsg1, hv1, hp1, hl1⟩ :=
                (sgStore_lookupSgUnwritten_some_iff hd.hinv Bu' id1 s1 e1 bw1).mp hlu1
              obtain ⟨e2, hsg2, hv2, hev2, hp2⟩ := hins.hold_entries id1 e1 s1 Bu' hsg1 hv1
              exact ⟨id1, s1, e2, (sgStore_lookupSgUnwritten_some_iff hinv2 Bu' id1 s1 e2 bw1).mpr
                ⟨by rw [hins.hN]; exact hN1, hsg2, hv2, hp2.trans hp1,
                  by rw [hlv_eq, hev2]; exact hl1⟩⟩
            refine ⟨⟨fun hn2 => ?_, fun hn1 => ?_⟩, hfwd⟩
            · cases hlu1 : lookupSgUnwritten st1 Bu' with
              | none => rfl
              | some val =>
                rcases val with ⟨id1, s1, e1, bw1⟩
                obtain ⟨id2, s2, e2, hlu2⟩ := hfwd id1 s1 e1 bw1 hlu1
                rw [hn2] at hlu2; simp at hlu2
            · cases hlu2 : lookupSgUnwritten st2 Bu' with
              | none => rfl
              | some val =>
                rcases val with ⟨id2, s2, e2, bw2⟩
                obtain ⟨hN2, hsg2, hv2, hp2, hl2⟩ :=
                  (sgStore_lookupSgUnwritten_some_iff hinv2 Bu' id2 s2 e2 bw2).mp hlu2
                rcases hchain_disj id2 e2 s2 Bu' hsg2 hv2 with ⟨_, _, hbu, _⟩ |
                  ⟨e0, hsg0, hv0, hev0, hp0⟩
                · exact absurd hbu hneU
                · rw [hlv_eq, hev0] at hl2
                  have hsome := (sgStore_lookupSgUnwritten_some_iff hd.hinv Bu' id2 s2 e0 bw2).mpr
                    ⟨by rw [← hins.hN]; exact hN2, hsg0, hv0, hp0.symm.trans hp2, hl2⟩
                  rw [hn1] at hsome; simp at hsome
          have hread2 : ∀ i < st2.numBlocks * dynBlockLayout.b,
              (dynBlockRead st2 i).1 = mb.val i := by
            intro i hi
            have hi0 : i < st.numBlocks * dynBlockLayout.b := by
              rw [hins.hN, hd.hN] at hi; exact hi
            rw [← h.hread i hi0]
            have hfull1 : st1.fullInit = false := hd.hfull.trans h.hfull
            have hfull2 : st2.fullInit = false := hins.hfull.trans hfull1
            by_cases hB : i / dynBlockLayout.b = B_w
            · have hlt2 : i / dynBlockLayout.b < st2.threshold := by
                rw [hB, hins.ht]; exact hBw_lt1
              have h10_0 : isBv10Written st B_w = false := by
                simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
                rintro ⟨_, hge, _, hlt, hb10, hback⟩
                exact hw_orig.2.2.2.1 _ hge hlt hb10 hback
              have h10_1 : isBv10Written st1 B_w = false := by
                simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
                rintro ⟨_, hge, _, hlt, hb10, hback⟩
                exact hBw_nbv10 _ hge hlt hb10 hback
              have h10_2 : isBv10Written st2 (i / dynBlockLayout.b) = false := by
                rw [hB, his10_21, h10_1]
              obtain ⟨id2, s2, e2, hlw2⟩ := hlw2_Bw
              have hlw0 : lookupSgWritten st B_w = some (sgId, s, e, B_u) :=
                (sgStore_lookupSgWritten_some_iff (sgStoreInv_of_chainCoreRep h)
                  B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩
              rw [chainRead_lt_sg st2 hfull2 hlt2 h10_2 (by rw [hB]; exact hlw2),
                chainRead_lt_sg st h.hfull (by rw [hB]; exact hw_orig.1) (by rw [hB]; exact h10_0)
                  (by rw [hB]; exact hlw0),
                hins.hinit, hd.hinit]
            · by_cases hU : i / dynBlockLayout.b = B_u
              · have hge0 : st.threshold ≤ i / dynBlockLayout.b := by rw [hU]; exact hBu_ge0
                have hge2 : st2.threshold ≤ i / dynBlockLayout.b := by
                  rw [hins.ht, hd.ht]; exact hge0
                have h01_0 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧
                    i / dynBlockLayout.b < st.bvEnd ∧
                    st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true) := by
                  rw [hU]; rintro ⟨h1, h2, h3⟩; rw [(hnbv0 h1 h2).1] at h3; simp at h3
                have h10_0 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧
                    i / dynBlockLayout.b < st.bvEnd ∧
                    st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true) := by
                  rw [hU]; rintro ⟨h1, h2, h3⟩; rw [(hnbv0 h1 h2).2] at h3; simp at h3
                have h01_2 : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                    i / dynBlockLayout.b < st2.bvEnd ∧
                    st2.bv01.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                  rw [hins.hbb, hins.hbe, hins.hbv01, hd.hbb, hd.hbe, hd.hbv01]; exact h01_0
                have h10_2 : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                    i / dynBlockLayout.b < st2.bvEnd ∧
                    st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                  rw [hins.hbb, hins.hbe, hins.hbv10, hd.hbb, hd.hbe, hd.hbv10]; exact h10_0
                obtain ⟨id2, s2, e2, hlu2⟩ := hlu2_Bu
                have hlu0 : lookupSgUnwritten st B_u = some (sgId, s, e, B_w) :=
                  (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h)
                    B_u sgId s e B_w).mpr ⟨hBu_lt0, hsg, hval, rfl, hlive0⟩
                rw [chainRead_ge_sg st2 hfull2 hge2 h01_2 h10_2 (by rw [hU]; exact hlu2),
                  chainRead_ge_sg st h.hfull hge0 h01_0 h10_0 (by rw [hU]; exact hlu0)]
                exact (hins_ch B_w (i / dynBlockLayout.b) (i % dynBlockLayout.b)
                  (by omega) (Nat.mod_lt i (by decide))).trans
                  (hd.hch B_w (i / dynBlockLayout.b) (i % dynBlockLayout.b)
                    (by omega) (Nat.mod_lt i (by decide)))
              · rw [← deleteFromSg_read_eq (sgStoreInv_of_chainCoreRep h)
                  (fun Bu h1 h2 h3 => (h.hbv10_wf.1 Bu h1 h2 h3).2.1) hd hB (Or.inr hU)]
                by_cases hlt1 : i / dynBlockLayout.b < st1.threshold
                · have hlt2 : i / dynBlockLayout.b < st2.threshold := by rw [hins.ht]; exact hlt1
                  cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
                  | true =>
                    rw [chainRead_lt_bv10 st2 hfull2 hlt2 ((his10_21 _).trans h10),
                      chainRead_lt_bv10 st1 hfull1 hlt1 h10, hins.hinit]
                  | false =>
                    have h10' : isBv10Written st2 (i / dynBlockLayout.b) = false :=
                      (his10_21 _).trans h10
                    cases hlw1 : lookupSgWritten st1 (i / dynBlockLayout.b) with
                    | some val =>
                      rcases val with ⟨id1, s1, e1, bu1⟩
                      obtain ⟨id2, s2, e2, hlw2⟩ := (hlw2_other _ hB).2 id1 s1 e1 bu1 hlw1
                      rw [chainRead_lt_sg st2 hfull2 hlt2 h10' hlw2,
                        chainRead_lt_sg st1 hfull1 hlt1 h10 hlw1, hins.hinit]
                    | none =>
                      have hlw2 : lookupSgWritten st2 (i / dynBlockLayout.b) = none :=
                        (hlw2_other _ hB).1.mpr hlw1
                      rw [chainRead_lt_plain st2 hfull2 hlt2 h10' hlw2,
                        chainRead_lt_plain st1 hfull1 hlt1 h10 hlw1]
                      exact hins_other i hB
                · have hge1 : st1.threshold ≤ i / dynBlockLayout.b := by omega
                  have hge2 : st2.threshold ≤ i / dynBlockLayout.b := by rw [hins.ht]; exact hge1
                  by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧
                      i / dynBlockLayout.b < st1.bvEnd ∧
                      st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
                  · have h01' : st2.bvBase ≤ i / dynBlockLayout.b ∧
                        i / dynBlockLayout.b < st2.bvEnd ∧
                        st2.bv01.testBit (i / dynBlockLayout.b - st2.bvBase) = true := by
                      rw [hins.hbb, hins.hbe, hins.hbv01]; exact h01
                    rw [chainRead_ge_bv01 st2 hfull2 hge2 h01'.1 h01'.2.1 h01'.2.2,
                      chainRead_ge_bv01 st1 hfull1 hge1 h01.1 h01.2.1 h01.2.2]
                    exact hins_other i hB
                  · have h01' : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                        i / dynBlockLayout.b < st2.bvEnd ∧
                        st2.bv01.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                      rw [hins.hbb, hins.hbe, hins.hbv01]; exact h01
                    by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧
                        i / dynBlockLayout.b < st1.bvEnd ∧
                        st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
                    · have h10' : st2.bvBase ≤ i / dynBlockLayout.b ∧
                          i / dynBlockLayout.b < st2.bvEnd ∧
                          st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true := by
                        rw [hins.hbb, hins.hbe, hins.hbv10]; exact h10
                      have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
                        cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
                        | false => rfl
                        | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
                      have h01f' :
                          st2.bv01.testBit (i / dynBlockLayout.b - st2.bvBase) = false := by
                        rw [hins.hbb, hins.hbv01]; exact h01f
                      rw [chainRead_ge_bv10 st2 hfull2 hge2 h10'.1 h10'.2.1 h01f' h10'.2.2,
                        chainRead_ge_bv10 st1 hfull1 hge1 h10.1 h10.2.1 h01f h10.2.2, hins_ptr]
                      have hlt_p : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) <
                          st1.threshold := by
                        rw [hd.hptr, hd.ht]
                        exact (h.hbv10_wf.1 _ (by rw [← hd.ht]; exact hge1)
                          (by rw [← hd.hbe]; exact h10.2.1)
                          (by rw [← hd.hbb, ← hd.hbv10]; exact h10.2.2)).2.1
                      exact hins_ch _ (i / dynBlockLayout.b) (i % dynBlockLayout.b) (by omega)
                        (Nat.mod_lt i (by decide))
                    · have h10' : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                          i / dynBlockLayout.b < st2.bvEnd ∧
                          st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                        rw [hins.hbb, hins.hbe, hins.hbv10]; exact h10
                      cases hlu1 : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
                      | none =>
                        have hlu2 : lookupSgUnwritten st2 (i / dynBlockLayout.b) = none :=
                          (hlu2_other _ hU).1.mpr hlu1
                        rw [chainRead_ge_00 st2 hfull2 hge2 h01' h10' hlu2,
                          chainRead_ge_00 st1 hfull1 hge1 h01 h10 hlu1, hins.hinit]
                      | some val =>
                        rcases val with ⟨id1, s1, e1, bw1⟩
                        obtain ⟨id2, s2, e2, hlu2⟩ := (hlu2_other _ hU).2 id1 s1 e1 bw1 hlu1
                        have hbw1_lt : bw1 < st1.threshold := by
                          obtain ⟨_, hsg1, hv1, hp1, _⟩ :=
                            (sgStore_lookupSgUnwritten_some_iff hd.hinv _ id1 s1 e1 bw1).mp hlu1
                          rw [← hp1]; exact (hd.hinv.hwf id1 e1 s1 _ hsg1 hv1).1
                        rw [chainRead_ge_sg st2 hfull2 hge2 h01' h10' hlu2,
                          chainRead_ge_sg st1 hfull1 hge1 h01 h10 hlu1]
                        exact hins_ch bw1 (i / dynBlockLayout.b) (i % dynBlockLayout.b)
                          (by omega) (Nat.mod_lt i (by decide))
          have hcore2 : ChainCoreRep w mb st2 :=
            chainCoreRep_of_sgStoreInv hinv2 (hins.hN.trans (hd.hN.trans h.hN))
              (hins.hinit.trans (hd.hinit.trans h.hinit))
              (by rw [hins.hinit, hd.hinit]; exact h.hinit_bd)
              (by rw [hins.ht, hins.hN, hd.ht, hd.hN]; exact h.ht_lt)
              hread2 (by rw [hins.hbb, hins.ht, hins.hbe, hins.hN, hins.hbv01, hins.hbv10,
                hd.hbb, hd.ht, hd.hbe, hd.hN, hd.hbv01, hd.hbv10]; exact h.hbv_win)
              (by rw [hins.ht, hins.hbe, hins.hbv01, hins.hbb, hd.ht, hd.hbe, hd.hbv01, hd.hbb]
                  exact h.hbv01_birth)
              hbv10_wf2 (by rw [hins.hvd, hins.hvc, hins.hN, hd.hvd, hd.hvc, hd.hN]
                            exact h.hchain_ver)
          have hpot2 : dynBlockPot w st2 ≤ dynBlockPot w st + 520 := by
            obtain ⟨_, _, _, hv_lt2w, _, _⟩ := h.hchain_ver
            have hgold2 : sgGoldNum st2 ≤ sgGoldNum st + 2 * w := by
              have h1 := hins.hgold
              have h2 := hd.hgold
              rw [hd.hvc] at h1
              omega
            have hdiv : (6 * sgGoldNum st2) / w ≤ (6 * sgGoldNum st) / w + 12 := by
              have hle : 6 * sgGoldNum st2 ≤ 6 * sgGoldNum st + 12 * w := by omega
              calc (6 * sgGoldNum st2) / w
                  ≤ (6 * sgGoldNum st + 12 * w) / w := Nat.div_le_div_right hle
                _ = (6 * sgGoldNum st) / w + 12 := Nat.add_mul_div_right _ 12 (by omega)
            have htot2 : sgTotalChains st2 = sgTotalChains st := by
              have := hins.htot_ch; have := hd.htot; omega
            have hmiss2 : sgMissingSlots st2 ≤ sgMissingSlots st + 1 := by
              have := hins.hmiss; have hmd := hd.hmiss
              simp only [he_ver, hv_lt', ↓reduceIte] at hmd
              omega
            simp only [dynBlockPot_eq]
            rw [htot2, hins.hbv10_cnt, hd.hbv10_cnt, hins.hvc, hd.hvc, hins.hvd, hd.hvd]
            omega
          exact ⟨hcore2, hins.hN.trans hd.hN, hins.ht.trans hd.ht, hins.hbb.trans hd.hbb,
            hins.hbe.trans hd.hbe, hins.hvd.trans hd.hvd, hins.hvc.trans hd.hvc,
            hins.hfree.trans hd.hfree,
            by rw [hins.hod, hins.hcur_ch, hcur1]; omega,
            Or.inl (by rw [hins.hod]; exact hod1_dec), hpot2⟩
        · -- Dead chain: initialize `B_w` to `initVal`.
          simp only [hcond, ↓reduceIte]
          have hdead : isChainLive st e.ver B_u = false := by
            cases hl : isChainLive st e.ver B_u with
            | false => rfl
            | true =>
              obtain ⟨h1, h2, _⟩ := hw_orig.2.2.2.2.2 hl
              exact absurd ⟨by rw [hlive_eq]; exact hl, by rw [hd.ht]; exact h1,
                by rw [hd.hN]; exact h2⟩ hcond
          obtain ⟨hcore2, hN2, ht2, hbb2, hbe2, hvd2, hvc2, hod2, hcur2, _, _, hfree2, hpot2⟩ :=
            initBlockMem_after_dead_delete h hsg hval hdead hd
          have hpot_le : dynBlockPot w st1 ≤ dynBlockPot w st := by
            have := hd.hpot; split_ifs at this <;> omega
          exact ⟨hcore2, hN2, ht2, hbb2, hbe2, hvd2, hvc2, hfree2.trans hd.hfree,
            by rw [hod2, hcur2, hcur1]; omega,
            Or.inl (by rw [hod2]; exact hod1_dec), by rw [hpot2]; omega⟩

/-- Specification of `cleanOldChains k st` (`k` consecutive old-version cleanup pops). -/
theorem cleanOldChains_spec {w : ℕ} {mb : DynBlockModel} :
    ∀ k (st : DynBlockState w), ChainCoreRep w mb st →
      let st' := cleanOldChains k st
      ChainCoreRep w mb st' ∧
      st'.numBlocks = st.numBlocks ∧ st'.threshold = st.threshold ∧
      st'.bvBase = st.bvBase ∧ st'.bvEnd = st.bvEnd ∧
      st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧
      dynFreeBlocks st' = dynFreeBlocks st ∧
      oldDrainQ st' + curChains st' ≤ oldDrainQ st + curChains st ∧
      (oldDrainQ st' + k ≤ oldDrainQ st ∨ oldDrainQ st' = 0) ∧
      dynBlockPot w st' ≤ dynBlockPot w st + k * 520
  | 0, st, h => by
    rw [cleanOldChains_zero]
    exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, Or.inl (by omega), by omega⟩
  | k + 1, st, h => by
    rw [cleanOldChains_succ]
    obtain ⟨h1, hN1, ht1, hbb1, hbe1, hvd1, hvc1, hfr1, hsum1, hod1, hpot1⟩ :=
      cleanOneOldChain_spec h
    obtain ⟨h2, hN2, ht2, hbb2, hbe2, hvd2, hvc2, hfr2, hsum2, hod2, hpot2⟩ :=
      cleanOldChains_spec k (cleanOneOldChain st) h1
    refine ⟨h2, hN2.trans hN1, ht2.trans ht1, hbb2.trans hbb1, hbe2.trans hbe1,
      hvd2.trans hvd1, hvc2.trans hvc1, hfr2.trans hfr1, le_trans hsum2 hsum1, ?_, ?_⟩
    · rcases hod2 with hdec2 | hz2
      · rcases hod1 with hdec1 | hz1
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inr hz2
    · calc dynBlockPot w (cleanOldChains k (cleanOneOldChain st))
          ≤ dynBlockPot w (cleanOneOldChain st) + k * 520 := hpot2
        _ ≤ dynBlockPot w st + 520 + k * 520 := by omega
        _ = dynBlockPot w st + (k + 1) * 520 := by rw [Nat.add_mul, Nat.one_mul]; omega

/-! ## Section 3: `drainOneChainToBv10` and `drainChainsToBv10` -/

/-- Specification of one `drainOneChainToBv10` pop when the bitvector window covers
`[threshold, numBlocks)`. -/
theorem drainOneChainToBv10_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st)
    (hwin_eq : st.bvBase = st.threshold ∧ st.bvEnd = st.numBlocks) :
    let st' := drainOneChainToBv10 st
    ChainCoreRep w mb st' ∧
    st'.numBlocks = st.numBlocks ∧ st'.threshold = st.threshold ∧
    st'.bvBase = st'.threshold ∧ st'.bvEnd = st'.numBlocks ∧
    st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧
    dynFreeBlocks st' = dynFreeBlocks st ∧
    ((oldDrainQ st' + curChains st' + 1 ≤ oldDrainQ st + curChains st ∧
        sgTotalChains st' + 1 = sgTotalChains st ∧
        (oldDrainQ st' + 1 ≤ oldDrainQ st ∨ oldDrainQ st' = 0) ∧
        dynBlockPot w st' + 40 ≤ dynBlockPot w st) ∨
      (st' = st ∧ sgTotalChains st = 0 ∧ oldDrainQ st = 0 ∧ curChains st = 0 ∧
        st.latestSg = none ∧ st.curFull = [] ∧
        firstNonEmptyVer st.verSgs 0 st.vCur = none)) := by
  -- Classify whether `S` is empty or has an active subgroup to pop.
  have hpick :
      (sgTotalChains st = 0 ∧ oldDrainQ st = 0 ∧ curChains st = 0 ∧
        st.latestSg = none ∧ st.curFull = [] ∧ firstNonEmptyVer st.verSgs 0 st.vCur = none) ∨
      (∃ sgId e, sgId ∈ allActiveSgIds st ∧ st.sgMap sgId = some e ∧
        e.Inv ∧ 0 < e.idx.size ∧
        ((e.ver < st.vCur ∧ firstNonEmptyVer st.verSgs 0 st.vCur = some e.ver ∧
            (st.verSgs e.ver).head? = some sgId) ∨
          (e.ver = st.vCur ∧ firstNonEmptyVer st.verSgs 0 st.vCur = none ∧
            ((∃ rest, st.curFull = sgId :: rest) ∨
              (st.curFull = [] ∧ st.latestSg = some sgId))))) := by
    cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
    | some v =>
      obtain ⟨_, hv_lt, hv_ne, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
      cases hvs : st.verSgs v with
      | nil => exact absurd hvs hv_ne
      | cons sgId rest =>
        have hmem_v : sgId ∈ st.verSgs v := by rw [hvs]; simp
        obtain ⟨e, hsg, he_inv, he_ver, he_pos⟩ :=
          (h.hchain_inv.2.2.2.2.2.2.2.2.2.1 v (by omega)).2 sgId hmem_v
        refine Or.inr ⟨sgId, e,
          (mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, by omega, hmem_v⟩),
          hsg, he_inv, he_pos,
          Or.inl ⟨by omega, by rw [he_ver], by rw [he_ver, hvs]; rfl⟩⟩
    | none =>
      cases hcf : st.curFull with
      | cons sgId rest =>
        have hmem_cf : sgId ∈ st.curFull := by rw [hcf]; simp
        obtain ⟨e, hsg, he_inv, he_ver, he_sz⟩ :=
          h.hchain_inv.2.2.2.2.2.2.2.2.2.2.2.1 sgId hmem_cf
        have hw13 := chainCore_w_ge h
        refine Or.inr ⟨sgId, e,
          (mem_allActiveSgIds_iff st sgId).mpr (Or.inr (Or.inl hmem_cf)),
          hsg, he_inv, by omega, Or.inr ⟨he_ver, rfl, Or.inl ⟨rest, rfl⟩⟩⟩
      | nil =>
        cases hls : st.latestSg with
        | some lid =>
          obtain ⟨e, hsg, he_inv, he_ver, he_pos, _⟩ :=
            h.hchain_inv.2.2.2.2.2.2.2.2.2.2.2.2 lid hls
          refine Or.inr ⟨lid, e,
            (mem_allActiveSgIds_iff st lid).mpr (Or.inr (Or.inr hls)),
            hsg, he_inv, he_pos, Or.inr ⟨he_ver, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
        | none =>
          have hsub0 : oldSubgroups st = 0 := (oldSubgroups_eq_zero_iff st).mpr hfv
          have hod0 : oldDrainQ st = 0 := by simp only [oldDrainQ_eq]; simp [hsub0]
          have hold0 : oldChains st = 0 := by
            simp only [oldChains_eq]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hlen0 : (st.verSgs v).length = 0 := by
              have hle : (st.verSgs v).length ≤ oldSubgroups st := by
                simp only [oldSubgroups_eq]
                have := Finset.add_sum_erase (Finset.range st.vCur)
                  (fun u => (st.verSgs u).length) hv
                omega
              omega
            rw [List.length_eq_zero_iff.mp hlen0]; rfl
          have hcur0 : curChains st = 0 := by simp only [curChains_eq]; rw [hcf, hls]; rfl
          exact Or.inl ⟨by simp only [sgTotalChains_eq]; omega, hod0, hcur0, rfl, rfl, rfl⟩
  rcases hpick with ⟨htot0, hod0, hcur0, hls, hcf, hfv⟩ |
    ⟨sgId, e, hmem_act, hsg, he_inv, he_pos, hbranch⟩
  · have hst_eq : drainOneChainToBv10 st = st := by
      simp only [drainOneChainToBv10_eq]; simp [hfv, hcf, hls]
    rw [hst_eq]
    exact ⟨h, rfl, rfl, hwin_eq.1, hwin_eq.2, rfl, rfl, rfl,
      Or.inr ⟨rfl, htot0, hod0, hcur0, hls, hcf, hfv⟩⟩
  · have hfm_ne : e.idx.findMax ≠ none := fun hn => by
      have := (DynamicSubgroup.findMax_none_iff_size_zero he_inv.1).mp hn; omega
    cases hfm : e.idx.findMax with
    | none => exact absurd hfm hfm_ne
    | some p =>
      rcases p with ⟨s, B_u⟩
      have hval : e.idx.vals s = some B_u :=
        (DynamicSubgroup.findMax_spec he_inv.1).2 s B_u hfm |>.1
      set B_w := e.partner s
      set st1 := deleteFromSg st sgId s
      have hst_unfold : drainOneChainToBv10 st =
          if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < st1.numBlocks ∧
              st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd then
            { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
          else
            { st1 with mem := initBlockMem st1.mem B_w st1.initVal } := by
        simp only [drainOneChainToBv10_eq]
        rcases hbranch with ⟨_, hfv, hhd⟩ | ⟨_, hfv, ⟨rest, hcf⟩ | ⟨hcf, hls⟩⟩
        · rw [hfv]; dsimp only; rw [hhd]; dsimp only; rw [hsg]; dsimp only; rw [hfm]
        · rw [hfv]; dsimp only; rw [hcf]; dsimp only; rw [hsg]; dsimp only; rw [hfm]
        · rw [hfv]; dsimp only; rw [hcf]; dsimp only; rw [hls]; dsimp only
          rw [hsg]; dsimp only; rw [hfm]
      rw [hst_unfold]
      have hd : DeleteFromSgPost w st.numBlocks none 0 st sgId e s B_u st1 :=
        deleteFromSg_spec (sgStoreInv_of_chainCoreRep h) hmem_act hsg hval
      have hprog1 : oldDrainQ st1 + curChains st1 + 1 ≤ oldDrainQ st + curChains st ∧
          (oldDrainQ st1 + 1 ≤ oldDrainQ st ∨ oldDrainQ st1 = 0) := by
        rcases hbranch with ⟨hlt, hfv, hhd⟩ | ⟨heq, hfv, _⟩
        · have hdec := hd.hod_dec hlt hfv hhd
          have hcur := (hd.hold_branch hlt).2.1
          exact ⟨by omega, Or.inl hdec⟩
        · have hsub0 : oldSubgroups st = 0 := (oldSubgroups_eq_zero_iff st).mpr hfv
          have hod0 : oldDrainQ st = 0 := by simp only [oldDrainQ_eq]; simp [hsub0]
          obtain ⟨hcur, _, hod1⟩ := hd.hcur_branch heq
          exact ⟨by omega, Or.inr (by omega)⟩
      have hlive_eq : isChainLive st1 e.ver B_u = isChainLive st e.ver B_u := by
        simp only [isChainLive_eq]; rw [hd.hvc, hd.hvd]
      have hw_orig := h.hchain_wf sgId e s B_u hsg hval
      by_cases hcond : isChainLive st1 e.ver B_u = true ∧ st1.threshold ≤ B_u ∧
          B_u < st1.numBlocks ∧ st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd
      · -- Live chain: set `bv10[B_u - bvBase] := true`!
        simp only [hcond, and_self, ↓reduceIte]
        set st2 : DynBlockState w := { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
        have hlive0 : isChainLive st e.ver B_u = true := by rw [← hlive_eq]; exact hcond.1
        obtain ⟨hBu_ge0, hBu_lt0, hptr_w0, hptr_u0, hnbv0, _⟩ := hw_orig.2.2.2.2.2 hlive0
        have hBu_nbv1 : st1.bv01.testBit (B_u - st1.bvBase) = false ∧
            st1.bv10.testBit (B_u - st1.bvBase) = false := by
          rw [hd.hbb, hd.hbv01, hd.hbv10]
          exact hnbv0 (by rw [← hd.hbb]; exact hcond.2.2.2.1)
            (by rw [← hd.hbe]; exact hcond.2.2.2.2)
        have hBw_lt1 : B_w < st1.threshold := by rw [hd.ht]; exact hw_orig.1
        have hBw_nbv10 : ∀ Bu', st1.threshold ≤ Bu' → Bu' < st1.bvEnd →
            st1.bv10.testBit (Bu' - st1.bvBase) = true →
            st1.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w := by
          intro Bu' h1 h2 h3
          rw [hd.hptr]
          rw [hd.ht] at h1; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3
          exact hw_orig.2.2.2.1 Bu' h1 h2 h3
        have hBw_nsg1 : ∀ sgId' e' (s' : Fin w) B_u', st1.sgMap sgId' = some e' →
            e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w :=
          (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
        have hBu_nlive1 : ∀ sgId' e' (s' : Fin w), st1.sgMap sgId' = some e' →
            e'.idx.vals s' = some B_u → isChainLive st1 e'.ver B_u = false := by
          intro sgId' e' s' hsg' hv'
          cases hl' : isChainLive st1 e'.ver B_u with
          | false => rfl
          | true =>
            have hsome := (sgStore_lookupSgUnwritten_some_iff hd.hinv B_u sgId' s' e'
              (e'.partner s')).mpr ⟨by rw [hd.hN]; exact hBu_lt0, hsg', hv', rfl, hl'⟩
            rw [hd.hlu_Bu_live hlive0] at hsome; simp at hsome
        have hbv10_bit : ∀ k, st2.bv10.testBit k =
            (st1.bv10.testBit k || decide (k = B_u - st1.bvBase)) :=
          fun k => testBit_or_one_shiftLeft st1.bv10 (B_u - st1.bvBase) k
        have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
          { huc := hd.hinv.huc, hfull := hd.hinv.hfull,
            ht_le := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.ht_le,
            hw13 := hd.hinv.hw13,
            hmax_bd := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.hmax_bd,
            hmem_bd := hd.hinv.hmem_bd, hbv_base := hd.hinv.hbv_base, hbv_end := hd.hinv.hbv_end,
            hvd := hd.hinv.hvd, hnd_all := hd.hinv.hnd_all, hdom := hd.hinv.hdom,
            hfree_nd := hd.hinv.hfree_nd, hfree_disj := hd.hinv.hfree_disj,
            hact_lt := hd.hinv.hact_lt, hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
            hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
            hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full,
            hlatest := hd.hinv.hlatest, hextra := hd.hinv.hextra,
            hwf := fun sgId' e' s' B_u' hsg' hv' => by
              have hw1 := hd.hinv.hwf sgId' e' s' B_u' hsg' hv'
              refine ⟨hw1.1, hw1.2.1, hw1.2.2.1, fun Bu2 h1 h2 h3 => ?_, hw1.2.2.2.2.1,
                fun hlive => ?_⟩
              · rw [hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h3
                rcases h3 with h3a | h3b
                · exact hw1.2.2.2.1 Bu2 h1 h2 h3a
                · have hBu_eq : Bu2 = B_u := by
                    have := hd.hinv.hbv_base; dsimp only [st2] at h1 h3b; omega
                  rw [hBu_eq]; dsimp only [st2]; rw [hd.hptr, hptr_u0]
                  exact (hBw_nsg1 sgId' e' s' B_u' hsg' hv').symm
              · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlive
                have hne_u : B_u' ≠ B_u := fun heq => by
                  subst heq; have hf := hBu_nlive1 sgId' e' s' hsg' hv'
                  have hlv1 : isChainLive st1 e'.ver B_u' = true := hlive
                  rw [hf] at hlv1; simp at hlv1
                refine ⟨h1, by dsimp only [st2]; rw [hd.hN]; exact h2, h3, h4,
                  fun hb1 hb2 => ?_, h6⟩
                refine ⟨(h5 hb1 hb2).1, ?_⟩
                rw [hbv10_bit, (h5 hb1 hb2).2, Bool.false_or, decide_eq_false_iff_not]
                dsimp only [st2] at hb1 ⊢; omega }
        have hbv_win2 : st2.bvBase ≤ st2.threshold ∧ st2.bvBase ≤ st2.bvEnd ∧
            st2.bvEnd ≤ st2.numBlocks ∧ st2.bvEnd - st2.bvBase ≤ 64 * w ∧
            (∀ k, st2.bvEnd - st2.bvBase ≤ k →
              st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false) := by
          have hw0 := h.hbv_win
          refine ⟨by dsimp only [st2]; rw [hd.hbb, hd.ht]; exact hw0.1,
            by dsimp only [st2]; rw [hd.hbb, hd.hbe]; exact hw0.2.1,
            by dsimp only [st2]; rw [hd.hbe, hd.hN]; exact hw0.2.2.1,
            by dsimp only [st2]; rw [hd.hbe, hd.hbb]; exact hw0.2.2.2.1, fun k hk => ?_⟩
          have hk0 : st.bvEnd - st.bvBase ≤ k := by
            dsimp only [st2] at hk; rw [hd.hbe, hd.hbb] at hk; exact hk
          refine ⟨by dsimp only [st2]; rw [hd.hbv01]; exact (hw0.2.2.2.2 k hk0).1, ?_⟩
          rw [hbv10_bit, hd.hbv10, (hw0.2.2.2.2 k hk0).2, Bool.false_or, decide_eq_false_iff_not]
          dsimp only [st2] at hk; omega
        have hbv10_wf2 : Bv10Wf st2 := by
          constructor
          · intro Bu h1 h2 h3
            rw [hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h3
            rcases h3 with h3a | h3b
            · dsimp only [st2] at h1 h2 h3a ⊢
              rw [hd.ht] at h1; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3a
              rw [hd.hbb, hd.hbv01, hd.ht, hd.hptr, hd.hptr]
              exact h.hbv10_wf.1 Bu h1 h2 h3a
            · have hBu_eq : Bu = B_u := by
                have := hd.hinv.hbv_base; dsimp only [st2] at h1 h3b; omega
              rw [hBu_eq]
              refine ⟨hBu_nbv1.1, by dsimp only [st2]; rw [hd.hptr, hptr_u0]; exact hBw_lt1, ?_⟩
              change st1.mem (dynBlockLayout.ptrAddr (st1.mem (dynBlockLayout.ptrAddr B_u))) = B_u
              rw [hd.hptr B_u, hptr_u0, hd.hptr B_w, hptr_w0]
          · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
            rw [hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h3 h6
            have hbase1 := hd.hinv.hbv_base
            rcases h3 with h3a | h3b <;> rcases h6 with h6a | h6b
            · dsimp only [st2] at h1 h2 h3a h4 h5 h6a heq
              rw [hd.ht] at h1 h4; rw [hd.hbe] at h2 h5; rw [hd.hbb, hd.hbv10] at h3a h6a
              rw [hd.hptr, hd.hptr] at heq
              exact h.hbv10_wf.2 B₁ B₂ h1 h2 h3a h4 h5 h6a heq
            · have hB2 : B₂ = B_u := by dsimp only [st2] at h4 h6b; omega
              rw [hB2] at heq; dsimp only [st2] at heq; rw [hd.hptr B_u, hptr_u0] at heq
              exact absurd heq (hBw_nbv10 B₁ h1 h2 h3a)
            · have hB1 : B₁ = B_u := by dsimp only [st2] at h1 h3b; omega
              rw [hB1] at heq; dsimp only [st2] at heq; rw [hd.hptr B_u, hptr_u0] at heq
              exact absurd heq.symm (hBw_nbv10 B₂ h4 h5 h6a)
            · dsimp only [st2] at h1 h4 h3b h6b; omega
        have his10_2 : ∀ B', isBv10Written st2 B' =
            if B' = B_w then true else isBv10Written st1 B' := by
          intro B'
          by_cases hB : B' = B_w
          · subst hB; simp only [↓reduceIte]; simp only [isBv10Written_eq]; dsimp only [st2]
            rw [decide_eq_true_iff, hd.hptr, hptr_w0, hd.hptr, hptr_u0, hbv10_bit]
            exact ⟨hBw_lt1, hcond.2.1, hcond.2.2.2.1, hcond.2.2.2.2, by simp, rfl⟩
          · simp only [hB, ↓reduceIte]; simp only [isBv10Written_eq]; dsimp only [st2]
            rw [decide_eq_decide]
            constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
            · rw [hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h5
              rcases h5 with h5a | h5b
              · exact ⟨h1, h2, h3, h4, h5a, h6⟩
              · have hBu_eq : st1.mem (dynBlockLayout.ptrAddr B') = B_u := by omega
                rw [hBu_eq, hd.hptr, hptr_u0] at h6; exact absurd h6.symm hB
            · exact ⟨h1, h2, h3, h4, by rw [hbv10_bit, h5]; rfl, h6⟩
        have hread2 : ∀ i < st2.numBlocks * dynBlockLayout.b,
            (dynBlockRead st2 i).1 = mb.val i := by
          intro i hi
          have hi0 : i < st.numBlocks * dynBlockLayout.b := by
            dsimp only [st2] at hi; rw [hd.hN] at hi; exact hi
          rw [← h.hread i hi0]
          have hfull1 : st1.fullInit = false := hd.hfull.trans h.hfull
          by_cases hB : i / dynBlockLayout.b = B_w
          · have h10_2 : isBv10Written st2 (i / dynBlockLayout.b) = true := by
              rw [hB, his10_2]; simp
            have h10_0 : isBv10Written st B_w = false := by
              simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
              rintro ⟨_, hge, _, hlt, hb10, hback⟩
              exact hw_orig.2.2.2.1 _ hge hlt hb10 hback
            have hlw0 : lookupSgWritten st B_w = some (sgId, s, e, B_u) :=
              (sgStore_lookupSgWritten_some_iff (sgStoreInv_of_chainCoreRep h)
                B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩
            rw [chainRead_lt_bv10 st2 hfull1 (by rw [hB]; exact hBw_lt1) h10_2,
              chainRead_lt_sg st h.hfull (by rw [hB]; exact hw_orig.1) (by rw [hB]; exact h10_0)
                (by rw [hB]; exact hlw0),
              hd.hinit]
          · by_cases hU : i / dynBlockLayout.b = B_u
            · have hge0 : st.threshold ≤ i / dynBlockLayout.b := by rw [hU]; exact hBu_ge0
              have hge2 : st2.threshold ≤ i / dynBlockLayout.b := by
                dsimp only [st2]; rw [hd.ht]; exact hge0
              have h01_0 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧
                  i / dynBlockLayout.b < st.bvEnd ∧
                  st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true) := by
                rw [hU]; rintro ⟨h1, h2, h3⟩; rw [(hnbv0 h1 h2).1] at h3; simp at h3
              have h10_0 : ¬(st.bvBase ≤ i / dynBlockLayout.b ∧
                  i / dynBlockLayout.b < st.bvEnd ∧
                  st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true) := by
                rw [hU]; rintro ⟨h1, h2, h3⟩; rw [(hnbv0 h1 h2).2] at h3; simp at h3
              have hlu0 : lookupSgUnwritten st B_u = some (sgId, s, e, B_w) :=
                (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h)
                  B_u sgId s e B_w).mpr ⟨hBu_lt0, hsg, hval, rfl, hlive0⟩
              have h10_2 : st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true := by
                rw [hU, hbv10_bit]; dsimp only [st2]; simp
              rw [chainRead_ge_bv10 st2 hfull1 hge2 (by rw [hU]; exact hcond.2.2.2.1)
                  (by rw [hU]; exact hcond.2.2.2.2) (by rw [hU]; exact hBu_nbv1.1) h10_2,
                chainRead_ge_sg st h.hfull hge0 h01_0 h10_0 (by rw [hU]; exact hlu0)]
              dsimp only [st2]; rw [hU, hd.hptr, hptr_u0]
              exact hd.hch B_w B_u (i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
            · rw [← deleteFromSg_read_eq (sgStoreInv_of_chainCoreRep h)
                (fun Bu h1 h2 h3 => (h.hbv10_wf.1 Bu h1 h2 h3).2.1) hd hB (Or.inr hU)]
              have h10_eq : isBv10Written st2 (i / dynBlockLayout.b) =
                  isBv10Written st1 (i / dynBlockLayout.b) := by
                rw [his10_2]; simp [hB]
              by_cases hlt1 : i / dynBlockLayout.b < st1.threshold
              · cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
                | true =>
                  rw [chainRead_lt_bv10 st2 hfull1 hlt1 (h10_eq.trans h10),
                    chainRead_lt_bv10 st1 hfull1 hlt1 h10]
                | false =>
                  cases hlw : lookupSgWritten st1 (i / dynBlockLayout.b) with
                  | some val =>
                    rcases val with ⟨id1, s1, e1, bu1⟩
                    rw [chainRead_lt_sg st2 hfull1 hlt1 (h10_eq.trans h10) hlw,
                      chainRead_lt_sg st1 hfull1 hlt1 h10 hlw]
                  | none =>
                    rw [chainRead_lt_plain st2 hfull1 hlt1 (h10_eq.trans h10) hlw,
                      chainRead_lt_plain st1 hfull1 hlt1 h10 hlw]
              · have hge1 : st1.threshold ≤ i / dynBlockLayout.b := by omega
                have hbit_eq : st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) =
                    st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) := by
                  rw [hbv10_bit]; dsimp only [st2]
                  have hne_sub : i / dynBlockLayout.b - st1.bvBase ≠ B_u - st1.bvBase := by
                    have := hd.hinv.hbv_base; omega
                  simp [hne_sub]
                by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧
                    i / dynBlockLayout.b < st1.bvEnd ∧
                    st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
                · rw [chainRead_ge_bv01 st2 hfull1 hge1 h01.1 h01.2.1 h01.2.2,
                    chainRead_ge_bv01 st1 hfull1 hge1 h01.1 h01.2.1 h01.2.2]
                · by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧
                      i / dynBlockLayout.b < st1.bvEnd ∧
                      st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
                  · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
                      cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
                      | false => rfl
                      | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
                    rw [chainRead_ge_bv10 st2 hfull1 hge1 h10.1 h10.2.1 h01f
                        (hbit_eq.trans h10.2.2),
                      chainRead_ge_bv10 st1 hfull1 hge1 h10.1 h10.2.1 h01f h10.2.2]
                  · have h10' : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                        i / dynBlockLayout.b < st2.bvEnd ∧
                        st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                      rintro ⟨h1, h2, h3⟩; rw [hbit_eq] at h3; exact h10 ⟨h1, h2, h3⟩
                    cases hlu : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
                    | none =>
                      rw [chainRead_ge_00 st2 hfull1 hge1 h01 h10' hlu,
                        chainRead_ge_00 st1 hfull1 hge1 h01 h10 hlu]
                    | some val =>
                      rcases val with ⟨id1, s1, e1, bw1⟩
                      rw [chainRead_ge_sg st2 hfull1 hge1 h01 h10' hlu,
                        chainRead_ge_sg st1 hfull1 hge1 h01 h10 hlu]
        have hcore2 : ChainCoreRep w mb st2 :=
          chainCoreRep_of_sgStoreInv hinv2 (hd.hN.trans h.hN) (hd.hinit.trans h.hinit)
            (by dsimp only [st2]; rw [hd.hinit]; exact h.hinit_bd)
            (by dsimp only [st2]; rw [hd.ht, hd.hN]; exact h.ht_lt)
            hread2 hbv_win2
            (by dsimp only [st2]; rw [hd.ht, hd.hbe, hd.hbv01, hd.hbb]; exact h.hbv01_birth)
            hbv10_wf2 (by dsimp only [st2]; rw [hd.hvd, hd.hvc, hd.hN]; exact h.hchain_ver)
        have hbv10_inc : activeBv10Count st2 = activeBv10Count st1 + 1 :=
          activeBv10Count_setBit_false st1 hd.hinv.hbv_base hcond.2.1 hcond.2.2.2.2 hBu_nbv1.2
        have hpot2 : dynBlockPot w st2 + 40 ≤ dynBlockPot w st := by
          have hpot1 : dynBlockPot w st1 + 80 ≤ dynBlockPot w st := by
            have := hd.hpot; split_ifs at this <;> omega
          have heq : dynBlockPot w st2 = dynBlockPot w st1 + 40 := by
            simp only [dynBlockPot_eq]
            have h1 : sgTotalChains st2 = sgTotalChains st1 := rfl
            have h2 : sgMissingSlots st2 = sgMissingSlots st1 := rfl
            have h3 : sgGoldNum st2 = sgGoldNum st1 := rfl
            rw [h1, hbv10_inc, h2, h3]; dsimp only [st2]; omega
          omega
        exact ⟨hcore2, hd.hN, hd.ht,
          by rw [show st2.bvBase = st1.bvBase from rfl, show st2.threshold = st1.threshold from rfl,
            hd.hbb, hd.ht, hwin_eq.1],
          by rw [show st2.bvEnd = st1.bvEnd from rfl, show st2.numBlocks = st1.numBlocks from rfl,
            hd.hbe, hd.hN, hwin_eq.2],
          hd.hvd, hd.hvc, hd.hfree,
          Or.inl ⟨hprog1.1, hd.htot, hprog1.2, hpot2⟩⟩
      · -- Dead chain: since `bvBase = threshold ∧ bvEnd = numBlocks`, `isChainLive = false`!
        simp only [hcond, ↓reduceIte]
        have hdead : isChainLive st e.ver B_u = false := by
          cases hl : isChainLive st e.ver B_u with
          | false => rfl
          | true =>
            obtain ⟨h1, h2, _⟩ := hw_orig.2.2.2.2.2 hl
            exact absurd ⟨by rw [hlive_eq]; exact hl, by rw [hd.ht]; exact h1,
              by rw [hd.hN]; exact h2, by rw [hd.hbb, hwin_eq.1]; exact h1,
              by rw [hd.hbe, hwin_eq.2]; exact h2⟩ hcond
        obtain ⟨hcore2, hN2, ht2, hbb2, hbe2, hvd2, hvc2, hod2, hcur2, _, htot2, hfree2,
          hpot2⟩ := initBlockMem_after_dead_delete h hsg hval hdead hd
        have hpot_le : dynBlockPot w st1 + 80 ≤ dynBlockPot w st := by
          have := hd.hpot; split_ifs at this <;> omega
        exact ⟨hcore2, hN2, ht2, by rw [hbb2, ht2, hwin_eq.1], by rw [hbe2, hN2, hwin_eq.2],
          hvd2, hvc2, hfree2.trans hd.hfree,
          Or.inl ⟨by rw [hod2, hcur2]; exact hprog1.1, by rw [htot2]; exact hd.htot,
            by rw [hod2]; exact hprog1.2, by rw [hpot2]; omega⟩⟩

/-- Specification of `drainChainsToBv10 k st` (`k` consecutive drain-to-`bv10` pops). -/
theorem drainChainsToBv10_spec {w : ℕ} {mb : DynBlockModel} :
    ∀ k (st : DynBlockState w), ChainCoreRep w mb st →
      st.bvBase = st.threshold ∧ st.bvEnd = st.numBlocks →
      let st' := drainChainsToBv10 k st
      ChainCoreRep w mb st' ∧
      st'.numBlocks = st.numBlocks ∧ st'.threshold = st.threshold ∧
      st'.bvBase = st'.threshold ∧ st'.bvEnd = st'.numBlocks ∧
      st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧
      dynFreeBlocks st' = dynFreeBlocks st ∧
      dynBlockPot w st' ≤ dynBlockPot w st ∧
      ((oldDrainQ st' + curChains st' + k ≤ oldDrainQ st + curChains st ∧
          (oldDrainQ st' + k ≤ oldDrainQ st ∨ oldDrainQ st' = 0)) ∨
        (sgTotalChains st' = 0 ∧ oldDrainQ st' = 0 ∧ curChains st' = 0 ∧
          st'.latestSg = none ∧ st'.curFull = [] ∧
          firstNonEmptyVer st'.verSgs 0 st'.vCur = none))
  | 0, st, h, hwin => by
    rw [drainChainsToBv10_zero]
    exact ⟨h, rfl, rfl, hwin.1, hwin.2, rfl, rfl, rfl, le_rfl,
      Or.inl ⟨by omega, Or.inl (by omega)⟩⟩
  | k + 1, st, h, hwin => by
    rw [drainChainsToBv10_succ]
    obtain ⟨h1, hN1, ht1, hbb1, hbe1, hvd1, hvc1, hfr1, hstep1⟩ :=
      drainOneChainToBv10_spec h hwin
    obtain ⟨h2, hN2, ht2, hbb2, hbe2, hvd2, hvc2, hfr2, hpot2, hprog2⟩ :=
      drainChainsToBv10_spec k (drainOneChainToBv10 st) h1 ⟨hbb1, hbe1⟩
    rcases hstep1 with ⟨hsum1, _, hod1, hpot1⟩ | ⟨heq1, htot0, hod0, hcur0, hls, hcf, hfv⟩
    · refine ⟨h2, hN2.trans hN1, ht2.trans ht1, hbb2, hbe2, hvd2.trans hvd1, hvc2.trans hvc1,
        hfr2.trans hfr1, by omega, ?_⟩
      rcases hprog2 with ⟨hsum2, hod2⟩ | hemp2
      · refine Or.inl ⟨by omega, ?_⟩
        rcases hod2 with hdec2 | hz2
        · rcases hod1 with hdec1 | hz1
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · exact Or.inr hz2
      · exact Or.inr hemp2
    · -- Already empty: all subsequent steps are no-ops.
      have hfix : ∀ m, drainChainsToBv10 m st = st := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [drainChainsToBv10_succ]
          rw [heq1]; exact ih
      rw [heq1, hfix k]
      exact ⟨h, rfl, rfl, hwin.1, hwin.2, rfl, rfl, rfl, le_rfl,
        Or.inr ⟨htot0, hod0, hcur0, hls, hcf, hfv⟩⟩

end Papers.arxiv_1803_09675
