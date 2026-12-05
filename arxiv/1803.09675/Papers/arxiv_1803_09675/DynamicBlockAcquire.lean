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

public import Papers.arxiv_1803_09675.DynamicBlockStepT
import Mathlib.Tactic.Linarith

/-!
# Complete Specification of `acquireFreshWritten` (`AcquireFreshPost`)

This module defines `AcquireFreshPost`, proves the `00`-frontier helper `stepThreshold_empty`, and
assembles `acquireFreshWritten_spec` from `skipLeadingBv01_spec`, `stepThreshold_bv10`,
`stepThreshold_sg`, and `stepThreshold_empty`.

## Main definitions

* `AcquireFreshPost`: bundled post-condition of `acquireFreshWritten st target`.

## Main results

* `acquireFreshWritten_spec`: complete specification of `acquireFreshWritten` in Mode `chain`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: `AcquireFreshPost` and `00`-Frontier Helper -/

/-- Bundled post-condition of `acquireFreshWritten st target`. -/
structure AcquireFreshPost (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w) (target : ℕ)
    (st2 : DynBlockState w) (B_fresh : ℕ) (hit : Bool) : Prop where
  hinv : SgStoreInv w st2 st2.numBlocks none 0
  hN : st2.numBlocks = st.numBlocks
  hinit : st2.initVal = st.initVal
  hinit_bd : st2.initVal < 2 ^ w
  hfull : st2.fullInit = false
  huc : st2.useChain = true
  ht_lt : st2.threshold < st2.numBlocks
  ht_ge : st.threshold + 1 ≤ st2.threshold
  hN_bd : st2.numBlocks * dynBlockLayout.b < 2 ^ w
  hbv_win :
    st2.bvBase ≤ st2.threshold ∧ st2.bvBase ≤ st2.bvEnd ∧ st2.bvEnd ≤ st2.numBlocks ∧
    st2.bvEnd - st2.bvBase ≤ 64 * w ∧
    (∀ k, st2.bvEnd - st2.bvBase ≤ k →
      st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false)
  hbv01_birth :
    ∃ birth : ℕ → ℕ,
      (∀ B, st2.threshold ≤ B → B < st2.bvEnd →
        st2.bv01.testBit (B - st2.bvBase) = true →
        birth B + 2 ≤ st2.threshold ∧ B < birth B + 64 * w) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
        st2.bv01.testBit (B₁ - st2.bvBase) = true →
        st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
        st2.bv01.testBit (B₂ - st2.bvBase) = true →
        B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)
  hbv10_wf :
    (∀ Bu, st2.threshold ≤ Bu → Bu < st2.bvEnd →
      st2.bv10.testBit (Bu - st2.bvBase) = true →
      st2.bv01.testBit (Bu - st2.bvBase) = false ∧
      let Bw' := st2.mem (dynBlockLayout.ptrAddr Bu)
      Bw' < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr Bw') = Bu) ∧
    (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
      st2.bv10.testBit (B₁ - st2.bvBase) = true →
      st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
      st2.bv10.testBit (B₂ - st2.bvBase) = true →
      st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)
  hchain_ver :
    ∃ bounds : List ℕ,
      VerDictRep 3 w bounds st2.verDict ∧ bounds.length = st2.vCur ∧ st2.vCur < 2 * w ∧
      (∀ v (hv : v < bounds.length), bounds[v]'hv ≤ st2.numBlocks) ∧
      (∀ v₁ v₂ (h1 : v₁ < v₂) (h2 : v₂ < bounds.length),
        bounds[v₁]'(by omega) ≤ bounds[v₂]'h2)
  hvd : st2.verDict = st.verDict
  hvc : st2.vCur = st.vCur
  hread : ∀ i < st2.numBlocks * dynBlockLayout.b,
    (hit = true ∨ i / dynBlockLayout.b ≠ B_fresh) → (dynBlockRead st2 i).1 = mb.val i
  hBf_lt : B_fresh < st2.threshold
  hBf_n10 : isBv10Written st2 B_fresh = false
  hBf_nbv10 : ∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
    st2.bv10.testBit (Bu' - st2.bvBase) = true →
    st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B_fresh
  hBf_nsg : lookupSgWritten st2 B_fresh = none
  hBf_initVal : hit = false → ∀ j < st2.numBlocks * dynBlockLayout.b,
    j / dynBlockLayout.b = B_fresh → mb.val j = st2.initVal
  hhit_true : hit = true → B_fresh = target ∧ st2.threshold = target + 1
  hhit_false : hit = false → st2.threshold ≤ target ∧ B_fresh ≠ target
  hwin_full : st.bvBase = st.threshold ∧ st.bvEnd = st.numBlocks →
    st2.bvBase = st.bvBase ∧ st2.bvEnd = st.numBlocks
  hbv_target_false : hit = false →
    (st2.bvBase ≤ target → target < st2.bvEnd →
      st2.bv01.testBit (target - st2.bvBase) = false ∧
      (st2.bv10.testBit (target - st2.bvBase) = true ↔
        st.bvBase ≤ target ∧ target < st.bvEnd ∧ st.bv10.testBit (target - st.bvBase) = true))
  hbv10_target_hit : hit = true → st.bvBase ≤ target → target < st.bvEnd →
    st.bv10.testBit (target - st.bvBase) = true →
    let B := st.mem (dynBlockLayout.ptrAddr target)
    isBv10Written st2 B = false ∧ lookupSgWritten st2 B = none
  hbv10_target_miss : hit = false → st.bvBase ≤ target → target < st.bvEnd →
    st.bv10.testBit (target - st.bvBase) = true →
    let B := st.mem (dynBlockLayout.ptrAddr target)
    B_fresh ≠ B ∧ st2.bvBase ≤ target ∧ target < st2.bvEnd ∧
    st2.bv10.testBit (target - st2.bvBase) = true ∧
    st2.mem (dynBlockLayout.ptrAddr target) = B ∧
    st2.mem (dynBlockLayout.ptrAddr B) = target ∧
    isBv10Written st2 B = true
  hsg_target_hit : hit = true → ∀ id s e B,
    lookupSgUnwritten st target = some (id, s, e, B) →
    isBv10Written st2 B = false ∧ lookupSgWritten st2 B = none
  hsg_target_miss : hit = false →
    (lookupSgUnwritten st target = none → lookupSgUnwritten st2 target = none) ∧
    (∀ id1 s1 e1 bw1, lookupSgUnwritten st target = some (id1, s1, e1, bw1) →
      ∃ id2 s2 e2, lookupSgUnwritten st2 target = some (id2, s2, e2, bw1) ∧
        e2.ver = e1.ver ∧ lookupSgWritten st2 bw1 = some (id2, s2, e2, target) ∧
        isBv10Written st2 bw1 = false ∧ B_fresh ≠ bw1)
  hfree : dynFreeBlocks st2 + 1 = dynFreeBlocks st
  hod_le : oldDrainQ st2 ≤ oldDrainQ st
  hcur_le : curChains st2 ≤ curChains st
  hpot : dynBlockPot w st2 ≤ dynBlockPot w st

/-- Helper: Step 2 when frontier `t = st1.threshold` is `00` (neither `bv01`, `bv10`, nor `S`).
Parameterized by `mem'`, which is either `initBlockMem st1.mem t st1.initVal` (`hit = true`) or
`st1.mem` (`hit = false`). -/
private theorem stepThreshold_empty {w : ℕ} {mb : DynBlockModel} {st1 : DynBlockState w}
    (h1 : ChainCoreRep w mb st1)
    (ht2 : st1.threshold + 2 ≤ st1.numBlocks)
    (h01f : st1.threshold < st1.bvEnd → st1.bv01.testBit (st1.threshold - st1.bvBase) = false)
    (hb10_t : ¬(st1.bvBase ≤ st1.threshold ∧ st1.threshold < st1.bvEnd ∧
      st1.bv10.testBit (st1.threshold - st1.bvBase) = true))
    (hlu_t : lookupSgUnwritten st1 st1.threshold = none)
    (mem' : ℕ → ℕ) (doInit : Bool)
    (hmem_bd : ∀ a, mem' a < 2 ^ w)
    (hmem_ne : ∀ a, a / dynBlockLayout.b ≠ st1.threshold → mem' a = st1.mem a)
    (hmem_eq : doInit = true → ∀ a, a / dynBlockLayout.b = st1.threshold →
      mem' a = st1.initVal) :
    let t := st1.threshold
    let st2 : DynBlockState w := { st1 with mem := mem', threshold := t + 1 }
    SgStoreInv w st2 st2.numBlocks none 0 ∧
    (st2.bvBase ≤ st2.threshold ∧ st2.bvBase ≤ st2.bvEnd ∧ st2.bvEnd ≤ st2.numBlocks ∧
      st2.bvEnd - st2.bvBase ≤ 64 * w ∧
      (∀ k, st2.bvEnd - st2.bvBase ≤ k →
        st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false)) ∧
    (∃ birth : ℕ → ℕ,
      (∀ B, st2.threshold ≤ B → B < st2.bvEnd →
        st2.bv01.testBit (B - st2.bvBase) = true →
        birth B + 2 ≤ st2.threshold ∧ B < birth B + 64 * w) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
        st2.bv01.testBit (B₁ - st2.bvBase) = true →
        st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
        st2.bv01.testBit (B₂ - st2.bvBase) = true →
        B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)) ∧
    ((∀ Bu, st2.threshold ≤ Bu → Bu < st2.bvEnd →
        st2.bv10.testBit (Bu - st2.bvBase) = true →
        st2.bv01.testBit (Bu - st2.bvBase) = false ∧
        let Bw' := st2.mem (dynBlockLayout.ptrAddr Bu)
        Bw' < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr Bw') = Bu) ∧
      (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < st2.bvEnd →
        st2.bv10.testBit (B₁ - st2.bvBase) = true →
        st2.threshold ≤ B₂ → B₂ < st2.bvEnd →
        st2.bv10.testBit (B₂ - st2.bvBase) = true →
        st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) →
        B₁ = B₂)) ∧
    (∀ i < st2.numBlocks * dynBlockLayout.b,
      (doInit = true ∨ i / dynBlockLayout.b ≠ t) → (dynBlockRead st2 i).1 = mb.val i) ∧
    isBv10Written st2 t = false ∧ lookupSgWritten st2 t = none ∧
    (∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = true →
      st2.mem (dynBlockLayout.ptrAddr Bu') ≠ t) ∧
    (∀ B', B' ≠ t →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') ∧
      isBv10Written st2 B' = isBv10Written st1 B' ∧
      lookupSgWritten st2 B' = lookupSgWritten st1 B') ∧
    (∀ Bu', st2.threshold ≤ Bu' →
      lookupSgUnwritten st2 Bu' = lookupSgUnwritten st1 Bu') ∧
    dynFreeBlocks st2 + 1 = dynFreeBlocks st1 ∧
    dynBlockPot w st2 = dynBlockPot w st1 := by
  set t := st1.threshold
  have hbt1 : st1.bvBase ≤ t := h1.hbv_win.1
  set st2 : DynBlockState w := { st1 with mem := mem', threshold := t + 1 }
  have ht_nlive : ∀ sgId' e' (s' : Fin w), st1.sgMap sgId' = some e' →
      e'.idx.vals s' = some t → isChainLive st1 e'.ver t = false :=
    fun sgId' e' s' hsg' hv' => by
      cases hl : isChainLive st1 e'.ver t with
      | false => rfl
      | true =>
        have hsome := (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h1) t
          sgId' s' e' (e'.partner s')).mpr ⟨by omega, hsg', hv', rfl, hl⟩
        rw [hlu_t] at hsome; simp at hsome
  have hptr2_ne : ∀ B', B' ≠ t →
      st2.mem (dynBlockLayout.ptrAddr B') = st1.mem (dynBlockLayout.ptrAddr B') :=
    fun B' hne => hmem_ne _ (by rw [ptrAddr_div]; exact hne)
  have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
    have h0 := sgStoreInv_of_chainCoreRep h1
    { huc := h0.huc, hfull := h0.hfull, ht_le := by dsimp only [st2]; omega,
      hw13 := h0.hw13, hmax_bd := h0.hmax_bd, hmem_bd := hmem_bd,
      hbv_base := by dsimp only [st2]; omega, hbv_end := h0.hbv_end,
      hvd := h0.hvd, hnd_all := h0.hnd_all, hdom := h0.hdom, hfree_nd := h0.hfree_nd,
      hfree_disj := h0.hfree_disj, hact_lt := h0.hact_lt, hnext_eq := h0.hnext_eq,
      hnext_bd := h0.hnext_bd, hver_hi := h0.hver_hi, hcnt_hi := h0.hcnt_hi,
      hver_sgs := h0.hver_sgs, hcur_cnt := h0.hcur_cnt, hcur_full := h0.hcur_full,
      hlatest := h0.hlatest, hextra := h0.hextra,
      hwf := fun sgId' e' s' B_u' hsg' hv' => by
        have hw1 := h1.hchain_wf sgId' e' s' B_u' hsg' hv'
        have hne_t : e'.partner s' ≠ t := by omega
        have hsgA : st2.mem (dynSgIdAddr (e'.partner s')) = sgId' :=
          (hmem_ne _ (by rw [dynSgIdAddr_div]; exact hne_t)).trans hw1.2.1
        have hslA : st2.mem (dynSlotAddr (e'.partner s')) = s'.val :=
          (hmem_ne _ (by rw [dynSlotAddr_div]; exact hne_t)).trans hw1.2.2.1
        refine ⟨by dsimp only [st2]; omega, hsgA, hslA, fun Bu2 h1' h2' h3' => ?_,
          hw1.2.2.2.2.1, fun hlive => ?_⟩
        · dsimp only [st2] at h1' h2' h3'
          rw [hptr2_ne Bu2 (by omega)]; exact hw1.2.2.2.1 Bu2 (by omega) h2' h3'
        · obtain ⟨ha, hb, hc, hd', he, hf⟩ := hw1.2.2.2.2.2 hlive
          have hne_ut : B_u' ≠ t := fun heq => by
            subst heq; have hfn := ht_nlive sgId' e' s' hsg' hv'
            have hl1 : isChainLive st1 e'.ver t = true := hlive
            rw [hfn] at hl1; simp at hl1
          refine ⟨by dsimp only [st2]; omega, hb, (hptr2_ne _ hne_t).trans hc,
            (hptr2_ne B_u' hne_ut).trans hd', he, hf⟩ }
  have his10_t : isBv10Written st2 t = false := by
    simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
    rintro ⟨_, hge, _, hlt, hb, hback⟩
    have hge' : t + 1 ≤ st2.mem (dynBlockLayout.ptrAddr t) := hge
    have hlt' : st2.mem (dynBlockLayout.ptrAddr t) < st1.bvEnd := hlt
    rw [hptr2_ne _ (by omega)] at hback
    have := (h1.hbv10_wf.1 _ (by omega) hlt' hb).2.1
    rw [hback] at this; omega
  have hlw_t : lookupSgWritten st2 t = none :=
    (sgStore_lookupSgWritten_none_iff hinv2 t).mpr fun id' e' s' bu' hsg' hv' => by
      have := (h1.hchain_wf id' e' s' bu' hsg' hv').1; omega
  have his10_ne : ∀ B', B' ≠ t → isBv10Written st2 B' = isBv10Written st1 B' := by
    intro B' hneT
    simp only [isBv10Written_eq]; rw [hptr2_ne B' hneT, decide_eq_decide]
    constructor
    · rintro ⟨ha, hb, hc, hd', he, hf⟩
      have hb' : t + 1 ≤ st1.mem (dynBlockLayout.ptrAddr B') := hb
      rw [hptr2_ne _ (by omega)] at hf
      exact ⟨by dsimp only [st2] at ha; omega, by omega, hc, hd', he, hf⟩
    · rintro ⟨ha, hb, hc, hd', he, hf⟩
      have hne_u : st1.mem (dynBlockLayout.ptrAddr B') ≠ t := fun heq => by
        rw [heq] at hc hd' he; exact hb10_t ⟨hc, hd', he⟩
      exact ⟨by dsimp only [st2]; omega, by dsimp only [st2]; omega, hc, hd', he,
        by rw [hptr2_ne _ hne_u]; exact hf⟩
  have hlw_ne : ∀ B', B' ≠ t → lookupSgWritten st2 B' = lookupSgWritten st1 B' := by
    intro B' hneT
    simp only [lookupSgWritten_eq]
    have ha : st2.useChain = st1.useChain := rfl
    have hb : st2.sgMap = st1.sgMap := rfl
    have hc : st2.threshold = t + 1 := rfl
    have hd : st2.mem = mem' := rfl
    rw [ha, hb, hc, hd, hmem_ne (dynSgIdAddr B') (by rw [dynSgIdAddr_div]; exact hneT),
      hmem_ne (dynSlotAddr B') (by rw [dynSlotAddr_div]; exact hneT)]
    have hlt_iff : (B' < t + 1) ↔ (B' < t) := by omega
    simp only [hlt_iff]; rfl
  have hlu_ge : ∀ Bu', t + 1 ≤ Bu' →
      lookupSgUnwritten st2 Bu' = lookupSgUnwritten st1 Bu' := by
    intro Bu' hge2
    simp only [lookupSgUnwritten_eq]
    have ha : st2.useChain = st1.useChain := rfl
    have hb : st2.numBlocks = st1.numBlocks := rfl
    have hc : st2.threshold = t + 1 := rfl
    rw [ha, hb, hc, hptr2_ne Bu' (by omega)]
    have hge1 : st1.threshold ≤ Bu' := by omega
    simp only [h1.huc, hge2, hge1, true_and]
    by_cases hBuN : Bu' < st1.numBlocks
    · simp only [hBuN, ↓reduceIte]
      by_cases hbw_t : st1.mem (dynBlockLayout.ptrAddr Bu') = t
      · rw [hbw_t, hlw_t]
        have hnt : ¬(t < st1.threshold) := by omega
        simp [hnt]
      · rw [hptr2_ne _ hbw_t, hlw_ne _ hbw_t]
        have hlt_iff : (st1.mem (dynBlockLayout.ptrAddr Bu') < t + 1) ↔
            (st1.mem (dynBlockLayout.ptrAddr Bu') < st1.threshold) := by omega
        simp only [hlt_iff]; rfl
    · simp only [hBuN, ↓reduceIte]
  have hbv01_c : activeBv01Count st2 = activeBv01Count st1 := by
    simp only [activeBv01Count_eq]; dsimp only [st2]
    by_cases hte : t < st1.bvEnd
    · have hsplit : st1.bvEnd - t = 1 + (st1.bvEnd - (t + 1)) := by omega
      rw [hsplit, bvPopcount_add]
      have ha : bvPopcount (st1.bv01 >>> (t - st1.bvBase)) 1 = 0 := by
        simp only [bvPopcount_eq]
        rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add, h01f hte]
        rfl
      have hb : bvPopcount ((st1.bv01 >>> (t - st1.bvBase)) >>> 1) (st1.bvEnd - (t + 1)) =
          bvPopcount (st1.bv01 >>> (t + 1 - st1.bvBase)) (st1.bvEnd - (t + 1)) := by
        refine bvPopcount_congr fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]; congr 1; omega
      rw [ha, Nat.zero_add, hb]
    · have h0a : st1.bvEnd - (t + 1) = 0 := by omega
      have h0b : st1.bvEnd - t = 0 := by omega
      rw [h0a, h0b]; rfl
  have hbv10_c : activeBv10Count st2 = activeBv10Count st1 := by
    simp only [activeBv10Count_eq]; dsimp only [st2]
    by_cases hte : t < st1.bvEnd
    · have h10f_bit : st1.bv10.testBit (t - st1.bvBase) = false := by
        cases hb : st1.bv10.testBit (t - st1.bvBase) with
        | false => rfl
        | true => exact absurd ⟨hbt1, hte, hb⟩ hb10_t
      have hsplit : st1.bvEnd - t = 1 + (st1.bvEnd - (t + 1)) := by omega
      rw [hsplit, bvPopcount_add]
      have ha : bvPopcount (st1.bv10 >>> (t - st1.bvBase)) 1 = 0 := by
        simp only [bvPopcount_eq]
        rw [Finset.sum_range_one, bv_shiftRight_testBit, Nat.zero_add, h10f_bit]; rfl
      have hb : bvPopcount ((st1.bv10 >>> (t - st1.bvBase)) >>> 1) (st1.bvEnd - (t + 1)) =
          bvPopcount (st1.bv10 >>> (t + 1 - st1.bvBase)) (st1.bvEnd - (t + 1)) := by
        refine bvPopcount_congr fun k _ => ?_
        rw [bv_shiftRight_testBit, bv_shiftRight_testBit, bv_shiftRight_testBit]; congr 1; omega
      rw [ha, Nat.zero_add, hb]
    · have h0a : st1.bvEnd - (t + 1) = 0 := by omega
      have h0b : st1.bvEnd - t = 0 := by omega
      rw [h0a, h0b]; rfl
  have hread2 : ∀ i < st2.numBlocks * dynBlockLayout.b,
      (doInit = true ∨ i / dynBlockLayout.b ≠ t) → (dynBlockRead st2 i).1 = mb.val i := by
    intro i hi hcond
    rw [← h1.hread i hi]
    by_cases hBt : i / dynBlockLayout.b = t
    · have hdi : doInit = true := hcond.resolve_right (by simp [hBt])
      have h01_n : ¬(st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
          st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true) := by
        rw [hBt]; rintro ⟨_, h2, h3⟩; rw [h01f h2] at h3; simp at h3
      have h10_n : ¬(st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
          st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true) := by
        rw [hBt]; exact hb10_t
      rw [chainRead_lt_plain st2 h1.hfull (by dsimp only [st2]; omega)
          (by rw [hBt]; exact his10_t) (by rw [hBt]; exact hlw_t),
        chainRead_ge_00 st1 h1.hfull (by omega) h01_n h10_n (by rw [hBt]; exact hlu_t)]
      exact hmem_eq hdi i hBt
    · by_cases hlt1 : i / dynBlockLayout.b < t
      · have hlt2 : i / dynBlockLayout.b < st2.threshold := by dsimp only [st2]; omega
        cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st2 h1.hfull hlt2 ((his10_ne _ hBt).trans h10),
            chainRead_lt_bv10 st1 h1.hfull hlt1 h10]
        | false =>
          cases hlw : lookupSgWritten st1 (i / dynBlockLayout.b) with
          | some val =>
            rcases val with ⟨id1, s1, e1, bu1⟩
            rw [chainRead_lt_sg st2 h1.hfull hlt2 ((his10_ne _ hBt).trans h10)
                ((hlw_ne _ hBt).trans hlw),
              chainRead_lt_sg st1 h1.hfull hlt1 h10 hlw]
          | none =>
            rw [chainRead_lt_plain st2 h1.hfull hlt2 ((his10_ne _ hBt).trans h10)
                ((hlw_ne _ hBt).trans hlw),
              chainRead_lt_plain st1 h1.hfull hlt1 h10 hlw]
            exact hmem_ne i hBt
      · have hge2 : t + 1 ≤ i / dynBlockLayout.b := by omega
        by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
            st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
        · rw [chainRead_ge_bv01 st2 h1.hfull hge2 h01.1 h01.2.1 h01.2.2,
            chainRead_ge_bv01 st1 h1.hfull (by omega) h01.1 h01.2.1 h01.2.2]
          exact hmem_ne i hBt
        · by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧
              i / dynBlockLayout.b < st1.bvEnd ∧
              st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
          · have h01f_i : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
              cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
              | false => rfl
              | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
            rw [chainRead_ge_bv10 st2 h1.hfull hge2 h10.1 h10.2.1 h01f_i h10.2.2,
              chainRead_ge_bv10 st1 h1.hfull (by omega) h10.1 h10.2.1 h01f_i h10.2.2,
              hptr2_ne _ hBt]
            have hlt_p := (h1.hbv10_wf.1 _ (by omega) h10.2.1 h10.2.2).2.1
            have hdiv := chainedDataAddr_div_mem
              (B_w := st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
              (B_u := i / dynBlockLayout.b) (r := i % dynBlockLayout.b)
              (by omega) (Nat.mod_lt i (by decide))
            exact hmem_ne _
              (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> omega)
          · cases hlu : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
            | none =>
              rw [chainRead_ge_00 st2 h1.hfull hge2 h01 h10 ((hlu_ge _ hge2).trans hlu),
                chainRead_ge_00 st1 h1.hfull (by omega) h01 h10 hlu]
            | some val =>
              rcases val with ⟨id1, s1, e1, bw1⟩
              rw [chainRead_ge_sg st2 h1.hfull hge2 h01 h10 ((hlu_ge _ hge2).trans hlu),
                chainRead_ge_sg st1 h1.hfull (by omega) h01 h10 hlu]
              obtain ⟨_, hsg1, hv1, hp1, _⟩ :=
                (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h1)
                  _ id1 s1 e1 bw1).mp hlu
              have hlt_bw1 : bw1 < t := by
                rw [← hp1]; exact (h1.hchain_wf id1 e1 s1 _ hsg1 hv1).1
              have hdiv := chainedDataAddr_div_mem (B_w := bw1) (B_u := i / dynBlockLayout.b)
                (r := i % dynBlockLayout.b) (by omega) (Nat.mod_lt i (by decide))
              exact hmem_ne _
                (by rcases hdiv with hd1 | hd2 <;> [rw [hd1]; rw [hd2]] <;> omega)
  refine ⟨hinv2,
    ⟨by dsimp only [st2]; omega, h1.hbv_win.2.1, h1.hbv_win.2.2.1,
      h1.hbv_win.2.2.2.1, h1.hbv_win.2.2.2.2⟩,
    ?_, ?_, hread2, his10_t, hlw_t,
    fun Bu' h1' h2' h3' => by
      dsimp only [st2] at h1' h2' h3'
      rw [hptr2_ne Bu' (by omega)]
      have := (h1.hbv10_wf.1 Bu' (by omega) h2' h3').2.1; omega,
    fun B' hne => ⟨hptr2_ne B' hne, his10_ne B' hne, hlw_ne B' hne⟩,
    hlu_ge, ?_, ?_⟩
  · obtain ⟨birth, hb1, hb2⟩ := h1.hbv01_birth
    refine ⟨birth, fun B ha hb hc => ?_, fun B₁ B₂ ha hb hc hd' he hf hne => ?_⟩
    · dsimp only [st2] at ha hb hc ⊢
      have hbr := hb1 B (by omega) hb hc; exact ⟨by omega, hbr.2⟩
    · dsimp only [st2] at ha hb hc hd' he hf
      exact hb2 B₁ B₂ (by omega) hb hc (by omega) he hf hne
  · constructor
    · intro Bu ha hb hc
      dsimp only [st2] at ha hb hc
      have hp1 := hptr2_ne Bu (by omega)
      obtain ⟨h01, hlt_w, hback⟩ := h1.hbv10_wf.1 Bu (by omega) hb hc
      refine ⟨h01, by rw [hp1]; dsimp only [st2]; omega, ?_⟩
      rw [hp1, hptr2_ne _ (by omega)]; exact hback
    · intro B₁ B₂ ha hb hc hd' he hf heq
      dsimp only [st2] at ha hb hc hd' he hf
      rw [hptr2_ne B₁ (by omega), hptr2_ne B₂ (by omega)] at heq
      exact h1.hbv10_wf.2 B₁ B₂ (by omega) hb hc (by omega) he hf heq
  · simp only [dynFreeBlocks_eq]; rw [hbv01_c]
    have hle : activeBv01Count st1 ≤ st1.bvEnd - (t + 1) := by
      rw [← hbv01_c]; simp only [activeBv01Count_eq]; dsimp only [st2]; exact bvPopcount_le _ _
    have := h1.hbv_win.2.2.1; omega
  · simp only [dynBlockPot_eq]
    have ha : sgTotalChains st2 = sgTotalChains st1 := rfl
    have hb : sgMissingSlots st2 = sgMissingSlots st1 := rfl
    have hc : sgGoldNum st2 = sgGoldNum st1 := rfl
    rw [ha, hbv10_c, hb, hc]

/-! ## Section 2: Complete `acquireFreshWritten_spec` -/

/-- Complete specification of `acquireFreshWritten st target` in Mode `chain`. -/
theorem acquireFreshWritten_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {target : ℕ} (h : ChainCoreRep w mb st) (hfree2 : 2 ≤ dynFreeBlocks st)
    (htarget_ge : st.threshold ≤ target)
    (htarget_n01 : st.bvBase ≤ target → target < st.bvEnd →
      st.bv01.testBit (target - st.bvBase) = false) :
    let res := acquireFreshWritten st target
    AcquireFreshPost w mb st target res.1 res.2.1 res.2.2 := by
  obtain ⟨h1, hN1, hinit1, hmem1, hsg1, hvd1, hvc1, ht_ge1, ht2_1, h01f_1, hall01_1,
    hbv_iff1, hwin_full1, hfree1, hbv10_1, hod1, hcur1, hpot1⟩ := skipLeadingBv01_spec h hfree2
  set st1 := skipLeadingBv01 st
  set t := st1.threshold
  have ht_le_target : t ≤ target := by
    by_contra hlt
    have h01 := hall01_1 target htarget_ge (by omega)
    rw [htarget_n01 h01.1 h01.2.1] at h01; simp at h01
  have hlu_st1 : lookupSgUnwritten st1 target = lookupSgUnwritten st target := by
    cases hlu0 : lookupSgUnwritten st target with
    | none =>
      cases hlu1 : lookupSgUnwritten st1 target with
      | none => rfl
      | some val =>
        rcases val with ⟨id1, s1, e1, bw1⟩
        obtain ⟨hN, hsg', hv', hp', hl'⟩ :=
          (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h1) target
            id1 s1 e1 bw1).mp hlu1
        rw [hN1] at hN; rw [hsg1] at hsg'
        have hl0 : isChainLive st e1.ver target = true := by
          simp only [isChainLive_eq] at hl' ⊢; rw [hvd1, hvc1] at hl'; exact hl'
        have hsome := (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h) target
          id1 s1 e1 bw1).mpr ⟨hN, hsg', hv', hp', hl0⟩
        rw [hlu0] at hsome; simp at hsome
    | some val =>
      rcases val with ⟨id0, s0, e0, bw0⟩
      obtain ⟨hN, hsg0, hv0, hp0, hl0⟩ :=
        (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h) target
          id0 s0 e0 bw0).mp hlu0
      refine (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h1) target
        id0 s0 e0 bw0).mpr ⟨by rw [hN1]; exact hN, by rw [hsg1]; exact hsg0, hv0, hp0, ?_⟩
      simp only [isChainLive_eq]; rw [hvd1, hvc1]; exact hl0
  have hacq_unfold : acquireFreshWritten st target =
      if t = target then
        let st2 :=
          if st1.bvBase ≤ t ∧ t < st1.bvEnd ∧ st1.bv10.testBit (t - st1.bvBase) then
            let B_w := st1.mem (dynBlockLayout.ptrAddr t)
            { st1 with
                mem := unchainBlockMem st1.mem B_w t st1.initVal,
                bv10 := st1.bv10 ^^^ (1 <<< (t - st1.bvBase)),
                threshold := t + 1 }
          else
            match lookupSgUnwritten st1 t with
            | some (sgId, s, _, B_w) =>
              let stD := deleteFromSg st1 sgId s
              { stD with mem := unchainBlockMem stD.mem B_w t stD.initVal, threshold := t + 1 }
            | none => { st1 with mem := initBlockMem st1.mem t st1.initVal, threshold := t + 1 }
        (st2, t, true)
      else
        if st1.bvBase ≤ t ∧ t < st1.bvEnd ∧ st1.bv10.testBit (t - st1.bvBase) then
          let B_w := st1.mem (dynBlockLayout.ptrAddr t)
          ({ st1 with
              mem := unchainBlockMem st1.mem B_w t st1.initVal,
              bv10 := st1.bv10 ^^^ (1 <<< (t - st1.bvBase)),
              threshold := t + 1 }, B_w, false)
        else
          match lookupSgUnwritten st1 t with
          | some (sgId, s, _, B_w) =>
            let stD := deleteFromSg st1 sgId s
            ({ stD with mem := unchainBlockMem stD.mem B_w t stD.initVal, threshold := t + 1 },
              B_w, false)
          | none => ({ st1 with threshold := t + 1 }, t, false) := rfl
  have ht_eq1 : st1.threshold = t := rfl
  by_cases hb10_t : st1.bvBase ≤ t ∧ t < st1.bvEnd ∧ st1.bv10.testBit (t - st1.bvBase) = true
  · -- Case A: `t` is `bv10`.
    obtain ⟨hcore2, hBw_lt, his10_Bw, hlw_Bw, his10_t, hlw_t, hBw_nbv10, hbv10_ge, hptr_ge,
      hother, hlu_ge, hfree2', hod2, hcur2, hpot2⟩ := stepThreshold_bv10 h1 ht2_1 hb10_t
    set B_w := st1.mem (dynBlockLayout.ptrAddr t)
    set st2 : DynBlockState w :=
      { st1 with
          mem := unchainBlockMem st1.mem B_w t st1.initVal,
          bv10 := st1.bv10 ^^^ (1 <<< (t - st1.bvBase)),
          threshold := t + 1 }
    by_cases hhit : t = target
    · have hres : acquireFreshWritten st target = (st2, t, true) := by
        rw [hacq_unfold, ite_eq_left_iff.mpr (fun hn => absurd hhit hn)]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun hn => absurd hb10_t hn)]
      rw [hres]
      have hbw_eq : st.mem (dynBlockLayout.ptrAddr target) = B_w := by rw [← hmem1, ← hhit]
      exact
        { hinv := sgStoreInv_of_chainCoreRep hcore2, hN := hN1, hinit := hinit1,
          hinit_bd := hcore2.hinit_bd, hfull := hcore2.hfull, huc := hcore2.huc,
          ht_lt := hcore2.ht_lt, ht_ge := by dsimp only [st2]; omega, hN_bd := hcore2.hN_bd,
          hbv_win := hcore2.hbv_win, hbv01_birth := hcore2.hbv01_birth,
          hbv10_wf := hcore2.hbv10_wf, hchain_ver := hcore2.hchain_ver, hvd := hvd1, hvc := hvc1,
          hread := fun i hi _ => hcore2.hread i hi,
          hBf_lt := by dsimp only [st2]; omega,
          hBf_n10 := his10_t,
          hBf_nbv10 := fun Bu' h1' h2' h3' => by
            have hp := hptr_ge Bu' h1'
            dsimp only [st2] at h1' h2'
            rw [hbv10_ge Bu' h1' h2'] at h3'
            have hlt := (h1.hbv10_wf.1 Bu' (by omega) h2' h3').2.1
            dsimp only; rw [ht_eq1] at hlt; rw [hp]; omega,
          hBf_nsg := hlw_t,
          hBf_initVal := fun hf => by simp at hf,
          hhit_true := fun _ => ⟨hhit, by dsimp only [st2]; omega⟩,
          hhit_false := fun hf => by simp at hf,
          hwin_full := fun hw => ⟨(hwin_full1 hw).1, (hwin_full1 hw).2.1⟩,
          hbv_target_false := fun hf => by simp at hf,
          hbv10_target_hit := fun _ _ _ _ => by rw [hbw_eq]; exact ⟨his10_Bw, hlw_Bw⟩,
          hbv10_target_miss := fun hf => by simp at hf,
          hsg_target_hit := fun _ id s e B hlu0 => by
            rw [← hlu_st1, ← hhit] at hlu0
            obtain ⟨_, hsg', hv', _, hl'⟩ :=
              (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep h1)
                t id s e B).mp hlu0
            have hf :=
              ((h1.hchain_wf id e s t hsg' hv').2.2.2.2.2 hl').2.2.2.2.1 hb10_t.1 hb10_t.2.1
            rw [hb10_t.2.2] at hf; simp at hf,
          hsg_target_miss := fun hf => by simp at hf,
          hfree := by dsimp only; omega, hod_le := by dsimp only; omega,
          hcur_le := by dsimp only; omega, hpot := by dsimp only; omega }
    · have hres : acquireFreshWritten st target = (st2, B_w, false) := by
        rw [hacq_unfold, ite_eq_right_iff.mpr (fun heq => absurd heq hhit)]
        rw [ite_eq_left_iff.mpr (fun hn => absurd hb10_t hn)]
      rw [hres]
      have ht2_le_target : t + 1 ≤ target := by omega
      exact
        { hinv := sgStoreInv_of_chainCoreRep hcore2, hN := hN1, hinit := hinit1,
          hinit_bd := hcore2.hinit_bd, hfull := hcore2.hfull, huc := hcore2.huc,
          ht_lt := hcore2.ht_lt, ht_ge := by dsimp only [st2]; omega, hN_bd := hcore2.hN_bd,
          hbv_win := hcore2.hbv_win, hbv01_birth := hcore2.hbv01_birth,
          hbv10_wf := hcore2.hbv10_wf, hchain_ver := hcore2.hchain_ver, hvd := hvd1, hvc := hvc1,
          hread := fun i hi _ => hcore2.hread i hi,
          hBf_lt := by dsimp only [st2]; omega,
          hBf_n10 := his10_Bw, hBf_nbv10 := hBw_nbv10, hBf_nsg := hlw_Bw,
          hBf_initVal := fun _ j hj hdiv => by
            dsimp only at hj hdiv ⊢
            have hr := hcore2.hread j hj
            rw [chainRead_lt_plain st2 hcore2.hfull (by dsimp only [st2]; omega)
              (by rw [hdiv]; exact his10_Bw) (by rw [hdiv]; exact hlw_Bw)] at hr
            rw [← hr]; exact unchainBlockMem_written (by dsimp only [B_w]; omega) hdiv,
          hhit_true := fun ht' => by simp at ht',
          hhit_false := fun _ =>
            ⟨ht2_le_target, by dsimp only [B_w]; rw [ht_eq1] at hBw_lt; omega⟩,
          hwin_full := fun hw => ⟨(hwin_full1 hw).1, (hwin_full1 hw).2.1⟩,
          hbv_target_false := fun _ hb1 hb2 => by
            refine ⟨?_, ?_⟩
            · cases hb : st2.bv01.testBit (target - st2.bvBase) with
              | false => rfl
              | true =>
                have h0 := (hbv_iff1 target ht_le_target).1.mp ⟨hb1, hb2, hb⟩
                rw [htarget_n01 h0.1 h0.2.1] at h0; simp at h0
            · dsimp only [st2] at hb1 hb2
              rw [hbv10_ge target ht2_le_target hb2]
              exact ⟨fun h10 => (hbv_iff1 target ht_le_target).2.mp ⟨hb1, hb2, h10⟩,
                fun h0 => ((hbv_iff1 target ht_le_target).2.mpr h0).2.2⟩,
          hbv10_target_hit := fun ht' => by simp at ht',
          hbv10_target_miss := fun _ hb1 hb2 hb10_0 => by
            have h10_1 := (hbv_iff1 target ht_le_target).2.mpr ⟨hb1, hb2, hb10_0⟩
            have h10_2 : st2.bv10.testBit (target - st2.bvBase) = true := by
              rw [hbv10_ge target ht2_le_target h10_1.2.1]; exact h10_1.2.2
            have hptr_u := (hptr_ge target ht2_le_target).trans (by rw [hmem1])
            have hne_B : B_w ≠ st.mem (dynBlockLayout.ptrAddr target) := by
              intro heq; rw [← hptr_u] at heq
              exact hBw_nbv10 target ht2_le_target h10_1.2.1 h10_2 heq.symm
            have hlt_B : st.mem (dynBlockLayout.ptrAddr target) < st.threshold :=
              (h.hbv10_wf.1 target htarget_ge hb2 hb10_0).2.1
            have hback_0 := (h.hbv10_wf.1 target htarget_ge hb2 hb10_0).2.2
            have hptr_w : st2.mem
                (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr target))) = target := by
              rw [(hother _ hne_B.symm (by omega)).1, hmem1, hback_0]
            have his10_B : isBv10Written st2 (st.mem (dynBlockLayout.ptrAddr target)) = true := by
              simp only [isBv10Written_eq]; rw [decide_eq_true_iff, hptr_w]
              exact ⟨by dsimp only [st2]; omega, ht2_le_target, h10_1.1, h10_1.2.1,
                h10_2, hptr_u⟩
            exact ⟨hne_B, h10_1.1, h10_1.2.1, h10_2, hptr_u, hptr_w, his10_B⟩,
          hsg_target_hit := fun ht' => by simp at ht',
          hsg_target_miss := fun _ => by
            rw [← hlu_st1, ← hlu_ge target ht2_le_target]
            refine ⟨fun hn => hn, fun id1 s1 e1 bw1 hlu2 => ?_⟩
            obtain ⟨_, hsg2, hv2, hp2, _⟩ :=
              (sgStore_lookupSgUnwritten_some_iff (sgStoreInv_of_chainCoreRep hcore2) target
                id1 s1 e1 bw1).mp hlu2
            have hlw2 : lookupSgWritten st2 bw1 = some (id1, s1, e1, target) :=
              (sgStore_lookupSgWritten_some_iff (sgStoreInv_of_chainCoreRep hcore2) bw1
                id1 s1 e1 target).mpr ⟨hsg2, hv2, hp2⟩
            have hne_bw : B_w ≠ bw1 := fun heq => by subst heq; rw [hlw_Bw] at hlw2; simp at hlw2
            have his10_f : isBv10Written st2 bw1 = false := by
              simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
              rintro ⟨_, hge, _, hlt, hb, hback⟩
              exact (hcore2.hchain_wf id1 e1 s1 target hsg2 hv2).2.2.2.1 _ hge hlt hb
                (by rw [hp2]; exact hback)
            exact ⟨id1, s1, e1, hlu2, rfl, hlw2, his10_f, hne_bw⟩,
          hfree := by dsimp only; omega, hod_le := by dsimp only; omega,
          hcur_le := by dsimp only; omega, hpot := by dsimp only; omega }
  · -- `t` is NOT `bv10`: case split on `lookupSgUnwritten st1 t`.
    cases hlu_t : lookupSgUnwritten st1 t with
    | some val =>
      -- Case B: `t` is `S`-chained.
      rcases val with ⟨sgId, s, e, B_w⟩
      obtain ⟨hcore2, hBw_lt, his10_Bw, hlw_Bw, his10_t, hlw_t, hBw_nbv10, hptr_ge, hother,
        hlu_ge, hbb2, hbe2, hbv01_2, hbv10_2, hvd2, hvc2, hfree2', hod2, hcur2, hpot2⟩ :=
        stepThreshold_sg h1 ht2_1 h01f_1 hb10_t hlu_t
      set stD := deleteFromSg st1 sgId s
      set st2 : DynBlockState w :=
        { stD with mem := unchainBlockMem stD.mem B_w t stD.initVal, threshold := t + 1 }
      by_cases hhit : t = target
      · have hres : acquireFreshWritten st target = (st2, t, true) := by
          rw [hacq_unfold, ite_eq_left_iff.mpr (fun hn => absurd hhit hn)]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hb10_t), hlu_t]
        rw [hres]
        exact
          { hinv := sgStoreInv_of_chainCoreRep hcore2, hN := hcore2.hN.trans h.hN.symm,
            hinit := hcore2.hinit.trans h.hinit.symm, hinit_bd := hcore2.hinit_bd,
            hfull := hcore2.hfull, huc := hcore2.huc, ht_lt := hcore2.ht_lt,
            ht_ge := by dsimp only [st2]; omega, hN_bd := hcore2.hN_bd,
            hbv_win := hcore2.hbv_win, hbv01_birth := hcore2.hbv01_birth,
            hbv10_wf := hcore2.hbv10_wf, hchain_ver := hcore2.hchain_ver,
            hvd := hvd2.trans hvd1, hvc := hvc2.trans hvc1,
            hread := fun i hi _ => hcore2.hread i hi,
            hBf_lt := by dsimp only [st2]; omega,
            hBf_n10 := his10_t,
            hBf_nbv10 := fun Bu' h1' h2' h3' => by
              have hp := hptr_ge Bu' h1'
              dsimp only [st2] at h1'
              rw [hbe2] at h2'; rw [hbb2, hbv10_2] at h3'
              have hlt := (h1.hbv10_wf.1 Bu' (by omega) h2' h3').2.1
              dsimp only; rw [ht_eq1] at hlt; rw [hp]; omega,
            hBf_nsg := hlw_t,
            hBf_initVal := fun hf => by simp at hf,
            hhit_true := fun _ => ⟨hhit, by dsimp only [st2]; omega⟩,
            hhit_false := fun hf => by simp at hf,
            hwin_full := fun hw =>
              ⟨hbb2.trans (hwin_full1 hw).1, hbe2.trans (hwin_full1 hw).2.1⟩,
            hbv_target_false := fun hf => by simp at hf,
            hbv10_target_hit := fun _ hb1 hb2 hb10_0 => by
              have h10_1 := (hbv_iff1 target ht_le_target).2.mpr ⟨hb1, hb2, hb10_0⟩
              rw [← hhit] at h10_1; exact absurd h10_1 hb10_t,
            hbv10_target_miss := fun hf => by simp at hf,
            hsg_target_hit := fun _ id s' e' B hlu0 => by
              rw [← hlu_st1, ← hhit, hlu_t] at hlu0
              simp only [Option.some.injEq, Prod.mk.injEq] at hlu0
              rcases hlu0 with ⟨_, _, _, rfl⟩
              exact ⟨his10_Bw, hlw_Bw⟩,
            hsg_target_miss := fun hf => by simp at hf,
            hfree := by dsimp only; omega, hod_le := by dsimp only; omega,
            hcur_le := by dsimp only; omega, hpot := by dsimp only; omega }
      · have hres : acquireFreshWritten st target = (st2, B_w, false) := by
          rw [hacq_unfold, ite_eq_right_iff.mpr (fun heq => absurd heq hhit)]
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hb10_t), hlu_t]
        rw [hres]
        have ht2_le_target : t + 1 ≤ target := by omega
        exact
          { hinv := sgStoreInv_of_chainCoreRep hcore2, hN := hcore2.hN.trans h.hN.symm,
            hinit := hcore2.hinit.trans h.hinit.symm, hinit_bd := hcore2.hinit_bd,
            hfull := hcore2.hfull, huc := hcore2.huc, ht_lt := hcore2.ht_lt,
            ht_ge := by dsimp only [st2]; omega, hN_bd := hcore2.hN_bd,
            hbv_win := hcore2.hbv_win, hbv01_birth := hcore2.hbv01_birth,
            hbv10_wf := hcore2.hbv10_wf, hchain_ver := hcore2.hchain_ver,
            hvd := hvd2.trans hvd1, hvc := hvc2.trans hvc1,
            hread := fun i hi _ => hcore2.hread i hi,
            hBf_lt := by dsimp only [st2]; omega,
            hBf_n10 := his10_Bw, hBf_nbv10 := hBw_nbv10, hBf_nsg := hlw_Bw,
            hBf_initVal := fun _ j hj hdiv => by
              dsimp only at hj hdiv ⊢
              have hr := hcore2.hread j hj
              rw [chainRead_lt_plain st2 hcore2.hfull (by dsimp only [st2]; omega)
                (by rw [hdiv]; exact his10_Bw) (by rw [hdiv]; exact hlw_Bw)] at hr
              rw [← hr]; exact unchainBlockMem_written (by omega) hdiv,
            hhit_true := fun ht' => by simp at ht',
            hhit_false := fun _ => ⟨ht2_le_target, by dsimp only; rw [ht_eq1] at hBw_lt; omega⟩,
            hwin_full := fun hw =>
              ⟨hbb2.trans (hwin_full1 hw).1, hbe2.trans (hwin_full1 hw).2.1⟩,
            hbv_target_false := fun _ hb1 hb2 => by
              dsimp only at hb1 hb2 ⊢
              rw [hbb2] at hb1 ⊢; rw [hbe2] at hb2; rw [hbv01_2, hbv10_2]
              refine ⟨?_, ?_⟩
              · cases hb : st1.bv01.testBit (target - st1.bvBase) with
                | false => rfl
                | true =>
                  have h0 := (hbv_iff1 target ht_le_target).1.mp ⟨hb1, hb2, hb⟩
                  rw [htarget_n01 h0.1 h0.2.1] at h0; simp at h0
              · exact ⟨fun h10 => (hbv_iff1 target ht_le_target).2.mp ⟨hb1, hb2, h10⟩,
                  fun h0 => ((hbv_iff1 target ht_le_target).2.mpr h0).2.2⟩,
            hbv10_target_hit := fun ht' => by simp at ht',
            hbv10_target_miss := fun _ hb1 hb2 hb10_0 => by
              have h10_1 := (hbv_iff1 target ht_le_target).2.mpr ⟨hb1, hb2, hb10_0⟩
              have h10_2 : st2.bv10.testBit (target - st2.bvBase) = true := by
                rw [hbb2, hbv10_2]; exact h10_1.2.2
              have hptr_u := (hptr_ge target ht2_le_target).trans (by rw [hmem1])
              have hne_B : B_w ≠ st.mem (dynBlockLayout.ptrAddr target) := by
                intro heq; rw [← hptr_u] at heq
                exact hBw_nbv10 target ht2_le_target (by rw [hbe2]; exact h10_1.2.1) h10_2 heq.symm
              have hlt_B : st.mem (dynBlockLayout.ptrAddr target) < st.threshold :=
                (h.hbv10_wf.1 target htarget_ge hb2 hb10_0).2.1
              have hback_0 := (h.hbv10_wf.1 target htarget_ge hb2 hb10_0).2.2
              have hptr_w : st2.mem
                  (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr target))) = target := by
                rw [(hother _ hne_B.symm (by omega)).1, hmem1, hback_0]
              have his10_B : isBv10Written st2 (st.mem (dynBlockLayout.ptrAddr target)) = true := by
                simp only [isBv10Written_eq]; rw [decide_eq_true_iff, hptr_w]
                exact ⟨by dsimp only [st2]; omega, ht2_le_target, by rw [hbb2]; exact h10_1.1,
                  by rw [hbe2]; exact h10_1.2.1, h10_2, hptr_u⟩
              exact ⟨hne_B, by rw [hbb2]; exact h10_1.1, by rw [hbe2]; exact h10_1.2.1,
                h10_2, hptr_u, hptr_w, his10_B⟩,
            hsg_target_hit := fun ht' => by simp at ht',
            hsg_target_miss := fun _ => by
              rw [← hlu_st1]; exact hlu_ge target ht2_le_target,
            hfree := by dsimp only; omega, hod_le := by dsimp only; omega,
            hcur_le := by dsimp only; omega, hpot := by dsimp only; omega }
    | none =>
      -- Case C: `t` is `00`.
      by_cases hhit : t = target
      · set st2 : DynBlockState w :=
          { st1 with mem := initBlockMem st1.mem t st1.initVal, threshold := t + 1 }
        have hres : acquireFreshWritten st target = (st2, t, true) := by
          rw [hacq_unfold, ite_eq_left_iff.mpr (fun hn => absurd hhit hn)]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hb10_t), hlu_t]
        rw [hres]
        obtain ⟨hinv2, hbw2, hb01_2, hb10_2, hread2, his10_t, hlw_t, hnbv10_t, _, _, hfree2',
          hpot2⟩ := stepThreshold_empty h1 ht2_1 h01f_1 hb10_t hlu_t
            (initBlockMem st1.mem t st1.initVal) true
            (initBlockMem_bd h1.hmem_bd h1.hinit_bd)
            (fun _ hne => initBlockMem_ne hne)
            (fun _ _ heq => initBlockMem_eq heq)
        have hod2 : oldDrainQ st2 = oldDrainQ st1 := rfl
        have hcur2 : curChains st2 = curChains st1 := rfl
        change dynFreeBlocks st2 + 1 = dynFreeBlocks st1 at hfree2'
        change dynBlockPot w st2 = dynBlockPot w st1 at hpot2
        exact
          { hinv := hinv2, hN := hN1, hinit := hinit1, hinit_bd := h1.hinit_bd,
            hfull := h1.hfull, huc := h1.huc, ht_lt := by dsimp only [st2]; omega,
            ht_ge := by dsimp only [st2]; omega, hN_bd := h1.hN_bd,
            hbv_win := hbw2, hbv01_birth := hb01_2, hbv10_wf := hb10_2,
            hchain_ver := h1.hchain_ver, hvd := hvd1, hvc := hvc1,
            hread := fun i hi _ => hread2 i hi (Or.inl rfl),
            hBf_lt := by dsimp only [st2]; omega, hBf_n10 := his10_t, hBf_nbv10 := hnbv10_t,
            hBf_nsg := hlw_t, hBf_initVal := fun hf => by simp at hf,
            hhit_true := fun _ => ⟨hhit, by dsimp only [st2]; omega⟩,
            hhit_false := fun hf => by simp at hf,
            hwin_full := fun hw => ⟨(hwin_full1 hw).1, (hwin_full1 hw).2.1⟩,
            hbv_target_false := fun hf => by simp at hf,
            hbv10_target_hit := fun _ hb1 hb2 hb10_0 => by
              have h10_1 := (hbv_iff1 target ht_le_target).2.mpr ⟨hb1, hb2, hb10_0⟩
              rw [← hhit] at h10_1; exact absurd h10_1 hb10_t,
            hbv10_target_miss := fun hf => by simp at hf,
            hsg_target_hit := fun _ id s' e' B hlu0 => by
              rw [← hlu_st1, ← hhit, hlu_t] at hlu0; simp at hlu0,
            hsg_target_miss := fun hf => by simp at hf,
            hfree := by dsimp only; omega, hod_le := by dsimp only; omega,
            hcur_le := by dsimp only; omega, hpot := by dsimp only; omega }
      · set st2 : DynBlockState w := { st1 with threshold := t + 1 }
        have hres : acquireFreshWritten st target = (st2, t, false) := by
          rw [hacq_unfold, ite_eq_right_iff.mpr (fun heq => absurd heq hhit)]
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hb10_t), hlu_t]
        rw [hres]
        obtain ⟨hinv2, hbw2, hb01_2, hb10_2, hread2, his10_t, hlw_t, hnbv10_t, _, hlu_ge,
          hfree2', hpot2⟩ := stepThreshold_empty h1 ht2_1 h01f_1 hb10_t hlu_t st1.mem false
            h1.hmem_bd (fun _ _ => rfl) (fun hf => by simp at hf)
        have ht2_le_target : t + 1 ≤ target := by omega
        have hod2 : oldDrainQ st2 = oldDrainQ st1 := rfl
        have hcur2 : curChains st2 = curChains st1 := rfl
        change dynFreeBlocks st2 + 1 = dynFreeBlocks st1 at hfree2'
        change dynBlockPot w st2 = dynBlockPot w st1 at hpot2
        exact
          { hinv := hinv2, hN := hN1, hinit := hinit1, hinit_bd := h1.hinit_bd,
            hfull := h1.hfull, huc := h1.huc, ht_lt := by dsimp only [st2]; omega,
            ht_ge := by dsimp only [st2]; omega, hN_bd := h1.hN_bd,
            hbv_win := hbw2, hbv01_birth := hb01_2, hbv10_wf := hb10_2,
            hchain_ver := h1.hchain_ver, hvd := hvd1, hvc := hvc1,
            hread := fun i hi hc => hread2 i hi (Or.inr (hc.resolve_left (by simp))),
            hBf_lt := by dsimp only [st2]; omega, hBf_n10 := his10_t, hBf_nbv10 := hnbv10_t,
            hBf_nsg := hlw_t,
            hBf_initVal := fun _ j hj hdiv => by
              dsimp only at hj hdiv ⊢
              have hr := h1.hread j hj
              rw [chainRead_ge_00 st1 h1.hfull (by rw [hdiv])
                (by rintro ⟨_, hlt, hb⟩; rw [hdiv] at hlt hb; rw [h01f_1 hlt] at hb; simp at hb)
                (by rw [hdiv]; exact hb10_t) (by rw [hdiv]; exact hlu_t)] at hr
              exact hr.symm,
            hhit_true := fun ht' => by simp at ht',
            hhit_false := fun _ => ⟨ht2_le_target, hhit⟩,
            hwin_full := fun hw => ⟨(hwin_full1 hw).1, (hwin_full1 hw).2.1⟩,
            hbv_target_false := fun _ hb1 hb2 => by
              refine ⟨?_, ?_⟩
              · cases hb : st1.bv01.testBit (target - st1.bvBase) with
                | false => rfl
                | true =>
                  have h0 := (hbv_iff1 target ht_le_target).1.mp ⟨hb1, hb2, hb⟩
                  rw [htarget_n01 h0.1 h0.2.1] at h0; simp at h0
              · exact ⟨fun h10 => (hbv_iff1 target ht_le_target).2.mp ⟨hb1, hb2, h10⟩,
                  fun h0 => ((hbv_iff1 target ht_le_target).2.mpr h0).2.2⟩,
            hbv10_target_hit := fun ht' => by simp at ht',
            hbv10_target_miss := fun _ hb1 hb2 hb10_0 => by
              have h10_1 := (hbv_iff1 target ht_le_target).2.mpr ⟨hb1, hb2, hb10_0⟩
              have hlt_B : st.mem (dynBlockLayout.ptrAddr target) < st.threshold :=
                (h.hbv10_wf.1 target htarget_ge hb2 hb10_0).2.1
              have hback_0 := (h.hbv10_wf.1 target htarget_ge hb2 hb10_0).2.2
              have his10_B : isBv10Written st2 (st.mem (dynBlockLayout.ptrAddr target)) = true := by
                simp only [isBv10Written_eq]; dsimp only [st2]
                rw [decide_eq_true_iff, hmem1, hback_0]
                exact ⟨by omega, ht2_le_target, h10_1.1, h10_1.2.1, h10_1.2.2, rfl⟩
              exact ⟨by dsimp only; omega, h10_1.1, h10_1.2.1, h10_1.2.2,
                by dsimp only [st2]; rw [hmem1],
                by dsimp only [st2]; rw [hmem1, hback_0], his10_B⟩,
            hsg_target_hit := fun ht' => by simp at ht',
            hsg_target_miss := fun _ => by
              rw [← hlu_st1, ← hlu_ge target ht2_le_target]
              refine ⟨fun hn => hn, fun id1 s1 e1 bw1 hlu2 => ?_⟩
              obtain ⟨_, hsg2, hv2, hp2, _⟩ :=
                (sgStore_lookupSgUnwritten_some_iff hinv2 target id1 s1 e1 bw1).mp hlu2
              have hlw2 : lookupSgWritten st2 bw1 = some (id1, s1, e1, target) :=
                (sgStore_lookupSgWritten_some_iff hinv2 bw1 id1 s1 e1 target).mpr
                  ⟨hsg2, hv2, hp2⟩
              have hne_bw : t ≠ bw1 := fun heq => by subst heq; rw [hlw_t] at hlw2; simp at hlw2
              have his10_f : isBv10Written st2 bw1 = false := by
                simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
                rintro ⟨_, hge, _, hlt, hb, hback⟩
                exact (hinv2.hwf id1 e1 s1 target hsg2 hv2).2.2.2.1 _ hge hlt hb
                  (by rw [hp2]; exact hback)
              exact ⟨id1, s1, e1, hlu2, rfl, hlw2, his10_f, hne_bw⟩,
            hfree := by dsimp only; omega, hod_le := by dsimp only; omega,
            hcur_le := by dsimp only; omega, hpot := by dsimp only; omega }

end Papers.arxiv_1803_09675
