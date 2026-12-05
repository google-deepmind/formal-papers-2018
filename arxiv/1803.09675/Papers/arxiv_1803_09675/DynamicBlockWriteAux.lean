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

public import Papers.arxiv_1803_09675.DynamicBlockAcquire
import Mathlib.Tactic.Linarith

/-!
# Write Helper Lemmas (`fullInit`, Plain, Chained Data, and Chain Relocation)

This module proves the low-level write-preservation lemmas used by `dynBlockWriteChain_spec`:
`fullInit_write_rep`, `writePlainCell_core`, `writeChainedDataCell_core`,
`relocateBv10AndWrite_core`, and `relocateSgAndWrite_core`.

## Main results

* `fullInit_write_rep`: direct write in Mode `fullInit`.
* `writePlainCell_core`, `writeChainedDataCell_core`: in-place cell updates in Mode `chain`.
* `relocateBv10AndWrite_core`, `relocateSgAndWrite_core`: chain relocation on acquire miss.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Generic Small Helpers (`fullInit` Write, `sgMap` Size-Preserving Update) -/

theorem fullInit_write_rep {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {i x : ℕ} (hrep : DynBlockRep w mb st) (hfull : st.fullInit = true)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w) :
    let st' : DynBlockState w := { st with mem := Function.update st.mem i x }
    DynBlockRep w (dynBlockStep mb (.write i x)).1 st' ∧
    dynBlockPot w st' = dynBlockPot w st := by
  have hi_ok : i < mb.numBlocks * dynBlockLayout.b := hi
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set st' : DynBlockState w := { st with mem := Function.update st.mem i x }
  have huc : st.useChain = false := (hrep.hmode_full hfull).2.1
  refine ⟨?_, ?_⟩
  · exact
      { hN := hrep.hN, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd, ht_le := hrep.ht_le,
        hN_bd := hrep.hN_bd,
        hmem_bd := fun a => by
          dsimp only [st']
          by_cases ha : a = i
          · rw [ha, Function.update_self]; exact hx
          · rw [Function.update_of_ne ha]; exact hrep.hmem_bd a,
        hread := fun j hj => by
          simp only [dynBlockRead_eq]; dsimp only [st']
          simp only [hfull, ↓reduceIte]
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            have hr := hrep.hread j hj
            simp only [dynBlockRead_eq] at hr; simp only [hfull, ↓reduceIte] at hr; exact hr,
        hmode_full := fun _ => hrep.hmode_full hfull,
        hmode_bv := fun hf => by rw [hfull] at hf; simp at hf,
        hbv_win := fun hf => by rw [hfull] at hf; simp at hf,
        hbv01_birth := fun hf => by rw [hfull] at hf; simp at hf,
        hbv10_wf := fun hf => by rw [hfull] at hf; simp at hf,
        hchain_ver := fun hc => by rw [huc] at hc; simp at hc,
        hchain_inv := fun hc => by rw [huc] at hc; simp at hc,
        hchain_wf := fun hc => by rw [huc] at hc; simp at hc,
        hchain_drain := fun hc => by rw [huc] at hc; simp at hc }
  · simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, curChains_eq, sgMissingSlots_eq,
      sgGoldNum_eq, activeBv10Count_eq]
    rfl

private theorem sgListChains_update_same_size {w : ℕ}
    (sgMap : ℕ → Option (SubgroupEntry w)) (id : ℕ) (e e' : SubgroupEntry w)
    (hsg : sgMap id = some e) (hsz : e'.idx.size = e.idx.size) :
    ∀ L, sgListChains (Function.update sgMap id (some e')) L = sgListChains sgMap L
  | [] => rfl
  | a :: rest => by
    simp only [sgListChains]
    rw [sgListChains_update_same_size sgMap id e e' hsg hsz rest]
    by_cases ha : a = id
    · subst ha; rw [Function.update_self, hsg]; dsimp only; rw [hsz]
    · rw [Function.update_of_ne ha]

private theorem sgListMissing_update_same_size {w : ℕ}
    (sgMap : ℕ → Option (SubgroupEntry w)) (id : ℕ) (e e' : SubgroupEntry w)
    (hsg : sgMap id = some e) (hsz : e'.idx.size = e.idx.size) :
    ∀ L, sgListMissing (Function.update sgMap id (some e')) L = sgListMissing sgMap L
  | [] => rfl
  | a :: rest => by
    simp only [sgListMissing]
    rw [sgListMissing_update_same_size sgMap id e e' hsg hsz rest]
    by_cases ha : a = id
    · subst ha; rw [Function.update_self, hsg]; dsimp only; rw [hsz]
    · rw [Function.update_of_ne ha]

private theorem chainedDataAddr_ne_ptrAddr_any {B_w B_u r B' : ℕ}
    (hne : B_w ≠ B_u) (hr : r < dynBlockLayout.b) :
    dynBlockLayout.chainedDataAddr B_w B_u r ≠ dynBlockLayout.ptrAddr B' := by
  intro heq
  have hre := dynBlockLayout.chained_rearrangement hne
  have hdiv := chainedDataAddr_div_mem hne hr
  have hB' : dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B' := by
    rw [heq]; exact ptrAddr_div B'
  rcases hdiv with hd | hd
  · have : B' = B_w := hB'.symm.trans hd
    subst this; exact (hre.2.2.1 ⟨r, hr⟩).1 heq
  · have : B' = B_u := hB'.symm.trans hd
    subst this; exact (hre.2.2.1 ⟨r, hr⟩).2 heq

/-! ## Section 2: Plain Cell Write and Chained Data Cell Write -/

/-- Update cell `i` directly in `st.mem` when block `B = i / b` is either an unchained written
block (`< threshold`) or a `bv01`-initialized block (`≥ threshold`). -/
theorem writePlainCell_core {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {i x : ℕ} (h : ChainCoreRep w mb st)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hplain :
      (i / dynBlockLayout.b < st.threshold ∧
        isBv10Written st (i / dynBlockLayout.b) = false ∧
        lookupSgWritten st (i / dynBlockLayout.b) = none) ∨
      (st.threshold ≤ i / dynBlockLayout.b ∧ st.bvBase ≤ i / dynBlockLayout.b ∧
        i / dynBlockLayout.b < st.bvEnd ∧
        st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true)) :
    let st' : DynBlockState w := { st with mem := Function.update st.mem i x }
    ChainCoreRep w (dynBlockStep mb (.write i x)).1 st' := by
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set B := i / dynBlockLayout.b
  set st' : DynBlockState w := { st with mem := Function.update st.mem i x }
  have hmem_ne : ∀ a, a / dynBlockLayout.b ≠ B → st'.mem a = st.mem a := fun a ha => by
    dsimp only [st']
    exact Function.update_of_ne (fun h => ha (by rw [h])) _ _
  have hmem_bd' : ∀ a, st'.mem a < 2 ^ w := fun a => by
    dsimp only [st']
    by_cases ha : a = i
    · rw [ha, Function.update_self]; exact hx
    · rw [Function.update_of_ne ha]; exact h.hmem_bd a
  -- No `bv10` block `Bu'`, no `bv10` partner `Bw'`, no `S` partner `Bw'`, and no live `S` `Bu'`
  -- can equal `B`.
  have hbv10_disj : ∀ Bu', st.threshold ≤ Bu' → Bu' < st.bvEnd →
      st.bv10.testBit (Bu' - st.bvBase) = true →
      Bu' ≠ B ∧ st.mem (dynBlockLayout.ptrAddr Bu') ≠ B := by
    intro Bu' h1 h2 h3
    obtain ⟨h01f, hlt, hback⟩ := h.hbv10_wf.1 Bu' h1 h2 h3
    rcases hplain with ⟨hBt, h10f, _⟩ | ⟨hBge, _, _, h01t⟩
    · refine ⟨by omega, fun heq => ?_⟩
      have htr : isBv10Written st B = true := by
        simp only [isBv10Written_eq]; rw [decide_eq_true_iff, ← heq, hback]
        exact ⟨by rw [heq]; exact hBt, h1, by have := h.hbv_win.1; omega, h2, h3, rfl⟩
      rw [htr] at h10f; simp at h10f
    · refine ⟨fun heq => by subst heq; rw [h01f] at h01t; simp at h01t, by omega⟩
  have hsg_disj : ∀ id e (s : Fin w) Bu', st.sgMap id = some e → e.idx.vals s = some Bu' →
      e.partner s ≠ B ∧ (isChainLive st e.ver Bu' = true → Bu' ≠ B) := by
    intro id e s Bu' hsg hv
    have hw := h.hchain_wf id e s Bu' hsg hv
    rcases hplain with ⟨hBt, _, hlwf⟩ | ⟨hBge, hBbb, hBbe, h01t⟩
    · refine ⟨fun heq => ?_, fun hl => by have := (hw.2.2.2.2.2 hl).1; omega⟩
      have hs' := (chainCore_lookupSgWritten_some_iff h B id s e Bu').mpr ⟨hsg, hv, heq⟩
      rw [hs'] at hlwf; simp at hlwf
    · refine ⟨by omega, fun hl heq => ?_⟩
      subst heq
      have hf := ((hw.2.2.2.2.2 hl).2.2.2.2.1 hBbb hBbe).1
      rw [hf] at h01t; simp at h01t
  have hbv10_wf' :
      (∀ Bu, st'.threshold ≤ Bu → Bu < st'.bvEnd → st'.bv10.testBit (Bu - st'.bvBase) = true →
        st'.bv01.testBit (Bu - st'.bvBase) = false ∧
        let Bw := st'.mem (dynBlockLayout.ptrAddr Bu)
        Bw < st'.threshold ∧ st'.mem (dynBlockLayout.ptrAddr Bw) = Bu) ∧
      (∀ B₁ B₂, st'.threshold ≤ B₁ → B₁ < st'.bvEnd → st'.bv10.testBit (B₁ - st'.bvBase) = true →
        st'.threshold ≤ B₂ → B₂ < st'.bvEnd → st'.bv10.testBit (B₂ - st'.bvBase) = true →
        st'.mem (dynBlockLayout.ptrAddr B₁) = st'.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · obtain ⟨h01, hlt, hbk⟩ := h.hbv10_wf.1 Bu h1 h2 h3
      obtain ⟨hnu, hnw⟩ := hbv10_disj Bu h1 h2 h3
      have hp1 : st'.mem (dynBlockLayout.ptrAddr Bu) = st.mem (dynBlockLayout.ptrAddr Bu) :=
        hmem_ne _ (by rw [ptrAddr_div]; exact hnu)
      have hp2 : st'.mem (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr Bu))) =
          st.mem (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr Bu))) :=
        hmem_ne _ (by rw [ptrAddr_div]; exact hnw)
      exact ⟨h01, by rw [hp1]; exact hlt, by rw [hp1, hp2]; exact hbk⟩
    · rw [hmem_ne _ (by rw [ptrAddr_div]; exact (hbv10_disj B₁ h1 h2 h3).1),
        hmem_ne _ (by rw [ptrAddr_div]; exact (hbv10_disj B₂ h4 h5 h6).1)] at heq
      exact h.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have hchain_wf' :
      ∀ sgId e (s : Fin w) B_u, st'.sgMap sgId = some e → e.idx.vals s = some B_u →
        let B_w := e.partner s
        B_w < st'.threshold ∧ st'.mem (dynSgIdAddr B_w) = sgId ∧
        st'.mem (dynSlotAddr B_w) = s.val ∧
        (∀ B_u', st'.threshold ≤ B_u' → B_u' < st'.bvEnd →
          st'.bv10.testBit (B_u' - st'.bvBase) = true →
          st'.mem (dynBlockLayout.ptrAddr B_u') ≠ B_w) ∧
        (∀ sgId' e' (s' : Fin w) B_u', st'.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
          e'.partner s' = B_w → sgId' = sgId ∧ s' = s) ∧
        (isChainLive st' e.ver B_u = true →
          st'.threshold ≤ B_u ∧ B_u < st'.numBlocks ∧
          st'.mem (dynBlockLayout.ptrAddr B_w) = B_u ∧
          st'.mem (dynBlockLayout.ptrAddr B_u) = B_w ∧
          (st'.bvBase ≤ B_u → B_u < st'.bvEnd →
            st'.bv01.testBit (B_u - st'.bvBase) = false ∧
            st'.bv10.testBit (B_u - st'.bvBase) = false) ∧
          (∀ sgId' e' (s' : Fin w), st'.sgMap sgId' = some e' → e'.idx.vals s' = some B_u →
            isChainLive st' e'.ver B_u = true → sgId' = sgId ∧ s' = s)) := by
    intro sgId e s B_u hsg hv
    have hw := h.hchain_wf sgId e s B_u hsg hv
    obtain ⟨hnw, hnu⟩ := hsg_disj sgId e s B_u hsg hv
    refine ⟨hw.1, by rw [hmem_ne _ (by rw [dynSgIdAddr_div]; exact hnw)]; exact hw.2.1,
      by rw [hmem_ne _ (by rw [dynSlotAddr_div]; exact hnw)]; exact hw.2.2.1,
      fun B_u' h1 h2 h3 => by
        rw [hmem_ne _ (by rw [ptrAddr_div]; exact (hbv10_disj B_u' h1 h2 h3).1)]
        exact hw.2.2.2.1 B_u' h1 h2 h3,
      hw.2.2.2.2.1, fun hl => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hl
    exact ⟨h1, h2, by rw [hmem_ne _ (by rw [ptrAddr_div]; exact hnw)]; exact h3,
      by rw [hmem_ne _ (by rw [ptrAddr_div]; exact hnu hl)]; exact h4, h5, h6⟩
  have hinv' : SgStoreInv w st' st'.numBlocks none 0 :=
    { sgStoreInv_of_chainCoreRep h with hmem_bd := hmem_bd', hwf := hchain_wf' }
  have his10_eq : ∀ B', isBv10Written st' B' = isBv10Written st B' := by
    intro B'
    simp only [isBv10Written_eq]; dsimp only [st']
    rw [decide_eq_decide]
    by_cases hB'B : B' = B
    · subst hB'B
      constructor
      · rintro ⟨_, h2, _, h4, h5, h6⟩
        have hp := hmem_ne _ (by rw [ptrAddr_div]; exact (hbv10_disj _ h2 h4 h5).1)
        dsimp only [st'] at hp; rw [hp] at h6
        exact absurd h6 (hbv10_disj _ h2 h4 h5).2
      · rintro ⟨_, h2, _, h4, h5, h6⟩
        exact absurd h6 (hbv10_disj _ h2 h4 h5).2
    · have hpB' : Function.update st.mem i x (dynBlockLayout.ptrAddr B') =
          st.mem (dynBlockLayout.ptrAddr B') := hmem_ne _ (by rw [ptrAddr_div]; exact hB'B)
      rw [hpB']
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hp := hmem_ne _ (by rw [ptrAddr_div]; exact (hbv10_disj _ h2 h4 h5).1)
        dsimp only [st'] at hp; rw [hp] at h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hp := hmem_ne _ (by rw [ptrAddr_div]; exact (hbv10_disj _ h2 h4 h5).1)
        dsimp only [st'] at hp
        exact ⟨h1, h2, h3, h4, h5, by rw [hp]; exact h6⟩
  have hlw_eq : ∀ B', lookupSgWritten st' B' = lookupSgWritten st B' := fun B' => by
    cases hlw0 : lookupSgWritten st B' with
    | none =>
      refine (sgStore_lookupSgWritten_none_iff hinv' B').mpr fun id e s Bu' hsg hv heq => ?_
      exact (chainCore_lookupSgWritten_none_iff h B').mp hlw0 id e s Bu' hsg hv heq
    | some val =>
      rcases val with ⟨id, s, e, Bu'⟩
      obtain ⟨hsg, hv, hp⟩ := (chainCore_lookupSgWritten_some_iff h B' id s e Bu').mp hlw0
      exact (sgStore_lookupSgWritten_some_iff hinv' B' id s e Bu').mpr ⟨hsg, hv, hp⟩
  have hlu_eq : ∀ Bu', lookupSgUnwritten st' Bu' = lookupSgUnwritten st Bu' := fun Bu' => by
    cases hlu0 : lookupSgUnwritten st Bu' with
    | none =>
      by_cases hBuN : Bu' < st'.numBlocks
      · refine (sgStore_lookupSgUnwritten_none_iff hinv' hBuN).mpr fun id e s hsg hv => ?_
        exact (chainCore_lookupSgUnwritten_none_iff h Bu').mp hlu0 id e s hsg hv
      · simp only [lookupSgUnwritten_eq]; simp [hBuN]
    | some val =>
      rcases val with ⟨id, s, e, Bw'⟩
      obtain ⟨hsg, hv, hp, hl⟩ :=
        (chainCore_lookupSgUnwritten_some_iff h Bu' id s e Bw').mp hlu0
      have hN := (h.hchain_wf id e s Bu' hsg hv).2.2.2.2.2 hl |>.2.1
      exact (sgStore_lookupSgUnwritten_some_iff hinv' Bu' id s e Bw').mpr ⟨hN, hsg, hv, hp, hl⟩
  have hread' : ∀ j < st'.numBlocks * dynBlockLayout.b,
      (dynBlockRead st' j).1 = Function.update mb.val i x j := by
    intro j hj
    have hr := h.hread j hj
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
      rcases hplain with ⟨hBt, h10f, hlwf⟩ | ⟨hBge, hBbb, hBbe, h01t⟩
      · rw [chainRead_lt_plain st' h.hfull hBt (by rw [his10_eq]; exact h10f)
          (by rw [hlw_eq]; exact hlwf)]
        dsimp only [st']; rw [Function.update_self]
      · rw [chainRead_ge_bv01 st' h.hfull hBge hBbb hBbe h01t]
        dsimp only [st']; rw [Function.update_self]
    · rw [Function.update_of_ne hji, ← hr]
      by_cases hlt : j / dynBlockLayout.b < st.threshold
      · cases h10 : isBv10Written st (j / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st' h.hfull hlt (by rw [his10_eq]; exact h10),
            chainRead_lt_bv10 st h.hfull hlt h10]
        | false =>
          cases hlw : lookupSgWritten st (j / dynBlockLayout.b) with
          | some val =>
            rcases val with ⟨id, s, e, Bu⟩
            rw [chainRead_lt_sg st' h.hfull hlt (by rw [his10_eq]; exact h10)
                (by rw [hlw_eq]; exact hlw),
              chainRead_lt_sg st h.hfull hlt h10 hlw]
          | none =>
            rw [chainRead_lt_plain st' h.hfull hlt (by rw [his10_eq]; exact h10)
                (by rw [hlw_eq]; exact hlw),
              chainRead_lt_plain st h.hfull hlt h10 hlw]
            dsimp only [st']; rw [Function.update_of_ne hji]
      · have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
        by_cases h01 : st.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st.bvEnd ∧
            st.bv01.testBit (j / dynBlockLayout.b - st.bvBase) = true
        · rw [chainRead_ge_bv01 st' h.hfull hge h01.1 h01.2.1 h01.2.2,
            chainRead_ge_bv01 st h.hfull hge h01.1 h01.2.1 h01.2.2]
          dsimp only [st']; rw [Function.update_of_ne hji]
        · by_cases h10 : st.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st.bvEnd ∧
              st.bv10.testBit (j / dynBlockLayout.b - st.bvBase) = true
          · have h01f : st.bv01.testBit (j / dynBlockLayout.b - st.bvBase) = false :=
              (h.hbv10_wf.1 _ hge h10.2.1 h10.2.2).1
            rw [chainRead_ge_bv10 st' h.hfull hge h10.1 h10.2.1 h01f h10.2.2,
              chainRead_ge_bv10 st h.hfull hge h10.1 h10.2.1 h01f h10.2.2]
            obtain ⟨hnu, hnw⟩ := hbv10_disj _ hge h10.2.1 h10.2.2
            have hp_eq := hmem_ne _ (by rw [ptrAddr_div]; exact hnu)
            rw [hp_eq]
            have hltw := (h.hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
            have hdiv := chainedDataAddr_div_mem
              (B_w := st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
              (B_u := j / dynBlockLayout.b) (r := j % dynBlockLayout.b)
              (by omega) (Nat.mod_lt j (by decide))
            exact hmem_ne _ (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hnw; exact hnu])
          · cases hlu : lookupSgUnwritten st (j / dynBlockLayout.b) with
            | none =>
              rw [chainRead_ge_00 st' h.hfull hge h01 h10 (by rw [hlu_eq]; exact hlu),
                chainRead_ge_00 st h.hfull hge h01 h10 hlu]
            | some val =>
              rcases val with ⟨id, s, e, Bw⟩
              rw [chainRead_ge_sg st' h.hfull hge h01 h10 (by rw [hlu_eq]; exact hlu),
                chainRead_ge_sg st h.hfull hge h01 h10 hlu]
              obtain ⟨hsg, hv, hp, hl⟩ :=
                (chainCore_lookupSgUnwritten_some_iff h _ id s e Bw).mp hlu
              obtain ⟨hnw, hnu⟩ := hsg_disj id e s _ hsg hv
              have hltw := (h.hchain_wf id e s _ hsg hv).1
              have hdiv := chainedDataAddr_div_mem (B_w := Bw) (B_u := j / dynBlockLayout.b)
                (r := j % dynBlockLayout.b) (by rw [← hp]; omega) (Nat.mod_lt j (by decide))
              exact hmem_ne _ (by rcases hdiv with hd | hd <;> rw [hd] <;>
                [exact hp ▸ hnw; exact hnu hl])
  exact chainCoreRep_of_sgStoreInv hinv' h.hN h.hinit h.hinit_bd h.ht_lt hread'
    h.hbv_win h.hbv01_birth hbv10_wf' h.hchain_ver

/-- Update logical cell `i` inside an already-chained unwritten block `B = i / b ≥ threshold`
(either `bv10` or live `S`-chained) with written partner `B_w < threshold`. -/
theorem writeChainedDataCell_core {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {i x B_w : ℕ} (h : ChainCoreRep w mb st)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hBge : st.threshold ≤ i / dynBlockLayout.b) (hBw_lt : B_w < st.threshold)
    (hchained :
      (st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
        st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = false ∧
        st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true ∧
        st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) = B_w) ∨
      (¬(st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
          st.bv01.testBit (i / dynBlockLayout.b - st.bvBase) = true) ∧
        ¬(st.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st.bvEnd ∧
          st.bv10.testBit (i / dynBlockLayout.b - st.bvBase) = true) ∧
        ∃ id s e, lookupSgUnwritten st (i / dynBlockLayout.b) = some (id, s, e, B_w))) :
    let addr := dynBlockLayout.chainedDataAddr B_w (i / dynBlockLayout.b) (i % dynBlockLayout.b)
    let st' : DynBlockState w := { st with mem := Function.update st.mem addr x }
    ChainCoreRep w (dynBlockStep mb (.write i x)).1 st' := by
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set B := i / dynBlockLayout.b
  set off := i % dynBlockLayout.b
  have hoff : off < dynBlockLayout.b := Nat.mod_lt i (by decide)
  have hne : B_w ≠ B := by omega
  set addr := dynBlockLayout.chainedDataAddr B_w B off
  set st' : DynBlockState w := { st with mem := Function.update st.mem addr x }
  have haddr_div : addr / dynBlockLayout.b = B_w ∨ addr / dynBlockLayout.b = B :=
    chainedDataAddr_div_mem hne hoff
  have haddr_ne_ptr : ∀ B', addr ≠ dynBlockLayout.ptrAddr B' := fun B' =>
    chainedDataAddr_ne_ptrAddr_any hne hoff
  have haddr_ne_sg : ∀ B' < st.threshold, addr ≠ dynSgIdAddr B' := fun B' hlt heq => by
    have h1 : addr / dynBlockLayout.b = B' := by rw [heq]; exact dynSgIdAddr_div B'
    rcases haddr_div with hd | hd
    · have : B' = B_w := h1.symm.trans hd
      subst this; exact dynChainedDataAddr_ne_sgId hne off hoff heq
    · omega
  have haddr_ne_sl : ∀ B' < st.threshold, addr ≠ dynSlotAddr B' := fun B' hlt heq => by
    have h1 : addr / dynBlockLayout.b = B' := by rw [heq]; exact dynSlotAddr_div B'
    rcases haddr_div with hd | hd
    · have : B' = B_w := h1.symm.trans hd
      subst this; exact dynChainedDataAddr_ne_slot hne off hoff heq
    · omega
  have hptr_eq : ∀ B', st'.mem (dynBlockLayout.ptrAddr B') = st.mem (dynBlockLayout.ptrAddr B') :=
    fun B' => Function.update_of_ne (haddr_ne_ptr B').symm _ _
  have hsg_eq : ∀ B' < st.threshold, st'.mem (dynSgIdAddr B') = st.mem (dynSgIdAddr B') :=
    fun B' hlt => Function.update_of_ne (haddr_ne_sg B' hlt).symm _ _
  have hsl_eq : ∀ B' < st.threshold, st'.mem (dynSlotAddr B') = st.mem (dynSlotAddr B') :=
    fun B' hlt => Function.update_of_ne (haddr_ne_sl B' hlt).symm _ _
  have hmem_bd' : ∀ a, st'.mem a < 2 ^ w := fun a => by
    dsimp only [st']
    by_cases ha : a = addr
    · rw [ha, Function.update_self]; exact hx
    · rw [Function.update_of_ne ha]; exact h.hmem_bd a
  have hbv10_wf' :
      (∀ Bu, st'.threshold ≤ Bu → Bu < st'.bvEnd → st'.bv10.testBit (Bu - st'.bvBase) = true →
        st'.bv01.testBit (Bu - st'.bvBase) = false ∧
        let Bw := st'.mem (dynBlockLayout.ptrAddr Bu)
        Bw < st'.threshold ∧ st'.mem (dynBlockLayout.ptrAddr Bw) = Bu) ∧
      (∀ B₁ B₂, st'.threshold ≤ B₁ → B₁ < st'.bvEnd → st'.bv10.testBit (B₁ - st'.bvBase) = true →
        st'.threshold ≤ B₂ → B₂ < st'.bvEnd → st'.bv10.testBit (B₂ - st'.bvBase) = true →
        st'.mem (dynBlockLayout.ptrAddr B₁) = st'.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · simp only [hptr_eq]; exact h.hbv10_wf.1 Bu h1 h2 h3
    · simp only [hptr_eq] at heq; exact h.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have hchain_wf' :
      ∀ sgId e (s : Fin w) B_u, st'.sgMap sgId = some e → e.idx.vals s = some B_u →
        let B_w' := e.partner s
        B_w' < st'.threshold ∧ st'.mem (dynSgIdAddr B_w') = sgId ∧
        st'.mem (dynSlotAddr B_w') = s.val ∧
        (∀ B_u', st'.threshold ≤ B_u' → B_u' < st'.bvEnd →
          st'.bv10.testBit (B_u' - st'.bvBase) = true →
          st'.mem (dynBlockLayout.ptrAddr B_u') ≠ B_w') ∧
        (∀ sgId' e' (s' : Fin w) B_u', st'.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
          e'.partner s' = B_w' → sgId' = sgId ∧ s' = s) ∧
        (isChainLive st' e.ver B_u = true →
          st'.threshold ≤ B_u ∧ B_u < st'.numBlocks ∧
          st'.mem (dynBlockLayout.ptrAddr B_w') = B_u ∧
          st'.mem (dynBlockLayout.ptrAddr B_u) = B_w' ∧
          (st'.bvBase ≤ B_u → B_u < st'.bvEnd →
            st'.bv01.testBit (B_u - st'.bvBase) = false ∧
            st'.bv10.testBit (B_u - st'.bvBase) = false) ∧
          (∀ sgId' e' (s' : Fin w), st'.sgMap sgId' = some e' → e'.idx.vals s' = some B_u →
            isChainLive st' e'.ver B_u = true → sgId' = sgId ∧ s' = s)) := by
    intro sgId e s B_u hsg hv
    have hw := h.hchain_wf sgId e s B_u hsg hv
    refine ⟨hw.1, by rw [hsg_eq _ hw.1]; exact hw.2.1, by rw [hsl_eq _ hw.1]; exact hw.2.2.1,
      fun B_u' h1 h2 h3 => by rw [hptr_eq]; exact hw.2.2.2.1 B_u' h1 h2 h3,
      hw.2.2.2.2.1, fun hl => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hl
    exact ⟨h1, h2, by rw [hptr_eq]; exact h3, by rw [hptr_eq]; exact h4, h5, h6⟩
  have hinv' : SgStoreInv w st' st'.numBlocks none 0 :=
    { sgStoreInv_of_chainCoreRep h with hmem_bd := hmem_bd', hwf := hchain_wf' }
  have his10_eq : ∀ B', isBv10Written st' B' = isBv10Written st B' := fun B' => by
    simp only [isBv10Written_eq]; simp only [hptr_eq]; rfl
  have hlw_eq : ∀ B', lookupSgWritten st' B' = lookupSgWritten st B' := fun B' => by
    cases hlw0 : lookupSgWritten st B' with
    | none =>
      refine (sgStore_lookupSgWritten_none_iff hinv' B').mpr fun id e s Bu' hsg hv heq => ?_
      exact (chainCore_lookupSgWritten_none_iff h B').mp hlw0 id e s Bu' hsg hv heq
    | some val =>
      rcases val with ⟨id, s, e, Bu'⟩
      obtain ⟨hsg, hv, hp⟩ := (chainCore_lookupSgWritten_some_iff h B' id s e Bu').mp hlw0
      exact (sgStore_lookupSgWritten_some_iff hinv' B' id s e Bu').mpr ⟨hsg, hv, hp⟩
  have hlu_eq : ∀ Bu', lookupSgUnwritten st' Bu' = lookupSgUnwritten st Bu' := fun Bu' => by
    cases hlu0 : lookupSgUnwritten st Bu' with
    | none =>
      by_cases hBuN : Bu' < st'.numBlocks
      · refine (sgStore_lookupSgUnwritten_none_iff hinv' hBuN).mpr fun id e s hsg hv => ?_
        exact (chainCore_lookupSgUnwritten_none_iff h Bu').mp hlu0 id e s hsg hv
      · simp only [lookupSgUnwritten_eq]; simp [hBuN]
    | some val =>
      rcases val with ⟨id, s, e, Bw'⟩
      obtain ⟨hsg, hv, hp, hl⟩ :=
        (chainCore_lookupSgUnwritten_some_iff h Bu' id s e Bw').mp hlu0
      have hN := (h.hchain_wf id e s Bu' hsg hv).2.2.2.2.2 hl |>.2.1
      exact (sgStore_lookupSgUnwritten_some_iff hinv' Bu' id s e Bw').mpr ⟨hN, hsg, hv, hp, hl⟩
  have hBw_chained : isBv10Written st B_w = true ∨ (lookupSgWritten st B_w).isSome = true := by
    rcases hchained with ⟨hbb, hbe, _, h10t, hptr⟩ | ⟨_, _, id, s, e, hlu⟩
    · left
      have hbk := (h.hbv10_wf.1 B hBge hbe h10t).2.2
      rw [hptr] at hbk
      simp only [isBv10Written_eq]; rw [decide_eq_true_iff, hbk]
      exact ⟨hBw_lt, hBge, hbb, hbe, h10t, hptr⟩
    · right
      obtain ⟨hsg, hv, hp, _⟩ := (chainCore_lookupSgUnwritten_some_iff h B id s e B_w).mp hlu
      rw [(chainCore_lookupSgWritten_some_iff h B_w id s e B).mpr ⟨hsg, hv, hp⟩]; rfl
  have hread' : ∀ j < st'.numBlocks * dynBlockLayout.b,
      (dynBlockRead st' j).1 = Function.update mb.val i x j := by
    intro j hj
    have hr := h.hread j hj
    by_cases hBjB : j / dynBlockLayout.b = B
    · have hmod_iff : dynBlockLayout.chainedDataAddr B_w B (j % dynBlockLayout.b) = addr ↔
          j = i := by
        constructor
        · intro heq
          have hre := (dynBlockLayout.chained_rearrangement hne).1
            (a₁ := ⟨j % dynBlockLayout.b, Nat.mod_lt j (by decide)⟩) (a₂ := ⟨off, hoff⟩) heq
          have hm : j % dynBlockLayout.b = i % dynBlockLayout.b := congrArg Fin.val hre
          have hd1 := Nat.div_add_mod j dynBlockLayout.b
          have hd2 := Nat.div_add_mod i dynBlockLayout.b
          dsimp only [B] at hBjB; rw [hBjB, hm] at hd1; omega
        · intro heq; subst heq; rfl
      rcases hchained with ⟨hbb, hbe, h01f, h10t, hptr⟩ | ⟨hn01, hn10, id, s, e, hlu⟩
      · rw [chainRead_ge_bv10 st' h.hfull (by rw [hBjB]; exact hBge) (by rw [hBjB]; exact hbb)
          (by rw [hBjB]; exact hbe) (by rw [hBjB]; exact h01f) (by rw [hBjB]; exact h10t)]
        rw [chainRead_ge_bv10 st h.hfull (by rw [hBjB]; exact hBge) (by rw [hBjB]; exact hbb)
          (by rw [hBjB]; exact hbe) (by rw [hBjB]; exact h01f) (by rw [hBjB]; exact h10t)] at hr
        rw [hptr_eq, hBjB, hptr]
        rw [hBjB, hptr] at hr
        dsimp only [st']
        by_cases hji : j = i
        · subst hji; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hji, Function.update_of_ne (mt hmod_iff.mp hji), hr]
      · rw [chainRead_ge_sg st' h.hfull (by rw [hBjB]; exact hBge) (by rw [hBjB]; exact hn01)
          (by rw [hBjB]; exact hn10) (by rw [hlu_eq, hBjB]; exact hlu)]
        rw [chainRead_ge_sg st h.hfull (by rw [hBjB]; exact hBge) (by rw [hBjB]; exact hn01)
          (by rw [hBjB]; exact hn10) (by rw [hBjB]; exact hlu)] at hr
        rw [hBjB] at hr ⊢
        dsimp only [st']
        by_cases hji : j = i
        · subst hji; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hji, Function.update_of_ne (mt hmod_iff.mp hji), hr]
    · have hji : j ≠ i := fun heq => hBjB (by rw [heq])
      rw [Function.update_of_ne hji, ← hr]
      by_cases hlt : j / dynBlockLayout.b < st.threshold
      · cases h10 : isBv10Written st (j / dynBlockLayout.b) with
        | true =>
          rw [chainRead_lt_bv10 st' h.hfull hlt (by rw [his10_eq]; exact h10),
            chainRead_lt_bv10 st h.hfull hlt h10]
        | false =>
          cases hlw : lookupSgWritten st (j / dynBlockLayout.b) with
          | some val =>
            rcases val with ⟨id, s, e, Bu⟩
            rw [chainRead_lt_sg st' h.hfull hlt (by rw [his10_eq]; exact h10)
                (by rw [hlw_eq]; exact hlw),
              chainRead_lt_sg st h.hfull hlt h10 hlw]
          | none =>
            rw [chainRead_lt_plain st' h.hfull hlt (by rw [his10_eq]; exact h10)
                (by rw [hlw_eq]; exact hlw),
              chainRead_lt_plain st h.hfull hlt h10 hlw]
            have hne_j : j ≠ addr := fun heq => by
              have hne_w : j / dynBlockLayout.b ≠ B_w := fun hbw => by
                rw [hbw] at h10 hlw
                rcases hBw_chained with h1 | h2
                · rw [h1] at h10; simp at h10
                · rw [hlw] at h2; simp at h2
              rcases haddr_div with hd | hd <;> [rw [← heq] at hd; rw [← heq] at hd] <;> omega
            dsimp only [st']; rw [Function.update_of_ne hne_j]
      · have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
        by_cases h01 : st.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st.bvEnd ∧
            st.bv01.testBit (j / dynBlockLayout.b - st.bvBase) = true
        · rw [chainRead_ge_bv01 st' h.hfull hge h01.1 h01.2.1 h01.2.2,
            chainRead_ge_bv01 st h.hfull hge h01.1 h01.2.1 h01.2.2]
          have hne_j : j ≠ addr := fun heq => by
            rcases haddr_div with hd | hd <;> [rw [← heq] at hd; rw [← heq] at hd] <;> omega
          dsimp only [st']; rw [Function.update_of_ne hne_j]
        · by_cases h10 : st.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st.bvEnd ∧
              st.bv10.testBit (j / dynBlockLayout.b - st.bvBase) = true
          · have h01f := (h.hbv10_wf.1 _ hge h10.2.1 h10.2.2).1
            rw [chainRead_ge_bv10 st' h.hfull hge h10.1 h10.2.1 h01f h10.2.2,
              chainRead_ge_bv10 st h.hfull hge h10.1 h10.2.1 h01f h10.2.2, hptr_eq]
            have hltw := (h.hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
            have hne_w : st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠ B_w := by
              intro heq
              rcases hchained with ⟨_, hbe, _, h10B, hptrB⟩ | ⟨_, _, id, s, e, hluB⟩
              · exact hBjB (h.hbv10_wf.2 _ B hge h10.2.1 h10.2.2 hBge hbe h10B
                  (heq.trans hptrB.symm))
              · obtain ⟨hsg, hv, hp, _⟩ :=
                  (chainCore_lookupSgUnwritten_some_iff h B id s e B_w).mp hluB
                exact (h.hchain_wf id e s B hsg hv).2.2.2.1 _ hge h10.2.1 h10.2.2
                  (heq.trans hp.symm)
            have hdiv := chainedDataAddr_div_mem
              (B_w := st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
              (B_u := j / dynBlockLayout.b) (r := j % dynBlockLayout.b)
              (by omega) (Nat.mod_lt j (by decide))
            have hne_a : dynBlockLayout.chainedDataAddr
                (st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
                (j / dynBlockLayout.b) (j % dynBlockLayout.b) ≠ addr := fun heq => by
              rw [heq] at hdiv
              rcases hdiv with hd1 | hd1 <;> rcases haddr_div with hd2 | hd2 <;> omega
            dsimp only [st']; rw [Function.update_of_ne hne_a]
          · cases hlu : lookupSgUnwritten st (j / dynBlockLayout.b) with
            | none =>
              rw [chainRead_ge_00 st' h.hfull hge h01 h10 (by rw [hlu_eq]; exact hlu),
                chainRead_ge_00 st h.hfull hge h01 h10 hlu]
            | some val =>
              rcases val with ⟨id', s', e', Bw'⟩
              rw [chainRead_ge_sg st' h.hfull hge h01 h10 (by rw [hlu_eq]; exact hlu),
                chainRead_ge_sg st h.hfull hge h01 h10 hlu]
              obtain ⟨hsg', hv', hp', _⟩ :=
                (chainCore_lookupSgUnwritten_some_iff h _ id' s' e' Bw').mp hlu
              have hltw := (h.hchain_wf id' e' s' _ hsg' hv').1
              have hne_w : Bw' ≠ B_w := by
                intro heq
                rcases hchained with ⟨_, hbe, _, h10B, hptrB⟩ | ⟨_, _, id, s, e, hluB⟩
                · exact (h.hchain_wf id' e' s' _ hsg' hv').2.2.2.1 B hBge hbe h10B
                    (by rw [hptrB, ← heq, hp'])
                · obtain ⟨hsg, hv, hp, _⟩ :=
                    (chainCore_lookupSgUnwritten_some_iff h B id s e B_w).mp hluB
                  have ⟨hid, hs⟩ :=
                    (h.hchain_wf id e s B hsg hv).2.2.2.2.1 id' e' s' _ hsg' hv'
                      (by rw [hp', hp, heq])
                  subst hid; subst hs; rw [hsg] at hsg'; cases hsg'
                  rw [hv] at hv'; simp only [Option.some.injEq] at hv'; exact hBjB hv'.symm
              have hdiv := chainedDataAddr_div_mem (B_w := Bw') (B_u := j / dynBlockLayout.b)
                (r := j % dynBlockLayout.b) (by rw [← hp']; omega) (Nat.mod_lt j (by decide))
              have hne_a : dynBlockLayout.chainedDataAddr Bw' (j / dynBlockLayout.b)
                  (j % dynBlockLayout.b) ≠ addr := fun heq => by
                rw [heq] at hdiv
                rcases hdiv with hd1 | hd1 <;> rcases haddr_div with hd2 | hd2 <;> omega
              dsimp only [st']; rw [Function.update_of_ne hne_a]
  exact chainCoreRep_of_sgStoreInv hinv' h.hN h.hinit h.hinit_bd h.ht_lt hread'
    h.hbv_win h.hbv01_birth hbv10_wf' h.hchain_ver

/-! ## Section 3: Chain Relocation (`bv10` and `S`) on `acquireFreshWritten` Miss -/

/-- Relocate a `bv10` chain `(B, B_u)` to `(B_new, B_u)`, initialize `B`, and write `i ↦ x`. -/
theorem relocateBv10AndWrite_core {w : ℕ} {mb : DynBlockModel} {stA st2 : DynBlockState w}
    {i x B_u B_new : ℕ} (hA : ChainCoreRep w mb stA)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hBt : i / dynBlockLayout.b < stA.threshold)
    (h10B : isBv10Written stA (i / dynBlockLayout.b) = true)
    (hBu_eq : B_u = stA.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
    (hp : AcquireFreshPost w mb stA B_u st2 B_new false) :
    let mem2 := relocateChainMem st2.mem (i / dynBlockLayout.b) B_new B_u st2.initVal false 0 0
    let st3 : DynBlockState w := { st2 with mem := Function.update mem2 i x }
    ChainCoreRep w (dynBlockStep mb (.write i x)).1 st3 := by
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set B := i / dynBlockLayout.b
  have h10_0 := h10B
  simp only [isBv10Written_eq] at h10_0
  rw [decide_eq_true_iff, ← hBu_eq] at h10_0
  obtain ⟨_, hBu_geA, hBu_bbA, hBu_beA, hBu_10A, hBu_backA⟩ := h10_0
  have hmiss := hp.hbv10_target_miss rfl hBu_bbA hBu_beA hBu_10A
  rw [hBu_backA] at hmiss
  obtain ⟨hnew_ne_B, hBu_bb2, hBu_be2, hBu_10_2, hptr_u2, hptr_w2, his10_B2⟩ := hmiss
  obtain ⟨hBu_ge2, hnew_ne_Bu⟩ := hp.hhit_false rfl
  have hB_lt2 : B < st2.threshold := by have := hp.ht_ge; omega
  have hB_ne_Bu : B ≠ B_u := by omega
  set mem2 := relocateChainMem st2.mem B B_new B_u st2.initVal false 0 0
  set mem3 := Function.update mem2 i x
  set st3 : DynBlockState w := { st2 with mem := mem3 }
  have hrel := relocateChainMem_spec (mem := st2.mem) (initVal := st2.initVal)
    (useVer := false) (sgId := 0) (slot := 0) hnew_ne_B hnew_ne_Bu hB_ne_Bu
  have hmem3_bd : ∀ a, mem3 a < 2 ^ w := fun a => by
    dsimp only [mem3]
    by_cases ha : a = i
    · rw [ha, Function.update_self]; exact hx
    · rw [Function.update_of_ne ha]
      have hNbd := hp.hN_bd; rw [dynBlockLayout_b] at hNbd
      exact relocateChainMem_bd hp.hinv.hmem_bd (by have := hp.hBf_lt; have := hp.ht_lt; omega)
        (by have := hp.hbv_win.2.2.1; omega) hp.hinit_bd (fun hf => by simp at hf) a
  have hmem3_other : ∀ a, a / dynBlockLayout.b ≠ B → a / dynBlockLayout.b ≠ B_new →
      a / dynBlockLayout.b ≠ B_u → mem3 a = st2.mem a := fun a h1 h2 h3 => by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => h1 (by rw [heq]))]
    exact hrel.2.2.2.2.2 a h1 h2 h3
  have hmem3_ptr_new : mem3 (dynBlockLayout.ptrAddr B_new) = B_u := by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => hnew_ne_B (by rw [← ptrAddr_div B_new, heq]))]
    exact hrel.1
  have hmem3_ptr_u : mem3 (dynBlockLayout.ptrAddr B_u) = B_new := by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => hB_ne_Bu.symm (by rw [← ptrAddr_div B_u, heq]))]
    exact hrel.2.1
  have hbv10_other : ∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = true → Bu' ≠ B_u →
      st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B ∧
      st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B_new := fun Bu' h1 h2 h3 hne =>
    ⟨fun heq => hne (hp.hbv10_wf.2 Bu' B_u h1 h2 h3 hBu_ge2 hBu_be2 hBu_10_2
        (heq.trans hptr_u2.symm)),
      hp.hBf_nbv10 Bu' h1 h2 h3⟩
  have hsg_disj : ∀ id e (s : Fin w) Bu', st2.sgMap id = some e → e.idx.vals s = some Bu' →
      e.partner s ≠ B ∧ e.partner s ≠ B_new ∧
      (isChainLive st2 e.ver Bu' = true → Bu' ≠ B ∧ Bu' ≠ B_new ∧ Bu' ≠ B_u) := by
    intro id e s Bu' hsg hv
    have hw := hp.hinv.hwf id e s Bu' hsg hv
    refine ⟨fun heq => hw.2.2.2.1 B_u hBu_ge2 hBu_be2 hBu_10_2 (hptr_u2.trans heq.symm),
      fun heq => by
        have hsome := (sgStore_lookupSgWritten_some_iff hp.hinv B_new id s e Bu').mpr
          ⟨hsg, hv, heq⟩
        rw [hp.hBf_nsg] at hsome; simp at hsome,
      fun hl => by
        obtain ⟨h1, _, _, _, h5, _⟩ := hw.2.2.2.2.2 hl
        exact ⟨by omega, by have := hp.hBf_lt; omega, fun heq => by
          subst heq; have hf := (h5 hBu_bb2 hBu_be2).2; rw [hBu_10_2] at hf; simp at hf⟩⟩
  have hbv10_wf3 :
      (∀ Bu, st3.threshold ≤ Bu → Bu < st3.bvEnd → st3.bv10.testBit (Bu - st3.bvBase) = true →
        st3.bv01.testBit (Bu - st3.bvBase) = false ∧
        let Bw := st3.mem (dynBlockLayout.ptrAddr Bu)
        Bw < st3.threshold ∧ st3.mem (dynBlockLayout.ptrAddr Bw) = Bu) ∧
      (∀ B₁ B₂, st3.threshold ≤ B₁ → B₁ < st3.bvEnd → st3.bv10.testBit (B₁ - st3.bvBase) = true →
        st3.threshold ≤ B₂ → B₂ < st3.bvEnd → st3.bv10.testBit (B₂ - st3.bvBase) = true →
        st3.mem (dynBlockLayout.ptrAddr B₁) = st3.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · dsimp only [st3] at h1 h2 h3 ⊢
      by_cases hBu : Bu = B_u
      · rw [hBu, hmem3_ptr_u, hmem3_ptr_new]
        exact ⟨(hp.hbv10_wf.1 B_u (hBu ▸ h1) (hBu ▸ h2) (hBu ▸ h3)).1, hp.hBf_lt, rfl⟩
      · obtain ⟨h01, hlt, hbk⟩ := hp.hbv10_wf.1 Bu h1 h2 h3
        obtain ⟨hnB, hnN⟩ := hbv10_other Bu h1 h2 h3 hBu
        have hp1 : mem3 (dynBlockLayout.ptrAddr Bu) = st2.mem (dynBlockLayout.ptrAddr Bu) :=
          hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hBu)
        have hp2 : mem3 (dynBlockLayout.ptrAddr (st2.mem (dynBlockLayout.ptrAddr Bu))) = Bu := by
          rw [hmem3_other _ (by rw [ptrAddr_div]; exact hnB)
            (by rw [ptrAddr_div]; exact hnN) (by rw [ptrAddr_div]; omega)]
          exact hbk
        exact ⟨h01, by rw [hp1]; exact hlt, by rw [hp1]; exact hp2⟩
    · dsimp only [st3] at h1 h2 h3 h4 h5 h6 heq
      by_cases h1u : B₁ = B_u
      · by_cases h2u : B₂ = B_u
        · exact h1u.trans h2u.symm
        · rw [h1u, hmem3_ptr_u, hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact h2u)]
            at heq
          exact absurd heq.symm (hbv10_other B₂ h4 h5 h6 h2u).2
      · by_cases h2u : B₂ = B_u
        · rw [h2u, hmem3_ptr_u, hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact h1u)]
            at heq
          exact absurd heq (hbv10_other B₁ h1 h2 h3 h1u).2
        · rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
              (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact h1u),
            hmem3_other _ (by rw [ptrAddr_div]; omega)
              (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact h2u)]
            at heq
          exact hp.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have hchain_wf3 :
      ∀ sgId e (s : Fin w) Bu', st3.sgMap sgId = some e → e.idx.vals s = some Bu' →
        let Bw' := e.partner s
        Bw' < st3.threshold ∧ st3.mem (dynSgIdAddr Bw') = sgId ∧
        st3.mem (dynSlotAddr Bw') = s.val ∧
        (∀ B_u', st3.threshold ≤ B_u' → B_u' < st3.bvEnd →
          st3.bv10.testBit (B_u' - st3.bvBase) = true →
          st3.mem (dynBlockLayout.ptrAddr B_u') ≠ Bw') ∧
        (∀ sgId' e' (s' : Fin w) B_u', st3.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
          e'.partner s' = Bw' → sgId' = sgId ∧ s' = s) ∧
        (isChainLive st3 e.ver Bu' = true →
          st3.threshold ≤ Bu' ∧ Bu' < st3.numBlocks ∧
          st3.mem (dynBlockLayout.ptrAddr Bw') = Bu' ∧
          st3.mem (dynBlockLayout.ptrAddr Bu') = Bw' ∧
          (st3.bvBase ≤ Bu' → Bu' < st3.bvEnd →
            st3.bv01.testBit (Bu' - st3.bvBase) = false ∧
            st3.bv10.testBit (Bu' - st3.bvBase) = false) ∧
          (∀ sgId' e' (s' : Fin w), st3.sgMap sgId' = some e' → e'.idx.vals s' = some Bu' →
            isChainLive st3 e'.ver Bu' = true → sgId' = sgId ∧ s' = s)) := by
    intro sgId e s Bu' hsg hv
    have hw := hp.hinv.hwf sgId e s Bu' hsg hv
    obtain ⟨hnB, hnN, hlive_d⟩ := hsg_disj sgId e s Bu' hsg hv
    refine ⟨hw.1,
      by dsimp only [st3]; rw [hmem3_other _ (by rw [dynSgIdAddr_div]; exact hnB)
          (by rw [dynSgIdAddr_div]; exact hnN) (by rw [dynSgIdAddr_div]; omega)]; exact hw.2.1,
      by dsimp only [st3]; rw [hmem3_other _ (by rw [dynSlotAddr_div]; exact hnB)
          (by rw [dynSlotAddr_div]; exact hnN) (by rw [dynSlotAddr_div]; omega)]; exact hw.2.2.1,
      fun B_u' h1 h2 h3 => by
        dsimp only [st3] at h1 h2 h3 ⊢
        by_cases hbu : B_u' = B_u
        · subst hbu; rw [hmem3_ptr_u]; exact hnN.symm
        · rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hbu)]
          exact hw.2.2.2.1 B_u' h1 h2 h3,
      hw.2.2.2.2.1, fun hl => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hl
    obtain ⟨hnuB, hnuN, hnuU⟩ := hlive_d hl
    exact ⟨h1, h2,
      by dsimp only [st3]; rw [hmem3_other _ (by rw [ptrAddr_div]; exact hnB)
          (by rw [ptrAddr_div]; exact hnN) (by rw [ptrAddr_div]; omega)]; exact h3,
      by dsimp only [st3]; rw [hmem3_other _ (by rw [ptrAddr_div]; exact hnuB)
          (by rw [ptrAddr_div]; exact hnuN) (by rw [ptrAddr_div]; exact hnuU)]; exact h4,
      h5, h6⟩
  have hinv3 : SgStoreInv w st3 st3.numBlocks none 0 :=
    { hp.hinv with hmem_bd := hmem3_bd, hwf := hchain_wf3 }
  have his10_B3 : isBv10Written st3 B = false := by
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_false_iff_not]
    rintro ⟨_, h2, _, h4, h5, h6⟩
    by_cases hbu : mem3 (dynBlockLayout.ptrAddr B) = B_u
    · rw [hbu, hmem3_ptr_u] at h6; exact hnew_ne_B h6
    · rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
        (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hbu)] at h6
      exact (hbv10_other _ h2 h4 h5 hbu).1 h6
  have his10_new3 : isBv10Written st3 B_new = true := by
    simp only [isBv10Written_eq]; dsimp only [st3]
    rw [decide_eq_true_iff, hmem3_ptr_new, hmem3_ptr_u]
    exact ⟨hp.hBf_lt, hBu_ge2, hBu_bb2, hBu_be2, hBu_10_2, rfl⟩
  have his10_other3 : ∀ B', B' ≠ B → B' ≠ B_new → isBv10Written st3 B' = isBv10Written st2 B' := by
    intro B' h1 h2
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_decide]
    by_cases hlt : B' < st2.threshold
    · have hpB' : mem3 (dynBlockLayout.ptrAddr B') = st2.mem (dynBlockLayout.ptrAddr B') :=
        hmem3_other _ (by rw [ptrAddr_div]; exact h1) (by rw [ptrAddr_div]; exact h2)
          (by rw [ptrAddr_div]; omega)
      rw [hpB']
      constructor
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        by_cases hbu : st2.mem (dynBlockLayout.ptrAddr B') = B_u
        · rw [hbu, hmem3_ptr_u] at hf; exact absurd hf.symm h2
        · rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hbu)] at hf
          exact ⟨ha, hb, hc, hd, he, hf⟩
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        have hbu : st2.mem (dynBlockLayout.ptrAddr B') ≠ B_u := fun heq => by
          rw [heq, hptr_u2] at hf; exact h1 hf.symm
        exact ⟨ha, hb, hc, hd, he, by
          rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hbu)]
          exact hf⟩
    · exact ⟨fun p => absurd p.1 hlt, fun p => absurd p.1 hlt⟩
  have hlw_eq3 : ∀ B', lookupSgWritten st3 B' = lookupSgWritten st2 B' := fun B' => by
    cases hlw0 : lookupSgWritten st2 B' with
    | none =>
      refine (sgStore_lookupSgWritten_none_iff hinv3 B').mpr fun id e s Bu' hsg hv heq => ?_
      exact (sgStore_lookupSgWritten_none_iff hp.hinv B').mp hlw0 id e s Bu' hsg hv heq
    | some val =>
      rcases val with ⟨id, s, e, Bu'⟩
      obtain ⟨hsg, hv, hp'⟩ := (sgStore_lookupSgWritten_some_iff hp.hinv B' id s e Bu').mp hlw0
      exact (sgStore_lookupSgWritten_some_iff hinv3 B' id s e Bu').mpr ⟨hsg, hv, hp'⟩
  have hlu_eq3 : ∀ Bu', lookupSgUnwritten st3 Bu' = lookupSgUnwritten st2 Bu' := fun Bu' => by
    cases hlu0 : lookupSgUnwritten st2 Bu' with
    | none =>
      by_cases hBuN : Bu' < st3.numBlocks
      · refine (sgStore_lookupSgUnwritten_none_iff hinv3 hBuN).mpr fun id e s hsg hv => ?_
        exact (sgStore_lookupSgUnwritten_none_iff hp.hinv hBuN).mp hlu0 id e s hsg hv
      · simp only [lookupSgUnwritten_eq]; simp [hBuN]
    | some val =>
      rcases val with ⟨id, s, e, Bw'⟩
      obtain ⟨hN, hsg, hv, hp', hl⟩ :=
        (sgStore_lookupSgUnwritten_some_iff hp.hinv Bu' id s e Bw').mp hlu0
      exact (sgStore_lookupSgUnwritten_some_iff hinv3 Bu' id s e Bw').mpr ⟨hN, hsg, hv, hp', hl⟩
  have hlw_B3 : lookupSgWritten st3 B = none :=
    (sgStore_lookupSgWritten_none_iff hinv3 B).mpr fun id e s Bu' hsg hv heq =>
      (hsg_disj id e s Bu' hsg hv).1 heq
  have hread3 : ∀ j < st3.numBlocks * dynBlockLayout.b,
      (dynBlockRead st3 j).1 = Function.update mb.val i x j := by
    intro j hj
    by_cases hBjB : j / dynBlockLayout.b = B
    · rw [chainRead_lt_plain st3 hp.hfull (by rw [hBjB]; exact hB_lt2)
        (by rw [hBjB]; exact his10_B3) (by rw [hBjB]; exact hlw_B3)]
      dsimp only [st3, mem3]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        rw [show mem2 j = st2.initVal from hrel.2.2.2.1 j hBjB]
        have hrA := hA.hread j (by rw [← hp.hN]; exact hj)
        rw [chainRead_lt_bv10 stA hA.hfull (by rw [hBjB]; exact hBt)
          (by rw [hBjB]; exact h10B)] at hrA
        rw [← hrA, hp.hinit]
    · have hji : j ≠ i := fun heq => hBjB (by rw [heq])
      rw [Function.update_of_ne hji]
      by_cases hBjN : j / dynBlockLayout.b = B_new
      · rw [chainRead_lt_bv10 st3 hp.hfull (by rw [hBjN]; exact hp.hBf_lt)
          (by rw [hBjN]; exact his10_new3)]
        exact (hp.hBf_initVal rfl j hj hBjN).symm
      · have hr2 := hp.hread j hj (Or.inr hBjN)
        rw [← hr2]
        by_cases hlt : j / dynBlockLayout.b < st2.threshold
        · cases h10 : isBv10Written st2 (j / dynBlockLayout.b) with
          | true =>
            rw [chainRead_lt_bv10 st3 hp.hfull hlt (by rw [his10_other3 _ hBjB hBjN]; exact h10),
              chainRead_lt_bv10 st2 hp.hfull hlt h10]
          | false =>
            cases hlw : lookupSgWritten st2 (j / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id, s, e, Bu⟩
              rw [chainRead_lt_sg st3 hp.hfull hlt (by rw [his10_other3 _ hBjB hBjN]; exact h10)
                  (by rw [hlw_eq3]; exact hlw),
                chainRead_lt_sg st2 hp.hfull hlt h10 hlw]
            | none =>
              rw [chainRead_lt_plain st3 hp.hfull hlt (by rw [his10_other3 _ hBjB hBjN]; exact h10)
                  (by rw [hlw_eq3]; exact hlw),
                chainRead_lt_plain st2 hp.hfull hlt h10 hlw]
              exact hmem3_other j hBjB hBjN (by omega)
        · have hge : st2.threshold ≤ j / dynBlockLayout.b := by omega
          by_cases hBjU : j / dynBlockLayout.b = B_u
          · have h01f := (hp.hbv10_wf.1 B_u hBu_ge2 hBu_be2 hBu_10_2).1
            rw [chainRead_ge_bv10 st3 hp.hfull hge (by rw [hBjU]; exact hBu_bb2)
                (by rw [hBjU]; exact hBu_be2) (by rw [hBjU]; exact h01f)
                (by rw [hBjU]; exact hBu_10_2),
              chainRead_ge_bv10 st2 hp.hfull hge (by rw [hBjU]; exact hBu_bb2)
                (by rw [hBjU]; exact hBu_be2) (by rw [hBjU]; exact h01f)
                (by rw [hBjU]; exact hBu_10_2)]
            rw [hBjU]; dsimp only [st3]
            rw [hmem3_ptr_u, hptr_u2]
            have hdiv := chainedDataAddr_div_mem (r := j % dynBlockLayout.b) hnew_ne_Bu
              (Nat.mod_lt j (by decide))
            dsimp only [mem3]
            rw [Function.update_of_ne (fun heq => by
              rcases hdiv with hd | hd <;> rw [heq] at hd <;> omega)]
            exact hrel.2.2.2.2.1 (j % dynBlockLayout.b) (Nat.mod_lt j (by decide))
          · by_cases h01 : st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
                st2.bv01.testBit (j / dynBlockLayout.b - st2.bvBase) = true
            · rw [chainRead_ge_bv01 st3 hp.hfull hge h01.1 h01.2.1 h01.2.2,
                chainRead_ge_bv01 st2 hp.hfull hge h01.1 h01.2.1 h01.2.2]
              exact hmem3_other j hBjB hBjN hBjU
            · by_cases h10 : st2.bvBase ≤ j / dynBlockLayout.b ∧
                  j / dynBlockLayout.b < st2.bvEnd ∧
                  st2.bv10.testBit (j / dynBlockLayout.b - st2.bvBase) = true
              · have h01f := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).1
                rw [chainRead_ge_bv10 st3 hp.hfull hge h10.1 h10.2.1 h01f h10.2.2,
                  chainRead_ge_bv10 st2 hp.hfull hge h10.1 h10.2.1 h01f h10.2.2]
                obtain ⟨hnB, hnN⟩ := hbv10_other _ hge h10.2.1 h10.2.2 hBjU
                have hltw := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
                dsimp only [st3]
                rw [hmem3_other (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                  (by rw [ptrAddr_div]; exact hBjB) (by rw [ptrAddr_div]; exact hBjN)
                  (by rw [ptrAddr_div]; exact hBjU)]
                have hdiv := chainedDataAddr_div_mem
                  (B_w := st2.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
                  (B_u := j / dynBlockLayout.b) (r := j % dynBlockLayout.b)
                  (by omega) (Nat.mod_lt j (by decide))
                exact hmem3_other _
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hnB; exact hBjB])
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hnN; exact hBjN])
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [omega; exact hBjU])
              · cases hlu : lookupSgUnwritten st2 (j / dynBlockLayout.b) with
                | none =>
                  rw [chainRead_ge_00 st3 hp.hfull hge h01 h10 (by rw [hlu_eq3]; exact hlu),
                    chainRead_ge_00 st2 hp.hfull hge h01 h10 hlu]
                | some val =>
                  rcases val with ⟨id, s, e, Bw⟩
                  rw [chainRead_ge_sg st3 hp.hfull hge h01 h10 (by rw [hlu_eq3]; exact hlu),
                    chainRead_ge_sg st2 hp.hfull hge h01 h10 hlu]
                  obtain ⟨_, hsg, hv, hp', _⟩ :=
                    (sgStore_lookupSgUnwritten_some_iff hp.hinv _ id s e Bw).mp hlu
                  obtain ⟨hnB, hnN, _⟩ := hsg_disj id e s _ hsg hv
                  have hltw := (hp.hinv.hwf id e s _ hsg hv).1
                  have hdiv := chainedDataAddr_div_mem (B_w := Bw) (B_u := j / dynBlockLayout.b)
                    (r := j % dynBlockLayout.b) (by rw [← hp']; omega) (Nat.mod_lt j (by decide))
                  exact hmem3_other _
                    (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hp' ▸ hnB; exact hBjB])
                    (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hp' ▸ hnN; exact hBjN])
                    (by rcases hdiv with hd | hd <;> rw [hd] <;> [rw [← hp']; skip] <;> omega)
  exact chainCoreRep_of_sgStoreInv hinv3 (hp.hN.trans hA.hN) (hp.hinit.trans hA.hinit)
    hp.hinit_bd hp.ht_lt hread3 hp.hbv_win hp.hbv01_birth hbv10_wf3 hp.hchain_ver

/-- Relocate a live `S` chain `(B, B_u)` to `(B_new, B_u)`, updating partner in `sgMap`,
initializing `B`, and writing `i ↦ x`. -/
theorem relocateSgAndWrite_core {w : ℕ} {mb : DynBlockModel} {stA st2 : DynBlockState w}
    {i x sgId B_u B_new id2 : ℕ} {s s2 : Fin w} {e eCur : SubgroupEntry w}
    (hA : ChainCoreRep w mb stA)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hBt : i / dynBlockLayout.b < stA.threshold)
    (h10fA : isBv10Written stA (i / dynBlockLayout.b) = false)
    (hlwA : lookupSgWritten stA (i / dynBlockLayout.b) = some (sgId, s, e, B_u))
    (hliveA : isChainLive stA e.ver B_u = true)
    (hp : AcquireFreshPost w mb stA B_u st2 B_new false)
    (hlu2 : lookupSgUnwritten st2 B_u = some (id2, s2, eCur, i / dynBlockLayout.b))
    (hlw2 : lookupSgWritten st2 (i / dynBlockLayout.b) = some (id2, s2, eCur, B_u))
    (his10_B2 : isBv10Written st2 (i / dynBlockLayout.b) = false)
    (hnew_ne_B : B_new ≠ i / dynBlockLayout.b) :
    let mem2 :=
      relocateChainMem st2.mem (i / dynBlockLayout.b) B_new B_u st2.initVal true id2 s2.val
    let sgMap2 := Function.update st2.sgMap id2 (some (eCur.updatePartner s2 B_new))
    let st3 : DynBlockState w := { st2 with mem := Function.update mem2 i x, sgMap := sgMap2 }
    ChainCoreRep w (dynBlockStep mb (.write i x)).1 st3 ∧
    dynFreeBlocks st3 = dynFreeBlocks st2 ∧
    oldDrainQ st3 = oldDrainQ st2 ∧
    curChains st3 = curChains st2 ∧
    dynBlockPot w st3 = dynBlockPot w st2 := by
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set B := i / dynBlockLayout.b
  obtain ⟨hBu_lt2, hsg2, hv2, hpart2, hlive2⟩ :=
    (sgStore_lookupSgUnwritten_some_iff hp.hinv B_u id2 s2 eCur B).mp hlu2
  obtain ⟨hBu_ge2, hnew_ne_Bu⟩ := hp.hhit_false rfl
  have hB_lt2 : B < st2.threshold := by have := hp.ht_ge; omega
  have hB_ne_Bu : B ≠ B_u := by omega
  set eNew := eCur.updatePartner s2 B_new
  have heNew_idx : eNew.idx = eCur.idx := rfl
  have heNew_ver : eNew.ver = eCur.ver := rfl
  have heNew_sz : eNew.idx.size = eCur.idx.size := rfl
  have heNew_part : ∀ s', eNew.partner s' = if s' = s2 then B_new else eCur.partner s' := by
    intro s'
    simp only [eNew, SubgroupEntry.updatePartner_partner]
    by_cases hs : s' = s2
    · subst hs; simp
    · simp [hs]
  set mem2 := relocateChainMem st2.mem B B_new B_u st2.initVal true id2 s2.val
  set mem3 := Function.update mem2 i x
  set sgMap2 := Function.update st2.sgMap id2 (some eNew)
  set st3 : DynBlockState w := { st2 with mem := mem3, sgMap := sgMap2 }
  have hid2_act : id2 ∈ allActiveSgIds st2 ++ (none : Option ℕ).toList :=
    (hp.hinv.hdom id2).mpr (by rw [hsg2]; rfl)
  have hid2_lt : id2 < 2 ^ w :=
    lt_trans (hp.hinv.hact_lt id2 hid2_act) hp.hinv.hnext_bd
  have hs2_lt : s2.val < 2 ^ w := lt_trans s2.isLt Nat.lt_two_pow_self
  have hrel := relocateChainMem_spec (mem := st2.mem) (initVal := st2.initVal)
    (useVer := true) (sgId := id2) (slot := s2.val) hnew_ne_B hnew_ne_Bu hB_ne_Bu
  have hmem3_bd : ∀ a, mem3 a < 2 ^ w := fun a => by
    dsimp only [mem3]
    by_cases ha : a = i
    · rw [ha, Function.update_self]; exact hx
    · rw [Function.update_of_ne ha]
      have hNbd := hp.hN_bd; rw [dynBlockLayout_b] at hNbd
      exact relocateChainMem_bd hp.hinv.hmem_bd (by have := hp.hBf_lt; have := hp.ht_lt; omega)
        (by omega) hp.hinit_bd (fun _ => ⟨hid2_lt, hs2_lt⟩) a
  have hmem3_other : ∀ a, a / dynBlockLayout.b ≠ B → a / dynBlockLayout.b ≠ B_new →
      a / dynBlockLayout.b ≠ B_u → mem3 a = st2.mem a := fun a h1 h2 h3 => by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => h1 (by rw [heq]))]
    exact hrel.2.2.2.2.2 a h1 h2 h3
  have hmem3_ptr_new : mem3 (dynBlockLayout.ptrAddr B_new) = B_u := by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => hnew_ne_B (by rw [← ptrAddr_div B_new, heq]))]
    exact hrel.1
  have hmem3_ptr_u : mem3 (dynBlockLayout.ptrAddr B_u) = B_new := by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => hB_ne_Bu.symm (by rw [← ptrAddr_div B_u, heq]))]
    exact hrel.2.1
  have hmem3_sg_new : mem3 (dynSgIdAddr B_new) = id2 := by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => hnew_ne_B (by rw [← dynSgIdAddr_div B_new, heq]))]
    exact (hrel.2.2.1 rfl).1
  have hmem3_sl_new : mem3 (dynSlotAddr B_new) = s2.val := by
    dsimp only [mem3]
    rw [Function.update_of_ne (fun heq => hnew_ne_B (by rw [← dynSlotAddr_div B_new, heq]))]
    exact (hrel.2.2.1 rfl).2
  have hw2_cur := hp.hinv.hwf id2 eCur s2 B_u hsg2 hv2
  have hbv10_disj : ∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = true →
      Bu' ≠ B_u ∧ st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B ∧
      st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B_new := fun Bu' h1 h2 h3 =>
    ⟨fun heq => by
        subst heq
        have hf := ((hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.1 (by have := hp.hbv_win.1; omega) h2).2
        rw [h3] at hf; simp at hf,
      fun heq => hw2_cur.2.2.2.1 Bu' h1 h2 h3 (heq.trans hpart2.symm),
      hp.hBf_nbv10 Bu' h1 h2 h3⟩
  have hsg_other : ∀ id' e' (s' : Fin w) Bu', st2.sgMap id' = some e' → e'.idx.vals s' = some Bu' →
      ¬(id' = id2 ∧ s' = s2) →
      e'.partner s' ≠ B ∧ e'.partner s' ≠ B_new ∧
      (isChainLive st2 e'.ver Bu' = true → Bu' ≠ B ∧ Bu' ≠ B_new ∧ Bu' ≠ B_u) := by
    intro id' e' s' Bu' hsg' hv' hne'
    have hw' := hp.hinv.hwf id' e' s' Bu' hsg' hv'
    refine ⟨fun heq => hne' (hw2_cur.2.2.2.2.1 id' e' s' Bu' hsg' hv' (heq.trans hpart2.symm)),
      fun heq => by
        have hsome := (sgStore_lookupSgWritten_some_iff hp.hinv B_new id' s' e' Bu').mpr
          ⟨hsg', hv', heq⟩
        rw [hp.hBf_nsg] at hsome; simp at hsome,
      fun hl' => by
        have h1 := (hw'.2.2.2.2.2 hl').1
        exact ⟨by omega, by have := hp.hBf_lt; omega, fun heq => by
          subst heq
          exact hne' ((hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.2 id' e' s' hsg' hv' hl')⟩⟩
  have hbv10_wf3 :
      (∀ Bu, st3.threshold ≤ Bu → Bu < st3.bvEnd → st3.bv10.testBit (Bu - st3.bvBase) = true →
        st3.bv01.testBit (Bu - st3.bvBase) = false ∧
        let Bw := st3.mem (dynBlockLayout.ptrAddr Bu)
        Bw < st3.threshold ∧ st3.mem (dynBlockLayout.ptrAddr Bw) = Bu) ∧
      (∀ B₁ B₂, st3.threshold ≤ B₁ → B₁ < st3.bvEnd → st3.bv10.testBit (B₁ - st3.bvBase) = true →
        st3.threshold ≤ B₂ → B₂ < st3.bvEnd → st3.bv10.testBit (B₂ - st3.bvBase) = true →
        st3.mem (dynBlockLayout.ptrAddr B₁) = st3.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · dsimp only [st3] at h1 h2 h3 ⊢
      obtain ⟨h01, hlt, hbk⟩ := hp.hbv10_wf.1 Bu h1 h2 h3
      obtain ⟨hnu, hnB, hnN⟩ := hbv10_disj Bu h1 h2 h3
      have hp1 : mem3 (dynBlockLayout.ptrAddr Bu) = st2.mem (dynBlockLayout.ptrAddr Bu) :=
        hmem3_other _ (by rw [ptrAddr_div]; omega)
          (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hnu)
      have hp2 : mem3 (dynBlockLayout.ptrAddr (st2.mem (dynBlockLayout.ptrAddr Bu))) = Bu := by
        rw [hmem3_other _ (by rw [ptrAddr_div]; exact hnB)
          (by rw [ptrAddr_div]; exact hnN) (by rw [ptrAddr_div]; omega)]
        exact hbk
      exact ⟨h01, by rw [hp1]; exact hlt, by rw [hp1]; exact hp2⟩
    · dsimp only [st3] at h1 h2 h3 h4 h5 h6 heq
      rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B₁ h1 h2 h3).1),
          hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B₂ h4 h5 h6).1)] at heq
      exact hp.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have hsgMap_cases : ∀ id' e', sgMap2 id' = some e' →
      (id' = id2 ∧ e' = eNew) ∨ (id' ≠ id2 ∧ st2.sgMap id' = some e') := by
    intro id' e' hsg'
    dsimp only [sgMap2] at hsg'
    by_cases hid : id' = id2
    · subst hid; rw [Function.update_self] at hsg'; cases hsg'; exact Or.inl ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hid] at hsg'; exact Or.inr ⟨hid, hsg'⟩
  have hchain_wf3 :
      ∀ sgId' e' (s' : Fin w) Bu', st3.sgMap sgId' = some e' → e'.idx.vals s' = some Bu' →
        let Bw' := e'.partner s'
        Bw' < st3.threshold ∧ st3.mem (dynSgIdAddr Bw') = sgId' ∧
        st3.mem (dynSlotAddr Bw') = s'.val ∧
        (∀ B_u', st3.threshold ≤ B_u' → B_u' < st3.bvEnd →
          st3.bv10.testBit (B_u' - st3.bvBase) = true →
          st3.mem (dynBlockLayout.ptrAddr B_u') ≠ Bw') ∧
        (∀ sgId'' e'' (s'' : Fin w) B_u', st3.sgMap sgId'' = some e'' →
          e''.idx.vals s'' = some B_u' → e''.partner s'' = Bw' → sgId'' = sgId' ∧ s'' = s') ∧
        (isChainLive st3 e'.ver Bu' = true →
          st3.threshold ≤ Bu' ∧ Bu' < st3.numBlocks ∧
          st3.mem (dynBlockLayout.ptrAddr Bw') = Bu' ∧
          st3.mem (dynBlockLayout.ptrAddr Bu') = Bw' ∧
          (st3.bvBase ≤ Bu' → Bu' < st3.bvEnd →
            st3.bv01.testBit (Bu' - st3.bvBase) = false ∧
            st3.bv10.testBit (Bu' - st3.bvBase) = false) ∧
          (∀ sgId'' e'' (s'' : Fin w), st3.sgMap sgId'' = some e'' →
            e''.idx.vals s'' = some Bu' →
            isChainLive st3 e''.ver Bu' = true → sgId'' = sgId' ∧ s'' = s')) := by
    intro sgId' e' s' Bu' hsg' hv'
    dsimp only [st3] at hsg' ⊢
    by_cases hcur : sgId' = id2 ∧ s' = s2
    · rcases hcur with ⟨hid_c, hs_c⟩
      subst sgId'; subst s'
      dsimp only [sgMap2] at hsg'; rw [Function.update_self] at hsg'
      simp only [Option.some.injEq] at hsg'; subst e'
      rw [heNew_idx, hv2] at hv'; simp only [Option.some.injEq] at hv'; subst Bu'
      have hp_eq : eNew.partner s2 = B_new := by rw [heNew_part]; simp
      rw [hp_eq]
      refine ⟨hp.hBf_lt, hmem3_sg_new, hmem3_sl_new,
        fun B_u' h1 h2 h3 => by
          rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B_u' h1 h2 h3).1)]
          exact (hbv10_disj B_u' h1 h2 h3).2.2,
        fun sgId'' e'' s'' Bu'' hsg'' hv'' hp'' => by
          by_contra hne''
          rcases hsgMap_cases sgId'' e'' hsg'' with ⟨hid'', heq''⟩ | ⟨hneid, hsg2''⟩
          · have hss : s'' ≠ s2 := fun hs => hne'' ⟨hid'', hs⟩
            rw [heq''] at hv'' hp''
            rw [heNew_part] at hp''; simp only [hss, ↓reduceIte] at hp''
            exact (hsg_other id2 eCur s'' Bu'' hsg2 hv'' (fun p => hss p.2)).2.1 hp''
          · exact (hsg_other sgId'' e'' s'' Bu'' hsg2'' hv'' (fun p => hneid p.1)).2.1 hp'',
        fun _ => ⟨hBu_ge2, hBu_lt2, hmem3_ptr_new, hmem3_ptr_u,
          (hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.1,
          fun sgId'' e'' s'' hsg'' hv'' hl'' => by
            rcases hsgMap_cases sgId'' e'' hsg'' with ⟨hid, heq⟩ | ⟨_, hsg2''⟩
            · rw [hid]; rw [heq] at hv'' hl''
              exact (hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.2 id2 eCur s'' hsg2 hv'' hl''
            · exact (hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.2 sgId'' e'' s'' hsg2'' hv'' hl''⟩⟩
    · -- Any other entry `(sgId', s') ≠ (id2, s2)`.
      have hmap_old : ∃ e0, st2.sgMap sgId' = some e0 ∧ e0.idx.vals s' = some Bu' ∧
          e'.ver = e0.ver ∧ e'.partner s' = e0.partner s' := by
        rcases hsgMap_cases sgId' e' hsg' with ⟨hid, heq⟩ | ⟨_, hsg2'⟩
        · have hss : s' ≠ s2 := fun hs => hcur ⟨hid, hs⟩
          rw [hid]; rw [heq] at hv' ⊢
          exact ⟨eCur, hsg2, hv', rfl, by rw [heNew_part]; simp only [hss, ↓reduceIte]⟩
        · exact ⟨e', hsg2', hv', rfl, rfl⟩
      obtain ⟨e0, hsg0, hv0, hver0, hpart0⟩ := hmap_old
      have hw0 := hp.hinv.hwf sgId' e0 s' Bu' hsg0 hv0
      obtain ⟨hnB, hnN, hlive_d⟩ := hsg_other sgId' e0 s' Bu' hsg0 hv0 hcur
      rw [hpart0]
      refine ⟨hw0.1,
        by rw [hmem3_other _ (by rw [dynSgIdAddr_div]; exact hnB)
            (by rw [dynSgIdAddr_div]; exact hnN) (by rw [dynSgIdAddr_div]; omega)]; exact hw0.2.1,
        by rw [hmem3_other _ (by rw [dynSlotAddr_div]; exact hnB)
            (by rw [dynSlotAddr_div]; exact hnN) (by rw [dynSlotAddr_div]; omega)]
           exact hw0.2.2.1,
        fun B_u' h1 h2 h3 => by
          rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B_u' h1 h2 h3).1)]
          exact hw0.2.2.2.1 B_u' h1 h2 h3,
        fun sgId'' e'' s'' Bu'' hsg'' hv'' hp'' => by
          rcases hsgMap_cases sgId'' e'' hsg'' with ⟨hid'', heq''⟩ | ⟨_, hsg2''⟩
          · rw [hid'']; rw [heq''] at hv'' hp''
            by_cases hs'' : s'' = s2
            · subst hs''; rw [heNew_part] at hp''; simp only [↓reduceIte] at hp''
              exact absurd hp''.symm hnN
            · rw [heNew_part] at hp''; simp only [hs'', ↓reduceIte] at hp''
              exact hw0.2.2.2.2.1 id2 eCur s'' Bu'' hsg2 hv'' hp''
          · exact hw0.2.2.2.2.1 sgId'' e'' s'' Bu'' hsg2'' hv'' hp'',
        fun hl => ?_⟩
      have hl0 : isChainLive st2 e0.ver Bu' = true := by
        simp only [isChainLive_eq] at hl ⊢; rw [← hver0]; exact hl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hl0
      obtain ⟨hnuB, hnuN, hnuU⟩ := hlive_d hl0
      exact ⟨h1, h2,
        by rw [hmem3_other _ (by rw [ptrAddr_div]; exact hnB)
            (by rw [ptrAddr_div]; exact hnN) (by rw [ptrAddr_div]; omega)]; exact h3,
        by rw [hmem3_other _ (by rw [ptrAddr_div]; exact hnuB)
            (by rw [ptrAddr_div]; exact hnuN) (by rw [ptrAddr_div]; exact hnuU)]; exact h4,
        h5, fun sgId'' e'' s'' hsg'' hv'' hl'' => by
          rcases hsgMap_cases sgId'' e'' hsg'' with ⟨hid, heq⟩ | ⟨_, hsg2''⟩
          · rw [hid]; rw [heq] at hv'' hl''; exact h6 id2 eCur s'' hsg2 hv'' hl''
          · exact h6 sgId'' e'' s'' hsg2'' hv'' hl''⟩
  have hcur_ch3 : curChains st3 = curChains st2 := by
    simp only [curChains_eq]; dsimp only [st3]
    rw [sgListChains_update_same_size st2.sgMap id2 eCur eNew hsg2 heNew_sz]
    cases hls : st2.latestSg with
    | none => rfl
    | some lid =>
      dsimp only; dsimp only [sgMap2]
      by_cases hli : lid = id2
      · subst hli; rw [Function.update_self, hsg2]; dsimp only; rw [heNew_sz]
      · rw [Function.update_of_ne hli]
  have hold_ch3 : oldChains st3 = oldChains st2 := by
    simp only [oldChains_eq]; dsimp only [st3]
    refine Finset.sum_congr rfl fun v _ =>
      sgListChains_update_same_size st2.sgMap id2 eCur eNew hsg2 heNew_sz _
  have hinv3 : SgStoreInv w st3 st3.numBlocks none 0 :=
    { huc := hp.hinv.huc, hfull := hp.hinv.hfull, ht_le := hp.hinv.ht_le, hw13 := hp.hinv.hw13,
      hmax_bd := hp.hinv.hmax_bd, hmem_bd := hmem3_bd, hbv_base := hp.hinv.hbv_base,
      hbv_end := hp.hinv.hbv_end, hvd := hp.hinv.hvd, hnd_all := hp.hinv.hnd_all,
      hdom := fun id => by
        have hdom2 := hp.hinv.hdom id
        change (id ∈ allActiveSgIds st2 ++ (none : Option ℕ).toList ↔ (sgMap2 id).isSome)
        rw [hdom2]; dsimp only [sgMap2]
        by_cases hid : id = id2
        · subst hid; rw [Function.update_self, hsg2]; rfl
        · rw [Function.update_of_ne hid],
      hfree_nd := hp.hinv.hfree_nd, hfree_disj := hp.hinv.hfree_disj,
      hact_lt := hp.hinv.hact_lt, hnext_eq := hp.hinv.hnext_eq, hnext_bd := hp.hinv.hnext_bd,
      hver_hi := hp.hinv.hver_hi, hcnt_hi := hp.hinv.hcnt_hi,
      hver_sgs := fun v hv => by
        obtain ⟨hcnt, hmem⟩ := hp.hinv.hver_sgs v hv
        refine ⟨by rw [sgListChains_update_same_size st2.sgMap id2 eCur eNew hsg2 heNew_sz]
                   exact hcnt, fun id hid => ?_⟩
        obtain ⟨e0, hsg0, hinv0, hver0, hpos0⟩ := hmem id hid
        dsimp only [st3, sgMap2]
        by_cases hEq : id = id2
        · subst hEq; rw [Function.update_self]; rw [hsg2] at hsg0; cases hsg0
          exact ⟨eNew, rfl, SubgroupEntry.updatePartner_inv hinv0 s2 B_new, hver0, hpos0⟩
        · rw [Function.update_of_ne hEq]; exact ⟨e0, hsg0, hinv0, hver0, hpos0⟩,
      hcur_cnt := by dsimp only [st3]; rw [hcur_ch3]; exact hp.hinv.hcur_cnt,
      hcur_full := fun id hid => by
        obtain ⟨e0, hsg0, hinv0, hver0, hsz0⟩ := hp.hinv.hcur_full id hid
        dsimp only [st3, sgMap2]
        by_cases hEq : id = id2
        · subst hEq; rw [Function.update_self]; rw [hsg2] at hsg0; cases hsg0
          exact ⟨eNew, rfl, SubgroupEntry.updatePartner_inv hinv0 s2 B_new, hver0, hsz0⟩
        · rw [Function.update_of_ne hEq]; exact ⟨e0, hsg0, hinv0, hver0, hsz0⟩,
      hlatest := fun lid hlid => by
        obtain ⟨e0, hsg0, hinv0, hver0, hpos0, hlt0⟩ := hp.hinv.hlatest lid hlid
        dsimp only [st3, sgMap2]
        by_cases hEq : lid = id2
        · subst hEq; rw [Function.update_self]; rw [hsg2] at hsg0; cases hsg0
          exact ⟨eNew, rfl, SubgroupEntry.updatePartner_inv hinv0 s2 B_new, hver0, hpos0, hlt0⟩
        · rw [Function.update_of_ne hEq]; exact ⟨e0, hsg0, hinv0, hver0, hpos0, hlt0⟩,
      hextra := fun _ h => by simp at h, hwf := hchain_wf3 }
  have his10_B3 : isBv10Written st3 B = false := by
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_false_iff_not]
    rintro ⟨_, h2, _, h4, h5, h6⟩
    obtain ⟨hnu, hnB, _⟩ := hbv10_disj _ h2 h4 h5
    rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
      (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hnu)] at h6
    exact hnB h6
  have his10_new3 : isBv10Written st3 B_new = false := by
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_false_iff_not]
    rintro ⟨_, h2, _, h4, h5, h6⟩
    obtain ⟨hnu, _, hnN⟩ := hbv10_disj _ h2 h4 h5
    rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
      (by rw [ptrAddr_div]; have := hp.hBf_lt; omega) (by rw [ptrAddr_div]; exact hnu)] at h6
    exact hnN h6
  have his10_other3 : ∀ B', B' ≠ B → B' ≠ B_new → isBv10Written st3 B' = isBv10Written st2 B' := by
    intro B' h1 h2
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_decide]
    by_cases hlt : B' < st2.threshold
    · have hpB' : mem3 (dynBlockLayout.ptrAddr B') = st2.mem (dynBlockLayout.ptrAddr B') :=
        hmem3_other _ (by rw [ptrAddr_div]; exact h1) (by rw [ptrAddr_div]; exact h2)
          (by rw [ptrAddr_div]; omega)
      rw [hpB']
      constructor
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
          (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
          (by rw [ptrAddr_div]; exact (hbv10_disj _ hb hd he).1)] at hf
        exact ⟨ha, hb, hc, hd, he, hf⟩
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        exact ⟨ha, hb, hc, hd, he, by
          rw [hmem3_other _ (by rw [ptrAddr_div]; omega)
            (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj _ hb hd he).1)]
          exact hf⟩
    · exact ⟨fun p => absurd p.1 hlt, fun p => absurd p.1 hlt⟩
  have hlw_B3 : lookupSgWritten st3 B = none :=
    (sgStore_lookupSgWritten_none_iff hinv3 B).mpr fun id' e' s' Bu' hsg' hv' hp' => by
      rcases hsgMap_cases id' e' hsg' with ⟨hid, heq⟩ | ⟨hneid, hsg2'⟩
      · rw [heq] at hv' hp'
        by_cases hs' : s' = s2
        · subst hs'; rw [heNew_part] at hp'; simp only [↓reduceIte] at hp'; exact hnew_ne_B hp'
        · rw [heNew_part] at hp'; simp only [hs', ↓reduceIte] at hp'
          exact (hsg_other id2 eCur s' Bu' hsg2 hv' (fun p => hs' p.2)).1 hp'
      · exact (hsg_other id' e' s' Bu' hsg2' hv' (fun p => hneid p.1)).1 hp'
  have hlw_new3 : lookupSgWritten st3 B_new = some (id2, s2, eNew, B_u) :=
    (sgStore_lookupSgWritten_some_iff hinv3 B_new id2 s2 eNew B_u).mpr
      ⟨by dsimp only [st3, sgMap2]; rw [Function.update_self], hv2, by rw [heNew_part]; simp⟩
  have hlu_u3 : lookupSgUnwritten st3 B_u = some (id2, s2, eNew, B_new) :=
    (sgStore_lookupSgUnwritten_some_iff hinv3 B_u id2 s2 eNew B_new).mpr
      ⟨hBu_lt2, by dsimp only [st3, sgMap2]; rw [Function.update_self], hv2,
        by rw [heNew_part]; simp, hlive2⟩
  have hread3 : ∀ j < st3.numBlocks * dynBlockLayout.b,
      (dynBlockRead st3 j).1 = Function.update mb.val i x j := by
    intro j hj
    by_cases hBjB : j / dynBlockLayout.b = B
    · rw [chainRead_lt_plain st3 hp.hfull (by rw [hBjB]; exact hB_lt2)
        (by rw [hBjB]; exact his10_B3) (by rw [hBjB]; exact hlw_B3)]
      dsimp only [st3, mem3]
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        rw [show mem2 j = st2.initVal from hrel.2.2.2.1 j hBjB]
        have hrA := hA.hread j (by rw [← hp.hN]; exact hj)
        rw [chainRead_lt_sg stA hA.hfull (by rw [hBjB]; exact hBt)
          (by rw [hBjB]; exact h10fA) (by rw [hBjB]; exact hlwA)] at hrA
        rw [← hrA, hp.hinit]
    · have hji : j ≠ i := fun heq => hBjB (by rw [heq])
      rw [Function.update_of_ne hji]
      by_cases hBjN : j / dynBlockLayout.b = B_new
      · rw [chainRead_lt_sg st3 hp.hfull (by rw [hBjN]; exact hp.hBf_lt)
          (by rw [hBjN]; exact his10_new3) (by rw [hBjN]; exact hlw_new3)]
        exact (hp.hBf_initVal rfl j hj hBjN).symm
      · have hr2 := hp.hread j hj (Or.inr hBjN)
        rw [← hr2]
        by_cases hlt : j / dynBlockLayout.b < st2.threshold
        · cases h10 : isBv10Written st2 (j / dynBlockLayout.b) with
          | true =>
            rw [chainRead_lt_bv10 st3 hp.hfull hlt (by rw [his10_other3 _ hBjB hBjN]; exact h10),
              chainRead_lt_bv10 st2 hp.hfull hlt h10]
          | false =>
            cases hlw : lookupSgWritten st2 (j / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id', s', e', Bu'⟩
              obtain ⟨hsg', hv', hp'⟩ :=
                (sgStore_lookupSgWritten_some_iff hp.hinv _ id' s' e' Bu').mp hlw
              have hne_c : ¬(id' = id2 ∧ s' = s2) := by
                rintro ⟨rfl, rfl⟩; rw [hsg2] at hsg'; cases hsg'
                rw [hpart2] at hp'; exact hBjB hp'.symm
              have hlw3 : ∃ e3, lookupSgWritten st3 (j / dynBlockLayout.b) =
                  some (id', s', e3, Bu') := by
                by_cases hid : id' = id2
                · subst id'; rw [hsg2] at hsg'; cases hsg'
                  refine ⟨eNew, (sgStore_lookupSgWritten_some_iff hinv3 _ id2 s' eNew Bu').mpr
                    ⟨by dsimp only [st3, sgMap2]; rw [Function.update_self], hv', ?_⟩⟩
                  rw [heNew_part]
                  simp only [show s' ≠ s2 from fun hs => hne_c ⟨rfl, hs⟩, ↓reduceIte]; exact hp'
                · exact ⟨e', (sgStore_lookupSgWritten_some_iff hinv3 _ id' s' e' Bu').mpr
                    ⟨by dsimp only [st3, sgMap2]; rw [Function.update_of_ne hid]; exact hsg',
                      hv', hp'⟩⟩
              obtain ⟨e3, hlw3'⟩ := hlw3
              rw [chainRead_lt_sg st3 hp.hfull hlt (by rw [his10_other3 _ hBjB hBjN]; exact h10)
                  hlw3',
                chainRead_lt_sg st2 hp.hfull hlt h10 hlw]
            | none =>
              have hlw3 : lookupSgWritten st3 (j / dynBlockLayout.b) = none :=
                (sgStore_lookupSgWritten_none_iff hinv3 _).mpr fun id' e' s' Bu' hsg' hv' hp' => by
                  rcases hsgMap_cases id' e' hsg' with ⟨hid, heq⟩ | ⟨_, hsg2'⟩
                  · rw [heq] at hv' hp'
                    by_cases hs' : s' = s2
                    · subst hs'; rw [heNew_part] at hp'; simp only [↓reduceIte] at hp'
                      exact hBjN hp'.symm
                    · rw [heNew_part] at hp'; simp only [hs', ↓reduceIte] at hp'
                      exact (sgStore_lookupSgWritten_none_iff hp.hinv _).mp hlw
                        id2 eCur s' Bu' hsg2 hv' hp'
                  · exact (sgStore_lookupSgWritten_none_iff hp.hinv _).mp hlw
                      id' e' s' Bu' hsg2' hv' hp'
              rw [chainRead_lt_plain st3 hp.hfull hlt (by rw [his10_other3 _ hBjB hBjN]; exact h10)
                  hlw3,
                chainRead_lt_plain st2 hp.hfull hlt h10 hlw]
              exact hmem3_other j hBjB hBjN (by omega)
        · have hge : st2.threshold ≤ j / dynBlockLayout.b := by omega
          by_cases hBjU : j / dynBlockLayout.b = B_u
          · have hn01 : ¬(st2.bvBase ≤ B_u ∧ B_u < st2.bvEnd ∧
                st2.bv01.testBit (B_u - st2.bvBase) = true) := fun p => by
              have hf := ((hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.1 p.1 p.2.1).1
              rw [hf] at p; simp at p
            have hn10 : ¬(st2.bvBase ≤ B_u ∧ B_u < st2.bvEnd ∧
                st2.bv10.testBit (B_u - st2.bvBase) = true) := fun p => by
              have hf := ((hw2_cur.2.2.2.2.2 hlive2).2.2.2.2.1 p.1 p.2.1).2
              rw [hf] at p; simp at p
            rw [chainRead_ge_sg st3 hp.hfull hge (by rw [hBjU]; exact hn01)
                (by rw [hBjU]; exact hn10) (by rw [hBjU]; exact hlu_u3),
              chainRead_ge_sg st2 hp.hfull hge (by rw [hBjU]; exact hn01)
                (by rw [hBjU]; exact hn10) (by rw [hBjU]; exact hlu2)]
            rw [hBjU]; dsimp only [st3, mem3]
            have hdiv := chainedDataAddr_div_mem (r := j % dynBlockLayout.b) hnew_ne_Bu
              (Nat.mod_lt j (by decide))
            rw [Function.update_of_ne (fun heq => by
              rcases hdiv with hd | hd <;> rw [heq] at hd <;> omega)]
            exact hrel.2.2.2.2.1 (j % dynBlockLayout.b) (Nat.mod_lt j (by decide))
          · by_cases h01 : st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
                st2.bv01.testBit (j / dynBlockLayout.b - st2.bvBase) = true
            · rw [chainRead_ge_bv01 st3 hp.hfull hge h01.1 h01.2.1 h01.2.2,
                chainRead_ge_bv01 st2 hp.hfull hge h01.1 h01.2.1 h01.2.2]
              exact hmem3_other j hBjB hBjN hBjU
            · by_cases h10 : st2.bvBase ≤ j / dynBlockLayout.b ∧
                  j / dynBlockLayout.b < st2.bvEnd ∧
                  st2.bv10.testBit (j / dynBlockLayout.b - st2.bvBase) = true
              · have h01f := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).1
                rw [chainRead_ge_bv10 st3 hp.hfull hge h10.1 h10.2.1 h01f h10.2.2,
                  chainRead_ge_bv10 st2 hp.hfull hge h10.1 h10.2.1 h01f h10.2.2]
                obtain ⟨_, hnB, hnN⟩ := hbv10_disj _ hge h10.2.1 h10.2.2
                have hltw := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
                dsimp only [st3]
                rw [hmem3_other (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                  (by rw [ptrAddr_div]; exact hBjB) (by rw [ptrAddr_div]; exact hBjN)
                  (by rw [ptrAddr_div]; exact hBjU)]
                have hdiv := chainedDataAddr_div_mem
                  (B_w := st2.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
                  (B_u := j / dynBlockLayout.b) (r := j % dynBlockLayout.b)
                  (by omega) (Nat.mod_lt j (by decide))
                exact hmem3_other _
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hnB; exact hBjB])
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hnN; exact hBjN])
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [omega; exact hBjU])
              · cases hlu : lookupSgUnwritten st2 (j / dynBlockLayout.b) with
                | none =>
                  have hBjN' : j / dynBlockLayout.b < st3.numBlocks :=
                    (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
                  have hlu3 : lookupSgUnwritten st3 (j / dynBlockLayout.b) = none :=
                    (sgStore_lookupSgUnwritten_none_iff hinv3 hBjN').mpr
                      fun id' e' s' hsg' hv' => by
                      rcases hsgMap_cases id' e' hsg' with ⟨_, heq⟩ | ⟨_, hsg2'⟩
                      · rw [heq] at hv' ⊢
                        exact (sgStore_lookupSgUnwritten_none_iff hp.hinv hBjN').mp hlu
                          id2 eCur s' hsg2 hv'
                      · exact (sgStore_lookupSgUnwritten_none_iff hp.hinv hBjN').mp hlu
                          id' e' s' hsg2' hv'
                  rw [chainRead_ge_00 st3 hp.hfull hge h01 h10 hlu3,
                    chainRead_ge_00 st2 hp.hfull hge h01 h10 hlu]
                | some val =>
                  rcases val with ⟨id', s', e', Bw'⟩
                  obtain ⟨hN', hsg', hv', hp', hl'⟩ :=
                    (sgStore_lookupSgUnwritten_some_iff hp.hinv _ id' s' e' Bw').mp hlu
                  have hne_c : ¬(id' = id2 ∧ s' = s2) := by
                    rintro ⟨rfl, rfl⟩; rw [hsg2] at hsg'; cases hsg'
                    rw [hv2] at hv'; cases hv'; exact hBjU rfl
                  obtain ⟨hnB, hnN, _⟩ := hsg_other id' e' s' _ hsg' hv' hne_c
                  have hltw := (hp.hinv.hwf id' e' s' _ hsg' hv').1
                  have hlu3 : ∃ e3, lookupSgUnwritten st3 (j / dynBlockLayout.b) =
                      some (id', s', e3, Bw') := by
                    by_cases hid : id' = id2
                    · subst id'; rw [hsg2] at hsg'; cases hsg'
                      refine ⟨eNew, (sgStore_lookupSgUnwritten_some_iff hinv3 _ id2 s' eNew Bw').mpr
                        ⟨hN', by dsimp only [st3, sgMap2]; rw [Function.update_self], hv', ?_, hl'⟩⟩
                      rw [heNew_part]
                      simp only [show s' ≠ s2 from fun hs => hne_c ⟨rfl, hs⟩, ↓reduceIte]; exact hp'
                    · exact ⟨e', (sgStore_lookupSgUnwritten_some_iff hinv3 _ id' s' e' Bw').mpr
                        ⟨hN', by dsimp only [st3, sgMap2]; rw [Function.update_of_ne hid]
                                 exact hsg', hv', hp', hl'⟩⟩
                  obtain ⟨e3, hlu3'⟩ := hlu3
                  rw [chainRead_ge_sg st3 hp.hfull hge h01 h10 hlu3',
                    chainRead_ge_sg st2 hp.hfull hge h01 h10 hlu]
                  have hdiv := chainedDataAddr_div_mem (B_w := Bw') (B_u := j / dynBlockLayout.b)
                    (r := j % dynBlockLayout.b) (by rw [← hp']; omega) (Nat.mod_lt j (by decide))
                  exact hmem3_other _
                    (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hp' ▸ hnB; exact hBjB])
                    (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hp' ▸ hnN; exact hBjN])
                    (by rcases hdiv with hd | hd <;> rw [hd] <;> [rw [← hp']; skip] <;> omega)
  have hod3 : oldDrainQ st3 = oldDrainQ st2 := by
    have hsub : oldSubgroups st3 = oldSubgroups st2 := rfl
    simp only [oldDrainQ_eq, hsub, headOldSize_eq]; dsimp only [st3]
    cases hfv : firstNonEmptyVer st2.verSgs 0 st2.vCur with
    | none => rfl
    | some u =>
      dsimp only
      cases hul : st2.verSgs u with
      | nil => rfl
      | cons hd _ =>
        dsimp only; dsimp only [sgMap2]
        by_cases hhd : hd = id2
        · subst hhd; rw [Function.update_self, hsg2]; dsimp only; rw [heNew_sz]
        · rw [Function.update_of_ne hhd]
  have hpot3 : dynBlockPot w st3 = dynBlockPot w st2 := by
    have hmiss3 : sgMissingSlots st3 = sgMissingSlots st2 := by
      simp only [sgMissingSlots_eq]; dsimp only [st3]
      rw [sgListMissing_update_same_size st2.sgMap id2 eCur eNew hsg2 heNew_sz]
      congr 1; refine Finset.sum_congr rfl fun v _ =>
        sgListMissing_update_same_size st2.sgMap id2 eCur eNew hsg2 heNew_sz _
    have hgold3 : sgGoldNum st3 = sgGoldNum st2 := by
      simp only [sgGoldNum_eq]; rw [hcur_ch3]; dsimp only [st3]
      congr 1; refine Finset.sum_congr rfl fun v _ => by
        rw [sgListChains_update_same_size st2.sgMap id2 eCur eNew hsg2 heNew_sz]
    simp only [dynBlockPot_eq, sgTotalChains_eq]
    rw [hold_ch3, hcur_ch3, hmiss3, hgold3]; rfl
  exact ⟨chainCoreRep_of_sgStoreInv hinv3 (hp.hN.trans hA.hN) (hp.hinit.trans hA.hinit)
    hp.hinit_bd hp.ht_lt hread3 hp.hbv_win hp.hbv01_birth hbv10_wf3 hp.hchain_ver,
    rfl, hod3, hcur_ch3, hpot3⟩

end Papers.arxiv_1803_09675
