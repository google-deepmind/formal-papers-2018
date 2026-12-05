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

public import Papers.arxiv_1803_09675.DynamicBlockWriteAux
import Mathlib.Tactic.Linarith

/-!
# Write Correctness and Amortized Potential Bound for `DynBlockState`

This module proves chain creation on `00` block writes, full correctness and the `O(1)` amortized
potential bound for `dynBlockWriteChain`, and the unified `dynBlockExecStep_write_spec`.

## Main results

* `dynBlockWriteChain_spec`: preserves `DynBlockRep` under `dynBlockWriteChain` with amortized
  bound `400 + dynBlockPot w st' ≤ 3100 + dynBlockPot w st`.
* `dynBlockExecStep_write_spec`: unified `write(i, x)` specification across Modes 1, 2, and 3.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 4: New Chain Creation (`bv10` and `S`) on `00` Block Write -/

/-- Create a new `bv10` chain `(B_new, B)` for `00` block `B = i / b ∈ [bvBase, bvEnd)`. -/
private theorem createBv10Chain_core {w : ℕ} {mb : DynBlockModel} {stA st2 : DynBlockState w}
    {i x B_new : ℕ} (hA : ChainCoreRep w mb stA)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hBgeA : stA.threshold ≤ i / dynBlockLayout.b)
    (h01fA : ¬(stA.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < stA.bvEnd ∧
      stA.bv01.testBit (i / dynBlockLayout.b - stA.bvBase) = true))
    (h10fA : ¬(stA.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < stA.bvEnd ∧
      stA.bv10.testBit (i / dynBlockLayout.b - stA.bvBase) = true))
    (hluA : lookupSgUnwritten stA (i / dynBlockLayout.b) = none)
    (hp : AcquireFreshPost w mb stA (i / dynBlockLayout.b) st2 B_new false)
    (hwin : st2.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st2.bvEnd) :
    let B := i / dynBlockLayout.b
    let mem2 := createChainMem st2.mem B_new B st2.initVal (i % dynBlockLayout.b) x false 0 0
    let st3 : DynBlockState w :=
      { st2 with mem := mem2, bv10 := st2.bv10 ||| (1 <<< (B - st2.bvBase)) }
    ChainCoreRep w (dynBlockStep mb (.write i x)).1 st3 ∧
    dynFreeBlocks st3 = dynFreeBlocks st2 ∧
    oldDrainQ st3 = oldDrainQ st2 ∧
    curChains st3 = curChains st2 ∧
    dynBlockPot w st3 = dynBlockPot w st2 + 40 := by
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set B := i / dynBlockLayout.b
  set off := i % dynBlockLayout.b
  have hoff : off < dynBlockLayout.b := Nat.mod_lt i (by decide)
  obtain ⟨hBge2, hnew_ne_B⟩ := hp.hhit_false rfl
  have ⟨h01f2, h10_iff2⟩ := hp.hbv_target_false rfl hwin.1 hwin.2
  have h10f2 : st2.bv10.testBit (B - st2.bvBase) = false := by
    cases hb : st2.bv10.testBit (B - st2.bvBase) with
    | false => rfl
    | true => exact absurd (h10_iff2.mp hb) h10fA
  have hlu2 : lookupSgUnwritten st2 B = none := (hp.hsg_target_miss rfl).1 hluA
  set mem2 := createChainMem st2.mem B_new B st2.initVal off x false 0 0
  set st3 : DynBlockState w :=
    { st2 with mem := mem2, bv10 := st2.bv10 ||| (1 <<< (B - st2.bvBase)) }
  have hcr : mem2 (dynBlockLayout.ptrAddr B_new) = B ∧
      mem2 (dynBlockLayout.ptrAddr B) = B_new ∧
      (false = true → mem2 (dynSgIdAddr B_new) = 0 ∧ mem2 (dynSlotAddr B_new) = 0) ∧
      (∀ r < dynBlockLayout.b, mem2 (dynBlockLayout.chainedDataAddr B_new B r) =
        if r = off then x else st2.initVal) ∧
      (∀ a, a / dynBlockLayout.b ≠ B_new → a / dynBlockLayout.b ≠ B → mem2 a = st2.mem a) :=
    createChainMem_spec (mem := st2.mem) (initVal := st2.initVal) (off := off)
      (x := x) (useVer := false) (sgId := 0) (slot := 0) hnew_ne_B hoff
  have hmem2_bd : ∀ a, mem2 a < 2 ^ w := by
    have hNbd := hp.hN_bd; rw [dynBlockLayout_b] at hNbd
    exact createChainMem_bd hp.hinv.hmem_bd (by have := hp.hBf_lt; have := hp.ht_lt; omega)
      (by have := hp.hbv_win.2.2.1; omega) hp.hinit_bd hx (fun hf => by simp at hf)
  have hbit_iff : ∀ Bu', st2.bvBase ≤ Bu' →
      (st3.bv10.testBit (Bu' - st2.bvBase) = true ↔
        Bu' = B ∨ st2.bv10.testBit (Bu' - st2.bvBase) = true) := fun Bu' hge => by
    dsimp only [st3]; rw [testBit_or_one_shiftLeft]
    by_cases hEq : Bu' = B
    · subst hEq; simp
    · have hne : Bu' - st2.bvBase ≠ B - st2.bvBase := by omega
      simp [hne, hEq]
  have hbv_win3 : st3.bvBase ≤ st3.threshold ∧ st3.bvBase ≤ st3.bvEnd ∧
      st3.bvEnd ≤ st3.numBlocks ∧ st3.bvEnd - st3.bvBase ≤ 64 * w ∧
      (∀ k, st3.bvEnd - st3.bvBase ≤ k →
        st3.bv01.testBit k = false ∧ st3.bv10.testBit k = false) := by
    obtain ⟨w1, w2, w3, w4, w5⟩ := hp.hbv_win
    refine ⟨w1, w2, w3, w4, fun k hk => ?_⟩
    dsimp only [st3] at hk ⊢
    rw [testBit_or_one_shiftLeft]
    have hne : k ≠ B - st2.bvBase := by omega
    simp [(w5 k hk).1, (w5 k hk).2, hne]
  have hbv10_wf3 :
      (∀ Bu, st3.threshold ≤ Bu → Bu < st3.bvEnd → st3.bv10.testBit (Bu - st3.bvBase) = true →
        st3.bv01.testBit (Bu - st3.bvBase) = false ∧
        let Bw := st3.mem (dynBlockLayout.ptrAddr Bu)
        Bw < st3.threshold ∧ st3.mem (dynBlockLayout.ptrAddr Bw) = Bu) ∧
      (∀ B₁ B₂, st3.threshold ≤ B₁ → B₁ < st3.bvEnd → st3.bv10.testBit (B₁ - st3.bvBase) = true →
        st3.threshold ≤ B₂ → B₂ < st3.bvEnd → st3.bv10.testBit (B₂ - st3.bvBase) = true →
        st3.mem (dynBlockLayout.ptrAddr B₁) = st3.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · dsimp only [st3] at h1 h2 ⊢
      have hge := hp.hbv_win.1
      rw [hbit_iff Bu (by omega)] at h3
      rcases h3 with rfl | h3
      · rw [hcr.2.1, hcr.1]; exact ⟨h01f2, hp.hBf_lt, rfl⟩
      · have hneB : Bu ≠ B := fun heq => by subst heq; rw [h10f2] at h3; simp at h3
        obtain ⟨h01, hlt, hbk⟩ := hp.hbv10_wf.1 Bu h1 h2 h3
        have hneN := hp.hBf_nbv10 Bu h1 h2 h3
        rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
          (by rw [ptrAddr_div]; exact hneB),
          hcr.2.2.2.2 _ (by rw [ptrAddr_div]; exact hneN) (by rw [ptrAddr_div]; omega)]
        exact ⟨h01, hlt, hbk⟩
    · dsimp only [st3] at h1 h2 h4 h5 heq
      have hge := hp.hbv_win.1
      rw [hbit_iff B₁ (by omega)] at h3; rw [hbit_iff B₂ (by omega)] at h6
      rcases h3 with rfl | h3 <;> rcases h6 with rfl | h6
      · rfl
      · have hneB : B₂ ≠ B := fun h => by subst h; rw [h10f2] at h6; simp at h6
        rw [hcr.2.1, hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
          (by rw [ptrAddr_div]; exact hneB)] at heq
        exact absurd heq.symm (hp.hBf_nbv10 B₂ h4 h5 h6)
      · have hneB : B₁ ≠ B := fun h => by subst h; rw [h10f2] at h3; simp at h3
        rw [hcr.2.1, hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
          (by rw [ptrAddr_div]; exact hneB)] at heq
        exact absurd heq (hp.hBf_nbv10 B₁ h1 h2 h3)
      · have h1B : B₁ ≠ B := fun h => by subst h; rw [h10f2] at h3; simp at h3
        have h2B : B₂ ≠ B := fun h => by subst h; rw [h10f2] at h6; simp at h6
        rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
              (by rw [ptrAddr_div]; exact h1B),
            hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
              (by rw [ptrAddr_div]; exact h2B)] at heq
        exact hp.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have hsg_disj : ∀ id e (s : Fin w) Bu', st2.sgMap id = some e → e.idx.vals s = some Bu' →
      e.partner s ≠ B_new ∧ (isChainLive st2 e.ver Bu' = true → Bu' ≠ B_new ∧ Bu' ≠ B) := by
    intro id e s Bu' hsg hv
    have hw := hp.hinv.hwf id e s Bu' hsg hv
    refine ⟨fun heq => by
        have hsome := (sgStore_lookupSgWritten_some_iff hp.hinv B_new id s e Bu').mpr
          ⟨hsg, hv, heq⟩
        rw [hp.hBf_nsg] at hsome; simp at hsome,
      fun hl => ⟨by have := (hw.2.2.2.2.2 hl).1; have := hp.hBf_lt; omega, fun heq => by
        subst heq
        have hBN : B < st2.numBlocks := lt_of_lt_of_le hwin.2 hp.hbv_win.2.2.1
        have hf := (sgStore_lookupSgUnwritten_none_iff hp.hinv hBN).mp hlu2 id e s hsg hv
        rw [hf] at hl; simp at hl⟩⟩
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
    obtain ⟨hnN, hlive_d⟩ := hsg_disj sgId e s Bu' hsg hv
    refine ⟨hw.1,
      by dsimp only [st3]; rw [hcr.2.2.2.2 _ (by rw [dynSgIdAddr_div]; exact hnN)
           (by rw [dynSgIdAddr_div]; omega)]; exact hw.2.1,
      by dsimp only [st3]; rw [hcr.2.2.2.2 _ (by rw [dynSlotAddr_div]; exact hnN)
           (by rw [dynSlotAddr_div]; omega)]; exact hw.2.2.1,
      fun B_u' h1 h2 h3 => by
        dsimp only [st3] at h1 h2 ⊢
        rw [hbit_iff B_u' (by have := hp.hbv_win.1; omega)] at h3
        rcases h3 with rfl | h3
        · rw [hcr.2.1]; exact hnN.symm
        · have hneB : B_u' ≠ B := fun h => by rw [h, h10f2] at h3; simp at h3
          rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact hneB)]
          exact hw.2.2.2.1 B_u' h1 h2 h3,
      hw.2.2.2.2.1, fun hl => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw.2.2.2.2.2 hl
    obtain ⟨hnuN, hnuB⟩ := hlive_d hl
    refine ⟨h1, h2,
      by dsimp only [st3]; rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; exact hnN)
           (by rw [ptrAddr_div]; omega)]; exact h3,
      by dsimp only [st3]; rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; exact hnuN)
           (by rw [ptrAddr_div]; exact hnuB)]; exact h4,
      fun hb1 hb2 => ⟨(h5 hb1 hb2).1, by
        dsimp only [st3] at hb1 hb2 ⊢; rw [testBit_or_one_shiftLeft]
        have hne : Bu' - st2.bvBase ≠ B - st2.bvBase := by omega
        simp [(h5 hb1 hb2).2, hne]⟩, h6⟩
  have hinv3 : SgStoreInv w st3 st3.numBlocks none 0 :=
    { huc := hp.hinv.huc, hfull := hp.hinv.hfull, ht_le := hp.hinv.ht_le, hw13 := hp.hinv.hw13,
      hmax_bd := hp.hinv.hmax_bd, hmem_bd := hmem2_bd, hbv_base := hp.hinv.hbv_base,
      hbv_end := hp.hinv.hbv_end, hvd := hp.hinv.hvd, hnd_all := hp.hinv.hnd_all,
      hdom := hp.hinv.hdom, hfree_nd := hp.hinv.hfree_nd, hfree_disj := hp.hinv.hfree_disj,
      hact_lt := hp.hinv.hact_lt, hnext_eq := hp.hinv.hnext_eq, hnext_bd := hp.hinv.hnext_bd,
      hver_hi := hp.hinv.hver_hi, hcnt_hi := hp.hinv.hcnt_hi, hver_sgs := hp.hinv.hver_sgs,
      hcur_cnt := hp.hinv.hcur_cnt, hcur_full := hp.hinv.hcur_full, hlatest := hp.hinv.hlatest,
      hextra := hp.hinv.hextra, hwf := hchain_wf3 }
  have his10_new3 : isBv10Written st3 B_new = true := by
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_true_iff, hcr.1, hcr.2.1]
    exact ⟨hp.hBf_lt, hBge2, hwin.1, hwin.2, (hbit_iff B hwin.1).mpr (Or.inl rfl), rfl⟩
  have his10_other3 : ∀ B', B' ≠ B_new → isBv10Written st3 B' = isBv10Written st2 B' := by
    intro B' hneN
    simp only [isBv10Written_eq]; dsimp only [st3]; rw [decide_eq_decide]
    by_cases hlt : B' < st2.threshold
    · have hpB' : mem2 (dynBlockLayout.ptrAddr B') = st2.mem (dynBlockLayout.ptrAddr B') :=
        hcr.2.2.2.2 _ (by rw [ptrAddr_div]; exact hneN) (by rw [ptrAddr_div]; omega)
      rw [hpB']
      constructor
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        rw [hbit_iff _ hc] at he
        rcases he with heq | he
        · rw [heq, hcr.2.1] at hf; exact absurd hf.symm hneN
        · have hneB : st2.mem (dynBlockLayout.ptrAddr B') ≠ B := fun h => by
            rw [h, h10f2] at he; simp at he
          rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact hneB)] at hf
          exact ⟨ha, hb, hc, hd, he, hf⟩
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        have hneB : st2.mem (dynBlockLayout.ptrAddr B') ≠ B := fun h => by
          rw [h, h10f2] at he; simp at he
        exact ⟨ha, hb, hc, hd, (hbit_iff _ hc).mpr (Or.inr he), by
          rw [hcr.2.2.2.2 _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact hneB)]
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
  have hread3 : ∀ j < st3.numBlocks * dynBlockLayout.b,
      (dynBlockRead st3 j).1 = Function.update mb.val i x j := by
    intro j hj
    by_cases hBjB : j / dynBlockLayout.b = B
    · rw [chainRead_ge_bv10 st3 hp.hfull (by rw [hBjB]; exact hBge2)
        (by rw [hBjB]; exact hwin.1) (by rw [hBjB]; exact hwin.2) (by rw [hBjB]; exact h01f2)
        (by rw [hBjB]; exact (hbit_iff B hwin.1).mpr (Or.inl rfl))]
      rw [hBjB]; dsimp only [st3]; rw [hcr.2.1]
      rw [hcr.2.2.2.1 (j % dynBlockLayout.b) (Nat.mod_lt j (by decide))]
      by_cases hji : j = i
      · subst hji; simp [off]
      · have hne_mod : j % dynBlockLayout.b ≠ off := fun hm => hji (by
          have h1 := Nat.div_add_mod j dynBlockLayout.b
          have h2 := Nat.div_add_mod i dynBlockLayout.b
          dsimp only [off, B] at hm hBjB; rw [hBjB, hm] at h1; omega)
        simp only [hne_mod, ↓reduceIte]; rw [Function.update_of_ne hji]
        have hrA := hA.hread j (by rw [← hp.hN]; exact hj)
        rw [chainRead_ge_00 stA hA.hfull (by rw [hBjB]; exact hBgeA) (by rw [hBjB]; exact h01fA)
          (by rw [hBjB]; exact h10fA) (by rw [hBjB]; exact hluA)] at hrA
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
            rw [chainRead_lt_bv10 st3 hp.hfull hlt (by rw [his10_other3 _ hBjN]; exact h10),
              chainRead_lt_bv10 st2 hp.hfull hlt h10]
          | false =>
            cases hlw : lookupSgWritten st2 (j / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id, s, e, Bu⟩
              rw [chainRead_lt_sg st3 hp.hfull hlt (by rw [his10_other3 _ hBjN]; exact h10)
                  (by rw [hlw_eq3]; exact hlw),
                chainRead_lt_sg st2 hp.hfull hlt h10 hlw]
            | none =>
              rw [chainRead_lt_plain st3 hp.hfull hlt (by rw [his10_other3 _ hBjN]; exact h10)
                  (by rw [hlw_eq3]; exact hlw),
                chainRead_lt_plain st2 hp.hfull hlt h10 hlw]
              exact hcr.2.2.2.2 j hBjN hBjB
        · have hge : st2.threshold ≤ j / dynBlockLayout.b := by omega
          by_cases h01 : st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
              st2.bv01.testBit (j / dynBlockLayout.b - st2.bvBase) = true
          · rw [chainRead_ge_bv01 st3 hp.hfull hge h01.1 h01.2.1 h01.2.2,
              chainRead_ge_bv01 st2 hp.hfull hge h01.1 h01.2.1 h01.2.2]
            exact hcr.2.2.2.2 j hBjN hBjB
          · have h10_iff : (st3.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st3.bvEnd ∧
                st3.bv10.testBit (j / dynBlockLayout.b - st3.bvBase) = true) ↔
                (st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
                st2.bv10.testBit (j / dynBlockLayout.b - st2.bvBase) = true) := by
              constructor
              · rintro ⟨ha, hb, hc⟩
                rw [hbit_iff _ ha] at hc
                exact ⟨ha, hb, hc.resolve_left hBjB⟩
              · rintro ⟨ha, hb, hc⟩
                exact ⟨ha, hb, (hbit_iff _ ha).mpr (Or.inr hc)⟩
            by_cases h10 : st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
                st2.bv10.testBit (j / dynBlockLayout.b - st2.bvBase) = true
            · have h01f := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).1
              have h10' := h10_iff.mpr h10
              rw [chainRead_ge_bv10 st3 hp.hfull hge h10'.1 h10'.2.1 h01f h10'.2.2,
                chainRead_ge_bv10 st2 hp.hfull hge h10.1 h10.2.1 h01f h10.2.2]
              have hltw := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
              have hneN := hp.hBf_nbv10 _ hge h10.2.1 h10.2.2
              dsimp only [st3]
              rw [hcr.2.2.2.2 (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                (by rw [ptrAddr_div]; exact hBjN) (by rw [ptrAddr_div]; exact hBjB)]
              have hdiv := chainedDataAddr_div_mem
                (B_w := st2.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
                (B_u := j / dynBlockLayout.b) (r := j % dynBlockLayout.b)
                (by omega) (Nat.mod_lt j (by decide))
              exact hcr.2.2.2.2 _
                (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hneN; exact hBjN])
                (by rcases hdiv with hd | hd <;> rw [hd] <;> [omega; exact hBjB])
            · have h10' : ¬(st3.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st3.bvEnd ∧
                  st3.bv10.testBit (j / dynBlockLayout.b - st3.bvBase) = true) :=
                fun p => h10 (h10_iff.mp p)
              cases hlu : lookupSgUnwritten st2 (j / dynBlockLayout.b) with
              | none =>
                rw [chainRead_ge_00 st3 hp.hfull hge h01 h10' (by rw [hlu_eq3]; exact hlu),
                  chainRead_ge_00 st2 hp.hfull hge h01 h10 hlu]
              | some val =>
                rcases val with ⟨id, s, e, Bw⟩
                rw [chainRead_ge_sg st3 hp.hfull hge h01 h10' (by rw [hlu_eq3]; exact hlu),
                  chainRead_ge_sg st2 hp.hfull hge h01 h10 hlu]
                obtain ⟨_, hsg, hv, hp', _⟩ :=
                  (sgStore_lookupSgUnwritten_some_iff hp.hinv _ id s e Bw).mp hlu
                obtain ⟨hnN, _⟩ := hsg_disj id e s _ hsg hv
                have hltw := (hp.hinv.hwf id e s _ hsg hv).1
                have hdiv := chainedDataAddr_div_mem (B_w := Bw) (B_u := j / dynBlockLayout.b)
                  (r := j % dynBlockLayout.b) (by rw [← hp']; omega) (Nat.mod_lt j (by decide))
                exact hcr.2.2.2.2 _
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hp' ▸ hnN; exact hBjN])
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [rw [← hp']; skip] <;> omega)
  have hbv10_inc : activeBv10Count st3 = activeBv10Count st2 + 1 :=
    activeBv10Count_setBit_false st2 hp.hbv_win.1 hBge2 hwin.2 h10f2
  have hpot3 : dynBlockPot w st3 = dynBlockPot w st2 + 40 := by
    simp only [dynBlockPot_eq]
    have h1 : sgTotalChains st3 = sgTotalChains st2 := rfl
    have h2 : sgMissingSlots st3 = sgMissingSlots st2 := rfl
    have h3 : sgGoldNum st3 = sgGoldNum st2 := rfl
    rw [h1, hbv10_inc, h2, h3]; dsimp only [st3]; omega
  exact ⟨chainCoreRep_of_sgStoreInv hinv3 (hp.hN.trans hA.hN) (hp.hinit.trans hA.hinit)
    hp.hinit_bd hp.ht_lt hread3 hbv_win3 hp.hbv01_birth hbv10_wf3 hp.hchain_ver,
    rfl, rfl, rfl, hpot3⟩

/-- Create a new `S` chain `(B_new, B)` for `00` block `B = i / b` outside `[bvBase, bvEnd)`. -/
private theorem createSgChain_core {w : ℕ} {mb : DynBlockModel} {stA st2 : DynBlockState w}
    {i x B_new : ℕ} (hA : ChainCoreRep w mb stA)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hBgeA : stA.threshold ≤ i / dynBlockLayout.b)
    (h01fA : ¬(stA.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < stA.bvEnd ∧
      stA.bv01.testBit (i / dynBlockLayout.b - stA.bvBase) = true))
    (h10fA : ¬(stA.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < stA.bvEnd ∧
      stA.bv10.testBit (i / dynBlockLayout.b - stA.bvBase) = true))
    (hluA : lookupSgUnwritten stA (i / dynBlockLayout.b) = none)
    (hp : AcquireFreshPost w mb stA (i / dynBlockLayout.b) st2 B_new false)
    (hnot_win : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st2.bvEnd)) :
    let B := i / dynBlockLayout.b
    let res := insertIntoLatest st2 B B_new
    let mem4 :=
      createChainMem res.1.mem B_new B res.1.initVal (i % dynBlockLayout.b) x true res.2.1 res.2.2
    let st4 : DynBlockState w := { res.1 with mem := mem4 }
    ChainCoreRep w (dynBlockStep mb (.write i x)).1 st4 ∧
    dynFreeBlocks st4 = dynFreeBlocks st2 ∧
    oldDrainQ st4 = oldDrainQ st2 ∧
    curChains st4 = curChains st2 + 1 ∧
    dynBlockPot w st4 ≤ dynBlockPot w st2 + 600 := by
  have hmb_eq : (dynBlockStep mb (.write i x)).1 =
      { mb with val := Function.update mb.val i x } := by
    simp only [dynBlockStep_write]
  rw [hmb_eq]
  set B := i / dynBlockLayout.b
  set off := i % dynBlockLayout.b
  have hoff : off < dynBlockLayout.b := Nat.mod_lt i (by decide)
  have hB_lt2 : B < st2.numBlocks :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [hp.hN, hA.hN]; exact hi)
  obtain ⟨hBge2, hnew_ne_B⟩ := hp.hhit_false rfl
  have hlu2 : lookupSgUnwritten st2 B = none := (hp.hsg_target_miss rfl).1 hluA
  have hBf_nsg_all : ∀ id' e' (s' : Fin w) Bu', st2.sgMap id' = some e' →
      e'.idx.vals s' = some Bu' → e'.partner s' ≠ B_new := fun id' e' s' Bu' hsg hv heq => by
    have hs := (sgStore_lookupSgWritten_some_iff hp.hinv B_new id' s' e' Bu').mpr ⟨hsg, hv, heq⟩
    rw [hp.hBf_nsg] at hs; simp at hs
  have hB_nlive_all : ∀ id' e' (s' : Fin w), st2.sgMap id' = some e' →
      e'.idx.vals s' = some B → isChainLive st2 e'.ver B = false := fun id' e' s' hsg hv =>
    (sgStore_lookupSgUnwritten_none_iff hp.hinv hB_lt2).mp hlu2 id' e' s' hsg hv
  have hins := insertIntoLatest_raw_spec hp.hinv hp.hBf_lt hB_lt2 hBge2 hp.hBf_nbv10
    hBf_nsg_all hB_nlive_all (fun h1 h2 => absurd ⟨h1, h2⟩ hnot_win)
  set res := insertIntoLatest st2 B B_new
  set st3 := res.1
  set sgId := res.2.1
  set slotVal := res.2.2
  change InsertIntoLatestPost w st2.numBlocks st2 B B_new st3 sgId slotVal at hins
  set mem4 := createChainMem st3.mem B_new B st3.initVal off x true sgId slotVal
  set st4 : DynBlockState w := { st3 with mem := mem4 }
  have hcr : mem4 (dynBlockLayout.ptrAddr B_new) = B ∧
      mem4 (dynBlockLayout.ptrAddr B) = B_new ∧
      (true = true → mem4 (dynSgIdAddr B_new) = sgId ∧ mem4 (dynSlotAddr B_new) = slotVal) ∧
      (∀ r < dynBlockLayout.b, mem4 (dynBlockLayout.chainedDataAddr B_new B r) =
        if r = off then x else st3.initVal) ∧
      (∀ a, a / dynBlockLayout.b ≠ B_new → a / dynBlockLayout.b ≠ B → mem4 a = st3.mem a) :=
    createChainMem_spec (mem := st3.mem) (initVal := st3.initVal) (off := off)
      (x := x) (useVer := true) (sgId := sgId) (slot := slotVal) hnew_ne_B hoff
  obtain ⟨sNew, hs_val, eNew, hsg_new, _, hver_new, hv_new, hp_new, hchain_disj⟩ := hins.hslot
  have hmem4_other : ∀ a, a / dynBlockLayout.b ≠ B_new → a / dynBlockLayout.b ≠ B →
      mem4 a = st2.mem a := fun a h1 h2 => by
    rw [hcr.2.2.2.2 a h1 h2, hins.hmem,
      Function.update_of_ne (fun heq => h1 (by rw [heq, dynSlotAddr_div])),
      Function.update_of_ne (fun heq => h1 (by rw [heq, dynSgIdAddr_div]))]
  have hsgId_lt : sgId < 2 ^ w := by
    have hact : sgId ∈ allActiveSgIds st3 :=
      (hins.hdom sgId).mpr (by rw [hsg_new]; rfl)
    exact lt_trans (hins.hact_lt sgId hact) hins.hnext_bd
  have hslot_lt : slotVal < 2 ^ w := by
    rw [← hs_val]; exact lt_trans sNew.isLt Nat.lt_two_pow_self
  have hmem4_bd : ∀ a, mem4 a < 2 ^ w := by
    have hNbd := hp.hN_bd; rw [dynBlockLayout_b] at hNbd
    exact createChainMem_bd hins.hmem_bd (by have := hp.hBf_lt; have := hp.ht_lt; omega)
      (by omega) (by rw [hins.hinit]; exact hp.hinit_bd) hx (fun _ => ⟨hsgId_lt, hslot_lt⟩)
  have hbv10_disj : ∀ Bu', st2.threshold ≤ Bu' → Bu' < st2.bvEnd →
      st2.bv10.testBit (Bu' - st2.bvBase) = true →
      Bu' ≠ B ∧ st2.mem (dynBlockLayout.ptrAddr Bu') ≠ B_new := fun Bu' h1 h2 h3 =>
    ⟨fun heq => hnot_win ⟨by have := hp.hbv_win.1; omega, heq ▸ h2⟩, hp.hBf_nbv10 Bu' h1 h2 h3⟩
  have hbv10_wf4 :
      (∀ Bu, st4.threshold ≤ Bu → Bu < st4.bvEnd → st4.bv10.testBit (Bu - st4.bvBase) = true →
        st4.bv01.testBit (Bu - st4.bvBase) = false ∧
        let Bw := st4.mem (dynBlockLayout.ptrAddr Bu)
        Bw < st4.threshold ∧ st4.mem (dynBlockLayout.ptrAddr Bw) = Bu) ∧
      (∀ B₁ B₂, st4.threshold ≤ B₁ → B₁ < st4.bvEnd → st4.bv10.testBit (B₁ - st4.bvBase) = true →
        st4.threshold ≤ B₂ → B₂ < st4.bvEnd → st4.bv10.testBit (B₂ - st4.bvBase) = true →
        st4.mem (dynBlockLayout.ptrAddr B₁) = st4.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
    refine ⟨fun Bu h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
    · dsimp only [st4] at h1 h2 h3 ⊢
      rw [hins.ht] at h1; rw [hins.hbe] at h2; rw [hins.hbb, hins.hbv10] at h3
      obtain ⟨h01, hlt, hbk⟩ := hp.hbv10_wf.1 Bu h1 h2 h3
      obtain ⟨hnB, hnN⟩ := hbv10_disj Bu h1 h2 h3
      rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
          (by rw [ptrAddr_div]; exact hnB),
        hmem4_other _ (by rw [ptrAddr_div]; exact hnN) (by rw [ptrAddr_div]; omega)]
      rw [hins.hbv01, hins.hbb, hins.ht]; exact ⟨h01, hlt, hbk⟩
    · dsimp only [st4] at h1 h2 h3 h4 h5 h6 heq
      rw [hins.ht] at h1 h4; rw [hins.hbe] at h2 h5; rw [hins.hbb, hins.hbv10] at h3 h6
      rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B₁ h1 h2 h3).1),
          hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B₂ h4 h5 h6).1)] at heq
      exact hp.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq
  have hlive_eq : ∀ ver Bu', isChainLive st4 ver Bu' = isChainLive st2 ver Bu' := fun ver Bu' => by
    simp only [isChainLive_eq]; dsimp only [st4]; rw [hins.hvc, hins.hvd]
  have hchain_wf4 :
      ∀ sgId' e' (s' : Fin w) Bu', st4.sgMap sgId' = some e' → e'.idx.vals s' = some Bu' →
        let Bw' := e'.partner s'
        Bw' < st4.threshold ∧ st4.mem (dynSgIdAddr Bw') = sgId' ∧
        st4.mem (dynSlotAddr Bw') = s'.val ∧
        (∀ B_u', st4.threshold ≤ B_u' → B_u' < st4.bvEnd →
          st4.bv10.testBit (B_u' - st4.bvBase) = true →
          st4.mem (dynBlockLayout.ptrAddr B_u') ≠ Bw') ∧
        (∀ sgId'' e'' (s'' : Fin w) B_u', st4.sgMap sgId'' = some e'' →
          e''.idx.vals s'' = some B_u' → e''.partner s'' = Bw' → sgId'' = sgId' ∧ s'' = s') ∧
        (isChainLive st4 e'.ver Bu' = true →
          st4.threshold ≤ Bu' ∧ Bu' < st4.numBlocks ∧
          st4.mem (dynBlockLayout.ptrAddr Bw') = Bu' ∧
          st4.mem (dynBlockLayout.ptrAddr Bu') = Bw' ∧
          (st4.bvBase ≤ Bu' → Bu' < st4.bvEnd →
            st4.bv01.testBit (Bu' - st4.bvBase) = false ∧
            st4.bv10.testBit (Bu' - st4.bvBase) = false) ∧
          (∀ sgId'' e'' (s'' : Fin w), st4.sgMap sgId'' = some e'' →
            e''.idx.vals s'' = some Bu' →
            isChainLive st4 e''.ver Bu' = true → sgId'' = sgId' ∧ s'' = s')) := by
    intro sgId' e' s' Bu' hsg' hv'
    dsimp only [st4] at hsg' ⊢
    rcases hchain_disj sgId' e' s' Bu' hsg' hv' with ⟨hid', hs', hbu', he'⟩ |
      ⟨e0, hsg0, hv0, hver0, hpart0⟩
    · subst sgId'; subst s'; subst Bu'; subst e'
      rw [hp_new, hins.ht, hins.hN, hins.hbb, hins.hbe, hins.hbv01, hins.hbv10]
      refine ⟨hp.hBf_lt, (hcr.2.2.1 rfl).1, (hcr.2.2.1 rfl).2.trans hs_val.symm,
        fun B_u' h1 h2 h3 => by
          rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B_u' h1 h2 h3).1)]
          exact (hbv10_disj B_u' h1 h2 h3).2,
        fun sgId'' e'' s'' Bu'' hsg'' hv'' hp'' => by
          rcases hchain_disj sgId'' e'' s'' Bu'' hsg'' hv'' with ⟨hid'', hs'', _, _⟩ |
            ⟨e0'', hsg0'', hv0'', _, hpart0''⟩
          · exact ⟨hid'', hs''⟩
          · rw [hpart0''] at hp''
            exact absurd hp'' (hBf_nsg_all sgId'' e0'' s'' Bu'' hsg0'' hv0''),
        fun _ => ⟨hBge2, hB_lt2, hcr.1, hcr.2.1, fun h1 h2 => absurd ⟨h1, h2⟩ hnot_win,
          fun sgId'' e'' s'' hsg'' hv'' hl'' => by
            rcases hchain_disj sgId'' e'' s'' B hsg'' hv'' with ⟨hid'', hs'', _, _⟩ |
              ⟨e0'', hsg0'', hv0'', hver0'', _⟩
            · exact ⟨hid'', hs''⟩
            · simp only [isChainLive_eq] at hl''
              rw [hins.hvc, hins.hvd, hver0''] at hl''
              have hf := hB_nlive_all sgId'' e0'' s'' hsg0'' hv0''
              simp only [isChainLive_eq] at hf; rw [hf] at hl''; simp at hl''⟩⟩
    · have hw0 := hp.hinv.hwf sgId' e0 s' Bu' hsg0 hv0
      have hnN := hBf_nsg_all sgId' e0 s' Bu' hsg0 hv0
      rw [hpart0, hins.ht, hins.hN, hins.hbb, hins.hbe, hins.hbv01, hins.hbv10]
      refine ⟨hw0.1,
        by rw [hmem4_other _ (by rw [dynSgIdAddr_div]; exact hnN) (by rw [dynSgIdAddr_div]; omega)]
           exact hw0.2.1,
        by rw [hmem4_other _ (by rw [dynSlotAddr_div]; exact hnN) (by rw [dynSlotAddr_div]; omega)]
           exact hw0.2.2.1,
        fun B_u' h1 h2 h3 => by
          rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj B_u' h1 h2 h3).1)]
          exact hw0.2.2.2.1 B_u' h1 h2 h3,
        fun sgId'' e'' s'' Bu'' hsg'' hv'' hp'' => by
          rcases hchain_disj sgId'' e'' s'' Bu'' hsg'' hv'' with ⟨_, hs'', _, he''⟩ |
            ⟨e0'', hsg0'', hv0'', _, hpart0''⟩
          · rw [he'', hs'', hp_new] at hp''; exact absurd hp''.symm hnN
          · rw [hpart0''] at hp''; exact hw0.2.2.2.2.1 sgId'' e0'' s'' Bu'' hsg0'' hv0'' hp'',
        fun hl => ?_⟩
      have hl : isChainLive st2 e0.ver Bu' = true := by
        simp only [isChainLive_eq] at hl ⊢; rw [hins.hvc, hins.hvd, hver0] at hl
        exact hl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hl
      have hneB : Bu' ≠ B := fun heq => by
        subst heq; rw [hB_nlive_all sgId' e0 s' hsg0 hv0] at hl; simp at hl
      exact ⟨h1, h2,
        by rw [hmem4_other _ (by rw [ptrAddr_div]; exact hnN) (by rw [ptrAddr_div]; omega)]
           exact h3,
        by rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact hneB)]; exact h4,
        h5, fun sgId'' e'' s'' hsg'' hv'' hl'' => by
          rcases hchain_disj sgId'' e'' s'' Bu' hsg'' hv'' with ⟨_, _, hbu'', _⟩ |
            ⟨e0'', hsg0'', hv0'', hver0'', _⟩
          · exact absurd hbu'' hneB
          · have hl2'' : isChainLive st2 e0''.ver Bu' = true := by
              simp only [isChainLive_eq] at hl'' ⊢
              rw [hins.hvc, hins.hvd, hver0''] at hl''; exact hl''
            exact h6 sgId'' e0'' s'' hsg0'' hv0'' hl2''⟩
  have hinv4 : SgStoreInv w st4 st4.numBlocks none 0 :=
    { huc := hins.huc.trans hp.huc, hfull := hins.hfull.trans hp.hfull,
      ht_le := by dsimp only [st4]; rw [hins.ht, hins.hN]; exact hp.hinv.ht_le,
      hw13 := hp.hinv.hw13,
      hmax_bd := by dsimp only [st4]; rw [hins.hN]; exact hp.hN_bd,
      hmem_bd := hmem4_bd,
      hbv_base := by dsimp only [st4]; rw [hins.hbb, hins.ht]; exact hp.hbv_win.1,
      hbv_end := by dsimp only [st4]; rw [hins.hbe, hins.hN]; exact hp.hbv_win.2.2.1,
      hvd := by dsimp only [st4]; rw [hins.hvd, hins.hvc]; exact hp.hinv.hvd,
      hnd_all := by change (allActiveSgIds st3 ++ (none : Option ℕ).toList).Nodup
                    simpa using hins.hnd_all,
      hdom := fun id => by
        change id ∈ allActiveSgIds st3 ++ (none : Option ℕ).toList ↔ (st3.sgMap id).isSome
        simpa using hins.hdom id,
      hfree_nd := hins.hfree_nd,
      hfree_disj := fun id hid => by
        change id ∉ allActiveSgIds st3 ++ (none : Option ℕ).toList ∧ id < st3.nextSgId
        simpa using hins.hfree_disj id hid,
      hact_lt := fun id hid => by
        change id ∈ allActiveSgIds st3 ++ (none : Option ℕ).toList at hid
        simpa using hins.hact_lt id (by simpa using hid),
      hnext_eq := by
        change st3.nextSgId = sgTotalCount st3 + (none : Option ℕ).toList.length +
          st3.freeSgIds.length
        simpa using hins.hnext_eq,
      hnext_bd := hins.hnext_bd, hver_hi := hins.hver_hi, hcnt_hi := hins.hcnt_hi,
      hver_sgs := fun v hv => by simpa using hins.hver_sgs v hv,
      hcur_cnt := hins.hcur_cnt, hcur_full := hins.hcur_full, hlatest := hins.hlatest,
      hextra := fun _ h => by simp at h, hwf := hchain_wf4 }
  have his10_new4 : isBv10Written st4 B_new = false := by
    simp only [isBv10Written_eq]; dsimp only [st4]; rw [hins.ht, hins.hbb, hins.hbe, hins.hbv10]
    rw [decide_eq_false_iff_not, hcr.1]
    rintro ⟨_, _, h3, h4, _, _⟩; exact hnot_win ⟨h3, h4⟩
  have his10_other4 : ∀ B', B' ≠ B_new → isBv10Written st4 B' = isBv10Written st2 B' := by
    intro B' hneN
    simp only [isBv10Written_eq]; dsimp only [st4]; rw [hins.ht, hins.hbb, hins.hbe, hins.hbv10]
    rw [decide_eq_decide]
    by_cases hlt : B' < st2.threshold
    · have hpB' : mem4 (dynBlockLayout.ptrAddr B') = st2.mem (dynBlockLayout.ptrAddr B') :=
        hmem4_other _ (by rw [ptrAddr_div]; exact hneN) (by rw [ptrAddr_div]; omega)
      rw [hpB']
      constructor
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
          (by rw [ptrAddr_div]; exact (hbv10_disj _ hb hd he).1)] at hf
        exact ⟨ha, hb, hc, hd, he, hf⟩
      · rintro ⟨ha, hb, hc, hd, he, hf⟩
        exact ⟨ha, hb, hc, hd, he, by
          rw [hmem4_other _ (by rw [ptrAddr_div]; have := hp.hBf_lt; omega)
            (by rw [ptrAddr_div]; exact (hbv10_disj _ hb hd he).1)]
          exact hf⟩
    · exact ⟨fun p => absurd p.1 hlt, fun p => absurd p.1 hlt⟩
  have hlw_new4 : lookupSgWritten st4 B_new = some (sgId, sNew, eNew, B) :=
    (sgStore_lookupSgWritten_some_iff hinv4 B_new sgId sNew eNew B).mpr ⟨hsg_new, hv_new, hp_new⟩
  have hlu_B4 : lookupSgUnwritten st4 B = some (sgId, sNew, eNew, B_new) :=
    (sgStore_lookupSgUnwritten_some_iff hinv4 B sgId sNew eNew B_new).mpr
      ⟨by dsimp only [st4]; rw [hins.hN]; exact hB_lt2, hsg_new, hv_new, hp_new,
        by simp only [isChainLive_eq]; dsimp only [st4]; rw [hver_new, hins.hvc]; simp⟩
  have hfull4 : st4.fullInit = false := hins.hfull.trans hp.hfull
  have hread4 : ∀ j < st4.numBlocks * dynBlockLayout.b,
      (dynBlockRead st4 j).1 = Function.update mb.val i x j := by
    intro j hj
    have hj2 : j < st2.numBlocks * dynBlockLayout.b := by
      dsimp only [st4] at hj; rw [hins.hN] at hj; exact hj
    by_cases hBjB : j / dynBlockLayout.b = B
    · have hn01 : ¬(st4.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st4.bvEnd ∧
          st4.bv01.testBit (j / dynBlockLayout.b - st4.bvBase) = true) := fun p => by
        dsimp only [st4] at p; rw [hins.hbb, hins.hbe, hBjB] at p; exact hnot_win ⟨p.1, p.2.1⟩
      have hn10 : ¬(st4.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st4.bvEnd ∧
          st4.bv10.testBit (j / dynBlockLayout.b - st4.bvBase) = true) := fun p => by
        dsimp only [st4] at p; rw [hins.hbb, hins.hbe, hBjB] at p; exact hnot_win ⟨p.1, p.2.1⟩
      rw [chainRead_ge_sg st4 hfull4 (by dsimp only [st4]; rw [hins.ht, hBjB]; exact hBge2)
        hn01 hn10 (by rw [hBjB]; exact hlu_B4)]
      rw [hBjB]; dsimp only [st4]
      rw [hcr.2.2.2.1 (j % dynBlockLayout.b) (Nat.mod_lt j (by decide))]
      by_cases hji : j = i
      · subst hji; simp [off]
      · have hne_mod : j % dynBlockLayout.b ≠ off := fun hm => hji (by
          have h1 := Nat.div_add_mod j dynBlockLayout.b
          have h2 := Nat.div_add_mod i dynBlockLayout.b
          dsimp only [off, B] at hm hBjB; rw [hBjB, hm] at h1; omega)
        simp only [hne_mod, ↓reduceIte]; rw [Function.update_of_ne hji]
        have hrA := hA.hread j (by rw [← hp.hN]; exact hj2)
        rw [chainRead_ge_00 stA hA.hfull (by rw [hBjB]; exact hBgeA) (by rw [hBjB]; exact h01fA)
          (by rw [hBjB]; exact h10fA) (by rw [hBjB]; exact hluA)] at hrA
        rw [← hrA, hins.hinit, hp.hinit]
    · have hji : j ≠ i := fun heq => hBjB (by rw [heq])
      rw [Function.update_of_ne hji]
      by_cases hBjN : j / dynBlockLayout.b = B_new
      · rw [chainRead_lt_sg st4 hfull4 (by dsimp only [st4]; rw [hins.ht, hBjN]; exact hp.hBf_lt)
          (by rw [hBjN]; exact his10_new4) (by rw [hBjN]; exact hlw_new4)]
        dsimp only [st4]; rw [hins.hinit]; exact (hp.hBf_initVal rfl j hj2 hBjN).symm
      · have hr2 := hp.hread j hj2 (Or.inr hBjN)
        rw [← hr2]
        by_cases hlt : j / dynBlockLayout.b < st2.threshold
        · have hlt4 : j / dynBlockLayout.b < st4.threshold := by
            dsimp only [st4]; rw [hins.ht]; exact hlt
          cases h10 : isBv10Written st2 (j / dynBlockLayout.b) with
          | true =>
            rw [chainRead_lt_bv10 st4 hfull4 hlt4 (by rw [his10_other4 _ hBjN]; exact h10),
              chainRead_lt_bv10 st2 hp.hfull hlt h10]; exact hins.hinit
          | false =>
            cases hlw : lookupSgWritten st2 (j / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id', s', e', Bu'⟩
              obtain ⟨hsg', hv', hp'⟩ :=
                (sgStore_lookupSgWritten_some_iff hp.hinv _ id' s' e' Bu').mp hlw
              obtain ⟨e3, hsg3, hv3, _, hp3⟩ := hins.hold_entries id' e' s' Bu' hsg' hv'
              have hlw4 : lookupSgWritten st4 (j / dynBlockLayout.b) =
                  some (id', s', e3, Bu') :=
                (sgStore_lookupSgWritten_some_iff hinv4 _ id' s' e3 Bu').mpr
                  ⟨hsg3, hv3, hp3.trans hp'⟩
              rw [chainRead_lt_sg st4 hfull4 hlt4 (by rw [his10_other4 _ hBjN]; exact h10) hlw4,
                chainRead_lt_sg st2 hp.hfull hlt h10 hlw]; exact hins.hinit
            | none =>
              have hlw4 : lookupSgWritten st4 (j / dynBlockLayout.b) = none :=
                (sgStore_lookupSgWritten_none_iff hinv4 _).mpr fun id' e' s' Bu' hsg' hv' hp' => by
                  rcases hchain_disj id' e' s' Bu' hsg' hv' with ⟨_, hs', _, he'⟩ |
                    ⟨e0, hsg0, hv0, _, hp0⟩
                  · rw [he', hs', hp_new] at hp'; exact hBjN hp'.symm
                  · rw [hp0] at hp'
                    exact (sgStore_lookupSgWritten_none_iff hp.hinv _).mp hlw
                      id' e0 s' Bu' hsg0 hv0 hp'
              rw [chainRead_lt_plain st4 hfull4 hlt4 (by rw [his10_other4 _ hBjN]; exact h10) hlw4,
                chainRead_lt_plain st2 hp.hfull hlt h10 hlw]
              exact hmem4_other j hBjN hBjB
        · have hge : st2.threshold ≤ j / dynBlockLayout.b := by omega
          have hge4 : st4.threshold ≤ j / dynBlockLayout.b := by
            dsimp only [st4]; rw [hins.ht]; exact hge
          have h01_eq : (st4.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st4.bvEnd ∧
              st4.bv01.testBit (j / dynBlockLayout.b - st4.bvBase) = true) ↔
              (st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
              st2.bv01.testBit (j / dynBlockLayout.b - st2.bvBase) = true) := by
            dsimp only [st4]; rw [hins.hbb, hins.hbe, hins.hbv01]
          have h10_eq : (st4.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st4.bvEnd ∧
              st4.bv10.testBit (j / dynBlockLayout.b - st4.bvBase) = true) ↔
              (st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
              st2.bv10.testBit (j / dynBlockLayout.b - st2.bvBase) = true) := by
            dsimp only [st4]; rw [hins.hbb, hins.hbe, hins.hbv10]
          by_cases h01 : st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
              st2.bv01.testBit (j / dynBlockLayout.b - st2.bvBase) = true
          · have h01' := h01_eq.mpr h01
            rw [chainRead_ge_bv01 st4 hfull4 hge4 h01'.1 h01'.2.1 h01'.2.2,
              chainRead_ge_bv01 st2 hp.hfull hge h01.1 h01.2.1 h01.2.2]
            exact hmem4_other j hBjN hBjB
          · by_cases h10 : st2.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st2.bvEnd ∧
                st2.bv10.testBit (j / dynBlockLayout.b - st2.bvBase) = true
            · have h01f := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).1
              have h10' := h10_eq.mpr h10
              rw [chainRead_ge_bv10 st4 hfull4 hge4 h10'.1 h10'.2.1
                  (by dsimp only [st4]; rw [hins.hbv01, hins.hbb]; exact h01f) h10'.2.2,
                chainRead_ge_bv10 st2 hp.hfull hge h10.1 h10.2.1 h01f h10.2.2]
              have hltw := (hp.hbv10_wf.1 _ hge h10.2.1 h10.2.2).2.1
              have hneN := hp.hBf_nbv10 _ hge h10.2.1 h10.2.2
              dsimp only [st4]
              rw [hmem4_other (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                (by rw [ptrAddr_div]; exact hBjN) (by rw [ptrAddr_div]; exact hBjB)]
              have hdiv := chainedDataAddr_div_mem
                (B_w := st2.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)))
                (B_u := j / dynBlockLayout.b) (r := j % dynBlockLayout.b)
                (by omega) (Nat.mod_lt j (by decide))
              exact hmem4_other _
                (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hneN; exact hBjN])
                (by rcases hdiv with hd | hd <;> rw [hd] <;> [omega; exact hBjB])
            · have h01' : ¬(st4.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st4.bvEnd ∧
                  st4.bv01.testBit (j / dynBlockLayout.b - st4.bvBase) = true) :=
                fun p => h01 (h01_eq.mp p)
              have h10' : ¬(st4.bvBase ≤ j / dynBlockLayout.b ∧ j / dynBlockLayout.b < st4.bvEnd ∧
                  st4.bv10.testBit (j / dynBlockLayout.b - st4.bvBase) = true) :=
                fun p => h10 (h10_eq.mp p)
              cases hlu : lookupSgUnwritten st2 (j / dynBlockLayout.b) with
              | none =>
                have hBj4 : j / dynBlockLayout.b < st4.numBlocks :=
                  (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
                have hBj2 : j / dynBlockLayout.b < st2.numBlocks :=
                  (Nat.div_lt_iff_lt_mul (by decide)).mpr hj2
                have hlu4 : lookupSgUnwritten st4 (j / dynBlockLayout.b) = none :=
                  (sgStore_lookupSgUnwritten_none_iff hinv4 hBj4).mpr fun id' e' s' hsg' hv' => by
                    rcases hchain_disj id' e' s' _ hsg' hv' with ⟨_, _, hbu, _⟩ |
                      ⟨e0, hsg0, hv0, hver0, _⟩
                    · exact absurd hbu hBjB
                    · rw [hlive_eq, hver0]
                      exact (sgStore_lookupSgUnwritten_none_iff hp.hinv hBj2).mp hlu
                        id' e0 s' hsg0 hv0
                rw [chainRead_ge_00 st4 hfull4 hge4 h01' h10' hlu4,
                  chainRead_ge_00 st2 hp.hfull hge h01 h10 hlu]; exact hins.hinit
              | some val =>
                rcases val with ⟨id', s', e', Bw'⟩
                obtain ⟨hN', hsg', hv', hp', hl'⟩ :=
                  (sgStore_lookupSgUnwritten_some_iff hp.hinv _ id' s' e' Bw').mp hlu
                obtain ⟨e3, hsg3, hv3, hver3, hp3⟩ := hins.hold_entries id' e' s' _ hsg' hv'
                have hlu4 : lookupSgUnwritten st4 (j / dynBlockLayout.b) =
                    some (id', s', e3, Bw') :=
                  (sgStore_lookupSgUnwritten_some_iff hinv4 _ id' s' e3 Bw').mpr
                    ⟨by dsimp only [st4]; rw [hins.hN]; exact hN', hsg3, hv3, hp3.trans hp',
                      by rw [hlive_eq, hver3]; exact hl'⟩
                rw [chainRead_ge_sg st4 hfull4 hge4 h01' h10' hlu4,
                  chainRead_ge_sg st2 hp.hfull hge h01 h10 hlu]
                have hltw := (hp.hinv.hwf id' e' s' _ hsg' hv').1
                have hnN := hBf_nsg_all id' e' s' _ hsg' hv'
                have hdiv := chainedDataAddr_div_mem (B_w := Bw') (B_u := j / dynBlockLayout.b)
                  (r := j % dynBlockLayout.b) (by rw [← hp']; omega) (Nat.mod_lt j (by decide))
                exact hmem4_other _
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [exact hp' ▸ hnN; exact hBjN])
                  (by rcases hdiv with hd | hd <;> rw [hd] <;> [rw [← hp']; skip] <;> omega)
  have hpot4 : dynBlockPot w st4 ≤ dynBlockPot w st2 + 600 := by
    simp only [dynBlockPot_eq]
    have h1 : sgTotalChains st4 = sgTotalChains st2 + 1 := hins.htot_ch
    have h2 : activeBv10Count st4 = activeBv10Count st2 := hins.hbv10_cnt
    have h3 : sgMissingSlots st4 = sgMissingSlots st2 := hins.hmiss
    have h4 : st4.vCur = st2.vCur := hins.hvc
    have h5 : sgGoldNum st4 = sgGoldNum st2 + st2.vCur := hins.hgold
    have h6 : st4.verDict = st2.verDict := hins.hvd
    rw [h1, h2, h3, h4, h5, h6]
    have hw_pos : 0 < w := by have := hp.hinv.hw13; omega
    have hvc_lt : st2.vCur < 2 * w := by obtain ⟨_, _, _, hv, _, _⟩ := hp.hchain_ver; exact hv
    have hdiv_le : (6 * (sgGoldNum st2 + st2.vCur)) / w ≤ (6 * sgGoldNum st2) / w + 12 := by
      have hmul : 6 * (sgGoldNum st2 + st2.vCur) ≤ 6 * sgGoldNum st2 + 12 * w := by omega
      have h1' := Nat.div_le_div_right (c := w) hmul
      rw [Nat.add_mul_div_right _ _ hw_pos] at h1'; exact h1'
    omega
  change ChainCoreRep w _ st4 ∧ dynFreeBlocks st4 = dynFreeBlocks st2 ∧
    oldDrainQ st4 = oldDrainQ st2 ∧ curChains st4 = curChains st2 + 1 ∧
    dynBlockPot w st4 ≤ dynBlockPot w st2 + 600
  exact ⟨chainCoreRep_of_sgStoreInv hinv4 (hins.hN.trans (hp.hN.trans hA.hN))
    (hins.hinit.trans (hp.hinit.trans hA.hinit))
    (by dsimp only [st4]; rw [hins.hinit]; exact hp.hinit_bd)
    (by dsimp only [st4]; rw [hins.ht, hins.hN]; exact hp.ht_lt)
    hread4 (by dsimp only [st4]; rw [hins.hbb, hins.hbe, hins.ht, hins.hN, hins.hbv01, hins.hbv10]
               exact hp.hbv_win)
    (by dsimp only [st4]; rw [hins.ht, hins.hbe, hins.hbv01, hins.hbb]; exact hp.hbv01_birth)
    hbv10_wf4 (by dsimp only [st4]; rw [hins.hvd, hins.hvc, hins.hN]; exact hp.hchain_ver),
    hins.hfree, hins.hod, hins.hcur_ch, hpot4⟩

/-! ## Section 5: Main Theorems `dynBlockWriteChain_spec` and `dynBlockExecStep_write_spec` -/

/-- Uniform drain-invariant closure across both normal (`> 32 * w`) and drain (`≤ 32 * w`) zones. -/
private theorem close_write_drain {w : ℕ} {mb' : DynBlockModel} {st stA st' : DynBlockState w}
    (hcore' : ChainCoreRep w mb' st')
    (hdrain0 : 4 * oldDrainQ st ≤ dynFreeBlocks st ∧
      oldDrainQ st + curChains st + 216 * w ≤ 8 * dynFreeBlocks st)
    (hfreeA : dynFreeBlocks stA = dynFreeBlocks st)
    (hfree_drop : dynFreeBlocks stA ≤ dynFreeBlocks st' + 1)
    (hod_le : oldDrainQ st' ≤ oldDrainQ stA)
    (hzone :
      (dynFreeBlocks st ≤ 32 * w ∧
        oldDrainQ stA + curChains stA + 8 ≤ oldDrainQ st + curChains st ∧
        (oldDrainQ stA + 8 ≤ oldDrainQ st ∨ oldDrainQ stA = 0) ∧
        curChains st' ≤ curChains stA) ∨
      (32 * w < dynFreeBlocks st ∧
        (oldDrainQ stA + 4 ≤ oldDrainQ st ∨ oldDrainQ stA = 0))) :
    DynBlockRep w mb' st' := by
  refine rep_of_chainCoreRep hcore' ?_
  rcases hzone with ⟨_, hsumA, hodA, hcur'⟩ | ⟨hbig, hodA⟩
  · refine ⟨?_, by omega⟩
    rcases hodA with hdec | hz <;> omega
  · have h4old : 4 * oldDrainQ st' ≤ dynFreeBlocks st' := by
      rcases hodA with hdec | hz <;> omega
    exact drain_of_large_free hcore' h4old (by omega)

/-- Step 2 of `dynBlockWriteChain` factored over an abstract post-sweep state `stA`. -/
private def dynBlockWriteChainBody {w : ℕ} (stA : DynBlockState w) (i x : ℕ) : DynBlockState w :=
  if stA.fullInit then { stA with mem := Function.update stA.mem i x }
      else if !stA.useChain then dynBlockWriteBitvec stA i x
      else
        let B := i / dynBlockLayout.b
        let off := i % dynBlockLayout.b
        if B < stA.threshold then
          if isBv10Written stA B then
            let B_u := stA.mem (dynBlockLayout.ptrAddr B)
            let (st2, B_new, hit) := acquireFreshWritten stA B_u
            if hit then { st2 with mem := Function.update st2.mem i x }
            else
              let mem2 := relocateChainMem st2.mem B B_new B_u st2.initVal false 0 0
              { st2 with mem := Function.update mem2 i x }
          else
            match lookupSgWritten stA B with
            | none => { stA with mem := Function.update stA.mem i x }
            | some (sgId, s, e, B_u) =>
              if isChainLive stA e.ver B_u ∧ stA.threshold ≤ B_u ∧ B_u < stA.numBlocks then
                let (st2, B_new, hit) := acquireFreshWritten stA B_u
                if hit then { st2 with mem := Function.update st2.mem i x }
                else
                  match lookupSgWritten st2 B with
                  | none => { st2 with mem := Function.update st2.mem i x }
                  | some (sgId2, s2, eCur, _) =>
                    let mem2 :=
                      relocateChainMem st2.mem B B_new B_u st2.initVal true sgId2 s2.val
                    let sgMap2 :=
                      Function.update st2.sgMap sgId2 (some (eCur.updatePartner s2 B_new))
                    { st2 with mem := Function.update mem2 i x, sgMap := sgMap2 }
              else
                let stD := deleteFromSg stA sgId s
                { stD with mem := Function.update (initBlockMem stD.mem B stD.initVal) i x }
        else if stA.bvBase ≤ B ∧ B < stA.bvEnd ∧ stA.bv01.testBit (B - stA.bvBase) then
          { stA with mem := Function.update stA.mem i x }
        else if stA.bvBase ≤ B ∧ B < stA.bvEnd ∧ stA.bv10.testBit (B - stA.bvBase) then
          let B_w := stA.mem (dynBlockLayout.ptrAddr B)
          { stA with mem := Function.update stA.mem (dynBlockLayout.chainedDataAddr B_w B off) x }
        else
          match lookupSgUnwritten stA B with
          | some (_, _, _, B_w) =>
            { stA with
                mem := Function.update stA.mem (dynBlockLayout.chainedDataAddr B_w B off) x }
          | none =>
            let (st2, B_new, hit) := acquireFreshWritten stA B
            if hit then { st2 with mem := Function.update st2.mem i x }
            else if st2.bvBase ≤ B ∧ B < st2.bvEnd then
              let mem2 := createChainMem st2.mem B_new B st2.initVal off x false 0 0
              { st2 with mem := mem2, bv10 := st2.bv10 ||| (1 <<< (B - st2.bvBase)) }
            else
              let (st3, sgId, slotVal) := insertIntoLatest st2 B B_new
              let mem3 := createChainMem st3.mem B_new B st3.initVal off x true sgId slotVal
              { st3 with mem := mem3 }

private theorem dynBlockWriteChainBody_spec {w : ℕ} {mb : DynBlockModel}
    {st stA : DynBlockState w} {i x : ℕ}
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w)
    (hdrain0 : 4 * oldDrainQ st ≤ dynFreeBlocks st ∧
      oldDrainQ st + curChains st + 216 * w ≤ 8 * dynFreeBlocks st)
    (hstA_cases :
      (stA.useChain = false ∧ DynBlockRep w mb stA ∧ dynBlockPot w stA ≤ dynBlockPot w st) ∨
      (stA.useChain = true ∧ stA.fullInit = false ∧ ChainCoreRep w mb stA ∧
        stA.numBlocks = st.numBlocks ∧ dynFreeBlocks stA = dynFreeBlocks st ∧
        2 ≤ dynFreeBlocks stA ∧ dynBlockPot w stA ≤ dynBlockPot w st + 2080 ∧
        ((dynFreeBlocks st ≤ 32 * w ∧ stA.bvBase = stA.threshold ∧ stA.bvEnd = stA.numBlocks ∧
            oldDrainQ stA + curChains stA + 8 ≤ oldDrainQ st + curChains st ∧
            (oldDrainQ stA + 8 ≤ oldDrainQ st ∨ oldDrainQ stA = 0)) ∨
          (32 * w < dynFreeBlocks st ∧
            (oldDrainQ stA + 4 ≤ oldDrainQ st ∨ oldDrainQ stA = 0))))) :
    let st' := dynBlockWriteChainBody stA i x
    DynBlockRep w (dynBlockStep mb (.write i x)).1 st' ∧
    400 + dynBlockPot w st' ≤ 3100 + dynBlockPot w st := by
  unfold dynBlockWriteChainBody
  rcases hstA_cases with ⟨hucA, hrepA, hpotA⟩ |
      ⟨hucA, hfullA, hcoreA, hNA, hfrA, hfr2A, hpotA, hzoneA⟩
  · -- Mode switched out of `chain`.
    by_cases hfa : stA.fullInit = true
    · rw [ite_eq_left_iff.mpr fun hn => absurd hfa hn]
      obtain ⟨hrep', hpot'⟩ := fullInit_write_rep hrepA hfa hi hx
      exact ⟨hrep', by omega⟩
    · have hfaf : stA.fullInit = false := Bool.eq_false_iff.mpr hfa
      rw [ite_eq_right_iff.mpr fun ht => absurd ht hfa,
        ite_eq_left_iff.mpr fun hn => absurd (by simp [hucA]) hn]
      obtain ⟨hrep', hpot'⟩ := dynBlockWriteBitvec_spec hrepA hfaf hucA hi hx
      exact ⟨hrep', by omega⟩
  · -- Still in Mode `chain`.
    rw [ite_eq_right_iff.mpr (by rw [hfullA]; simp),
      ite_eq_right_iff.mpr (by rw [hucA]; simp)]
    set B := i / dynBlockLayout.b
    set off := i % dynBlockLayout.b
    have hB_ltA : B < stA.numBlocks :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [hcoreA.hN]; exact hi)
    by_cases hBt : B < stA.threshold
    · simp only [hBt, ↓reduceIte]
      cases h10B : isBv10Written stA B with
      | true =>
        -- Case 1: `B < t`, `bv10`-written.
        simp only [↓reduceIte]
        set B_u := stA.mem (dynBlockLayout.ptrAddr B)
        have h10_0 := h10B
        simp only [isBv10Written_eq] at h10_0; rw [decide_eq_true_iff] at h10_0
        obtain ⟨_, hBu_ge, hBu_bb, hBu_be, hBu_10, hBu_bk⟩ := h10_0
        have hBu_n01 : stA.bvBase ≤ B_u → B_u < stA.bvEnd →
            stA.bv01.testBit (B_u - stA.bvBase) = false := fun _ _ =>
          (hcoreA.hbv10_wf.1 B_u hBu_ge hBu_be hBu_10).1
        have hp := acquireFreshWritten_spec hcoreA hfr2A hBu_ge hBu_n01
        set res := acquireFreshWritten stA B_u
        set st2 := res.1; set B_new := res.2.1; set hit := res.2.2
        change AcquireFreshPost w mb stA B_u st2 B_new hit at hp
        cases hhit : hit with
        | true =>
          simp only [↓reduceIte]
          rw [hhit] at hp
          have hcore2 : ChainCoreRep w mb st2 :=
            chainCoreRep_of_sgStoreInv hp.hinv (hp.hN.trans hcoreA.hN)
              (hp.hinit.trans hcoreA.hinit) hp.hinit_bd hp.ht_lt
              (fun j hj => hp.hread j hj (Or.inl rfl))
              hp.hbv_win hp.hbv01_birth hp.hbv10_wf hp.hchain_ver
          have hbh := hp.hbv10_target_hit rfl hBu_bb hBu_be hBu_10
          rw [hBu_bk] at hbh
          have hcore3 := writePlainCell_core hcore2 hi hx
            (Or.inl ⟨by have := hp.ht_ge; omega, hbh.1, hbh.2⟩)
          refine ⟨close_write_drain hcore3 hdrain0 hfrA
            (by change dynFreeBlocks stA ≤ dynFreeBlocks st2 + 1; have := hp.hfree; omega)
            (by change oldDrainQ st2 ≤ oldDrainQ stA; exact hp.hod_le) ?_, by
              change 400 + dynBlockPot w st2 ≤ _; have := hp.hpot; omega⟩
          rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
          · exact Or.inl ⟨hdz, hsumA, hodA,
              by change curChains st2 ≤ curChains stA; exact hp.hcur_le⟩
          · exact Or.inr ⟨hbig, hodA⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hhit] at hp
          have hcore3 := relocateBv10AndWrite_core hcoreA hi hx hBt h10B rfl hp
          refine ⟨close_write_drain hcore3 hdrain0 hfrA
            (by change dynFreeBlocks stA ≤ dynFreeBlocks st2 + 1; have := hp.hfree; omega)
            (by change oldDrainQ st2 ≤ oldDrainQ stA; exact hp.hod_le) ?_, by
              change 400 + dynBlockPot w st2 ≤ _; have := hp.hpot; omega⟩
          rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
          · exact Or.inl ⟨hdz, hsumA, hodA,
              by change curChains st2 ≤ curChains stA; exact hp.hcur_le⟩
          · exact Or.inr ⟨hbig, hodA⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlw : lookupSgWritten stA B with
        | none =>
          -- Case 2: `B < t`, plain written block.
          dsimp only
          have hcore3 := writePlainCell_core hcoreA hi hx (Or.inl ⟨hBt, h10B, hlw⟩)
          refine ⟨close_write_drain hcore3 hdrain0 hfrA
            (by change dynFreeBlocks stA ≤ dynFreeBlocks stA + 1; omega)
            (by change oldDrainQ stA ≤ oldDrainQ stA; exact le_rfl) ?_, by
              change 400 + dynBlockPot w stA ≤ _; omega⟩
          rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
          · exact Or.inl ⟨hdz, hsumA, hodA, le_rfl⟩
          · exact Or.inr ⟨hbig, hodA⟩
        | some val =>
          rcases val with ⟨sgId, s, e, B_u⟩
          dsimp only
          obtain ⟨hsgA, hvA, hpA⟩ :=
            (chainCore_lookupSgWritten_some_iff hcoreA B sgId s e B_u).mp hlw
          by_cases hcond :
              isChainLive stA e.ver B_u = true ∧ stA.threshold ≤ B_u ∧ B_u < stA.numBlocks
          · -- Case 3: `B < t`, live `S`-written block.
            simp only [hcond, and_self, ↓reduceIte]
            have hluA : lookupSgUnwritten stA B_u = some (sgId, s, e, B) :=
              (chainCore_lookupSgUnwritten_some_iff hcoreA B_u sgId s e B).mpr
                ⟨hsgA, hvA, hpA, hcond.1⟩
            have hBu_n01 : stA.bvBase ≤ B_u → B_u < stA.bvEnd →
                stA.bv01.testBit (B_u - stA.bvBase) = false := fun h1 h2 =>
              (((hcoreA.hchain_wf sgId e s B_u hsgA hvA).2.2.2.2.2 hcond.1).2.2.2.2.1 h1 h2).1
            have hp := acquireFreshWritten_spec hcoreA hfr2A hcond.2.1 hBu_n01
            set res := acquireFreshWritten stA B_u
            set st2 := res.1; set B_new := res.2.1; set hit := res.2.2
            change AcquireFreshPost w mb stA B_u st2 B_new hit at hp
            cases hhit : hit with
            | true =>
              simp only [↓reduceIte]
              rw [hhit] at hp
              have hcore2 : ChainCoreRep w mb st2 :=
                chainCoreRep_of_sgStoreInv hp.hinv (hp.hN.trans hcoreA.hN)
                  (hp.hinit.trans hcoreA.hinit) hp.hinit_bd hp.ht_lt
                  (fun j hj => hp.hread j hj (Or.inl rfl))
                  hp.hbv_win hp.hbv01_birth hp.hbv10_wf hp.hchain_ver
              have hsh := hp.hsg_target_hit rfl sgId s e B hluA
              have hcore3 := writePlainCell_core hcore2 hi hx
                (Or.inl ⟨by have := hp.ht_ge; omega, hsh.1, hsh.2⟩)
              refine ⟨close_write_drain hcore3 hdrain0 hfrA
                (by change dynFreeBlocks stA ≤ dynFreeBlocks st2 + 1; have := hp.hfree; omega)
                (by change oldDrainQ st2 ≤ oldDrainQ stA; exact hp.hod_le) ?_, by
                  change 400 + dynBlockPot w st2 ≤ _; have := hp.hpot; omega⟩
              rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
              · exact Or.inl ⟨hdz, hsumA, hodA,
                  by change curChains st2 ≤ curChains stA; exact hp.hcur_le⟩
              · exact Or.inr ⟨hbig, hodA⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hhit] at hp
              obtain ⟨id2, s2, eCur, hlu2, _, hlw2, his10_B2, hnew_ne_B⟩ :=
                (hp.hsg_target_miss rfl).2 sgId s e B hluA
              rw [hlw2]; dsimp only
              obtain ⟨hcore3, hfr3, hod3, hcur3, hpot3⟩ :=
                relocateSgAndWrite_core hcoreA hi hx hBt h10B hlw hcond.1 hp hlu2 hlw2
                  his10_B2 hnew_ne_B
              refine ⟨close_write_drain hcore3 hdrain0 hfrA
                (by rw [hfr3]; have := hp.hfree; omega)
                (by rw [hod3]; exact hp.hod_le) ?_,
                by rw [hpot3]; have := hp.hpot; omega⟩
              rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
              · exact Or.inl ⟨hdz, hsumA, hodA, by rw [hcur3]; exact hp.hcur_le⟩
              · exact Or.inr ⟨hbig, hodA⟩
          · -- Case 4: `B < t`, dead `S`-written block (`deleteFromSg` + `initBlockMem` + `update`).
            simp only [hcond, ↓reduceIte]
            have hdead : isChainLive stA e.ver B_u = false := by
              cases hl : isChainLive stA e.ver B_u with
              | false => rfl
              | true =>
                obtain ⟨h1, h2, _⟩ := (hcoreA.hchain_wf sgId e s B_u hsgA hvA).2.2.2.2.2 hl
                exact absurd ⟨hl, h1, h2⟩ hcond
            have hmem_act : sgId ∈ allActiveSgIds stA :=
              (hcoreA.hchain_inv.2.1 sgId).mpr (by rw [hsgA]; rfl)
            have hd := deleteFromSg_spec (sgStoreInv_of_chainCoreRep hcoreA) hmem_act hsgA hvA
            obtain ⟨hcoreD, _, htD, _, _, _, _, hodD, hcurD, _, _, hfrD, hpotD⟩ :=
              initBlockMem_after_dead_delete hcoreA hsgA hvA hdead hd
            set stD := deleteFromSg stA sgId s
            set stI : DynBlockState w := { stD with mem := initBlockMem stD.mem B stD.initVal }
            rw [hpA] at hcoreD htD hodD hcurD hfrD hpotD
            have h10fI : isBv10Written stI B = false := by
              simp only [isBv10Written_eq]; dsimp only [stI]; rw [decide_eq_false_iff_not]
              rintro ⟨_, h2, _, h4, h5, h6⟩
              have hBu_ne : initBlockMem stD.mem B stD.initVal (dynBlockLayout.ptrAddr B) ≠ B :=
                by omega
              rw [initBlockMem_ne (by rw [ptrAddr_div]; exact hBu_ne), hd.hptr] at h6
              exact (hcoreA.hchain_wf sgId e s B_u hsgA hvA).2.2.2.1 _
                (by rw [← hd.ht]; exact h2) (by rw [← hd.hbe]; exact h4)
                (by rw [← hd.hbv10, ← hd.hbb]; exact h5) (h6.trans hpA.symm)
            have hlwI : lookupSgWritten stI B = none :=
              (chainCore_lookupSgWritten_none_iff hcoreD B).mpr fun id' e' s' Bu' hsg' hv' hp' =>
                (sgStore_lookupSgWritten_none_iff hd.hinv B).mp (hpA ▸ hd.hlw_Bw)
                  id' e' s' Bu' hsg' hv' hp'
            have hcore3 := writePlainCell_core hcoreD hi hx
              (Or.inl ⟨by rw [htD]; exact hBt, h10fI, hlwI⟩)
            have hpot_d : dynBlockPot w stD ≤ dynBlockPot w stA := by
              have := hd.hpot; split_ifs at this <;> omega
            have hcur_d : curChains stD = curChains stA := by
              have hne_v : e.ver ≠ stA.vCur := fun heq => by
                simp only [isChainLive_eq] at hdead; simp [heq] at hdead
              have hle_v : e.ver ≤ stA.vCur := by
                have hm := (mem_allActiveSgIds_iff stA sgId).mp hmem_act
                rcases hm with ⟨v, hv, hvs⟩ | hcf | hlat
                · obtain ⟨e0, he0, _, hv0, _⟩ :=
                    (hcoreA.hchain_inv.2.2.2.2.2.2.2.2.2.1 v hv).2 sgId hvs
                  rw [hsgA] at he0; cases he0; omega
                · obtain ⟨e0, he0, _, hv0, _⟩ :=
                    hcoreA.hchain_inv.2.2.2.2.2.2.2.2.2.2.2.1 sgId hcf
                  rw [hsgA] at he0; cases he0; omega
                · obtain ⟨e0, he0, _, hv0, _, _⟩ :=
                    hcoreA.hchain_inv.2.2.2.2.2.2.2.2.2.2.2.2 sgId hlat
                  rw [hsgA] at he0; cases he0; omega
              exact (hd.hold_branch (by omega)).2.1
            refine ⟨close_write_drain hcore3 hdrain0 hfrA
              (by change dynFreeBlocks stA ≤ dynFreeBlocks stI + 1; rw [hfrD, hd.hfree]; omega)
              (by change oldDrainQ stI ≤ oldDrainQ stA; rw [hodD]; exact hd.hod_le) ?_,
              by change 400 + dynBlockPot w stI ≤ _; rw [hpotD]; omega⟩
            rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
            · exact Or.inl ⟨hdz, hsumA, hodA,
                by change curChains stI ≤ curChains stA; rw [hcurD, hcur_d]⟩
            · exact Or.inr ⟨hbig, hodA⟩
    · -- `B ≥ stA.threshold`.
      have hBge : stA.threshold ≤ B := by omega
      simp only [hBt, ↓reduceIte]
      by_cases h01 : stA.bvBase ≤ B ∧ B < stA.bvEnd ∧ stA.bv01.testBit (B - stA.bvBase) = true
      · -- Case 5: `B ≥ t`, `bv01` set.
        simp only [h01, and_self, ↓reduceIte]
        have hcore3 := writePlainCell_core hcoreA hi hx (Or.inr ⟨hBge, h01.1, h01.2.1, h01.2.2⟩)
        refine ⟨close_write_drain hcore3 hdrain0 hfrA
          (by change dynFreeBlocks stA ≤ dynFreeBlocks stA + 1; omega)
          (by change oldDrainQ stA ≤ oldDrainQ stA; exact le_rfl) ?_,
          by change 400 + dynBlockPot w stA ≤ _; omega⟩
        rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
        · exact Or.inl ⟨hdz, hsumA, hodA, le_rfl⟩
        · exact Or.inr ⟨hbig, hodA⟩
      · simp only [h01, ↓reduceIte]
        by_cases h10 : stA.bvBase ≤ B ∧ B < stA.bvEnd ∧ stA.bv10.testBit (B - stA.bvBase) = true
        · -- Case 6: `B ≥ t`, `bv10` set.
          simp only [h10, and_self, ↓reduceIte]
          obtain ⟨h01f, hltw, _⟩ := hcoreA.hbv10_wf.1 B hBge h10.2.1 h10.2.2
          have hcore3 := writeChainedDataCell_core hcoreA hi hx hBge hltw
            (Or.inl ⟨h10.1, h10.2.1, h01f, h10.2.2, rfl⟩)
          refine ⟨close_write_drain hcore3 hdrain0 hfrA
            (by change dynFreeBlocks stA ≤ dynFreeBlocks stA + 1; omega)
            (by change oldDrainQ stA ≤ oldDrainQ stA; exact le_rfl) ?_,
            by change 400 + dynBlockPot w stA ≤ _; omega⟩
          rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
          · exact Or.inl ⟨hdz, hsumA, hodA, le_rfl⟩
          · exact Or.inr ⟨hbig, hodA⟩
        · simp only [h10, ↓reduceIte]
          cases hlu : lookupSgUnwritten stA B with
          | some val =>
            -- Case 7: `B ≥ t`, live `S`-chained.
            rcases val with ⟨id, s, e, B_w⟩
            dsimp only
            obtain ⟨hsg, hv, hp', _⟩ :=
              (chainCore_lookupSgUnwritten_some_iff hcoreA B id s e B_w).mp hlu
            have hltw := (hcoreA.hchain_wf id e s B hsg hv).1
            rw [hp'] at hltw
            have hcore3 := writeChainedDataCell_core hcoreA hi hx hBge hltw
              (Or.inr ⟨h01, h10, id, s, e, hlu⟩)
            refine ⟨close_write_drain hcore3 hdrain0 hfrA
              (by change dynFreeBlocks stA ≤ dynFreeBlocks stA + 1; omega)
              (by change oldDrainQ stA ≤ oldDrainQ stA; exact le_rfl) ?_,
              by change 400 + dynBlockPot w stA ≤ _; omega⟩
            rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
            · exact Or.inl ⟨hdz, hsumA, hodA, le_rfl⟩
            · exact Or.inr ⟨hbig, hodA⟩
          | none =>
            -- Case 8: `B ≥ t`, `00` unwritten block.
            dsimp only
            have hB_n01 : stA.bvBase ≤ B → B < stA.bvEnd →
                stA.bv01.testBit (B - stA.bvBase) = false := fun h1 h2 => by
              cases hb : stA.bv01.testBit (B - stA.bvBase) with
              | false => rfl
              | true => exact absurd ⟨h1, h2, hb⟩ h01
            have hp := acquireFreshWritten_spec hcoreA hfr2A hBge hB_n01
            set res := acquireFreshWritten stA B
            set st2 := res.1; set B_new := res.2.1; set hit := res.2.2
            change AcquireFreshPost w mb stA B st2 B_new hit at hp
            cases hhit : hit with
            | true =>
              simp only [↓reduceIte]
              rw [hhit] at hp
              have hcore2 : ChainCoreRep w mb st2 :=
                chainCoreRep_of_sgStoreInv hp.hinv (hp.hN.trans hcoreA.hN)
                  (hp.hinit.trans hcoreA.hinit) hp.hinit_bd hp.ht_lt
                  (fun j hj => hp.hread j hj (Or.inl rfl))
                  hp.hbv_win hp.hbv01_birth hp.hbv10_wf hp.hchain_ver
              have hBeq := (hp.hhit_true rfl).1
              have hcore3 := writePlainCell_core hcore2 hi hx
                (Or.inl ⟨by change B < st2.threshold; rw [← hBeq]; exact hp.hBf_lt,
                  by change isBv10Written st2 B = false; rw [← hBeq]; exact hp.hBf_n10,
                  by change lookupSgWritten st2 B = none; rw [← hBeq]; exact hp.hBf_nsg⟩)
              refine ⟨close_write_drain hcore3 hdrain0 hfrA
                (by change dynFreeBlocks stA ≤ dynFreeBlocks st2 + 1; have := hp.hfree; omega)
                (by change oldDrainQ st2 ≤ oldDrainQ stA; exact hp.hod_le) ?_,
                by change 400 + dynBlockPot w st2 ≤ _; have := hp.hpot; omega⟩
              rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
              · exact Or.inl ⟨hdz, hsumA, hodA,
                  by change curChains st2 ≤ curChains stA; exact hp.hcur_le⟩
              · exact Or.inr ⟨hbig, hodA⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hhit] at hp
              by_cases hwin2 : st2.bvBase ≤ B ∧ B < st2.bvEnd
              · simp only [hwin2, and_self, ↓reduceIte]
                obtain ⟨hcore3, hfr3, hod3, hcur3, hpot3⟩ :=
                  createBv10Chain_core hcoreA hi hx hBge h01 h10 hlu hp hwin2
                refine ⟨close_write_drain hcore3 hdrain0 hfrA
                  (by rw [hfr3]; have := hp.hfree; omega)
                  (by rw [hod3]; exact hp.hod_le) ?_,
                  by rw [hpot3]; have := hp.hpot; omega⟩
                rcases hzoneA with ⟨hdz, _, _, hsumA, hodA⟩ | ⟨hbig, hodA⟩
                · exact Or.inl ⟨hdz, hsumA, hodA, by rw [hcur3]; exact hp.hcur_le⟩
                · exact Or.inr ⟨hbig, hodA⟩
              · simp only [hwin2, ↓reduceIte]
                obtain ⟨hcore4, hfr4, hod4, _, hpot4⟩ :=
                  createSgChain_core hcoreA hi hx hBge h01 h10 hlu hp hwin2
                set res3 := insertIntoLatest st2 B B_new
                set st4 : DynBlockState w :=
                  { res3.1 with
                      mem := createChainMem res3.1.mem B_new B res3.1.initVal off x
                        true res3.2.1 res3.2.2 }
                change ChainCoreRep w _ st4 at hcore4
                change dynFreeBlocks st4 = dynFreeBlocks st2 at hfr4
                change oldDrainQ st4 = oldDrainQ st2 at hod4
                change dynBlockPot w st4 ≤ dynBlockPot w st2 + 600 at hpot4
                change DynBlockRep w _ st4 ∧ 400 + dynBlockPot w st4 ≤ 3100 + dynBlockPot w st
                refine ⟨close_write_drain hcore4 hdrain0 hfrA
                  (by rw [hfr4]; have := hp.hfree; omega)
                  (by rw [hod4]; exact hp.hod_le) ?_,
                  by have := hp.hpot; omega⟩
                rcases hzoneA with ⟨hdz, hbbA, hbeA, _, _⟩ | ⟨hbig, hodA⟩
                · exfalso
                  obtain ⟨hbb2, hbe2⟩ := hp.hwin_full ⟨hbbA, hbeA⟩
                  exact hwin2 ⟨by omega, by rw [hbe2]; exact hB_ltA⟩
                · exact Or.inr ⟨hbig, hodA⟩

private theorem dynBlockWriteChain_eq_body {w : ℕ} (st : DynBlockState w) (i x : ℕ) :
    dynBlockWriteChain st i x =
      dynBlockWriteChainBody
        (if dynFreeBlocks st ≤ 32 * w then
          finalizeDrainIfEmpty (drainChainsToBv10 8 (alignBvToWindow st))
        else cleanOldChains 4 st) i x := rfl

/-- Complete correctness and `O(1)` amortized potential bound for `dynBlockWriteChain`. -/
theorem dynBlockWriteChain_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {i x : ℕ} (hrep : DynBlockRep w mb st) (huc : st.useChain = true)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w) :
    let st' := dynBlockWriteChain st i x
    DynBlockRep w (dynBlockStep mb (.write i x)).1 st' ∧
    400 + dynBlockPot w st' ≤ 3100 + dynBlockPot w st := by
  dsimp only
  rw [dynBlockWriteChain_eq_body]
  have hcore := chainCoreRep_of_rep hrep huc
  have hdrain0 := hrep.hchain_drain huc
  have hw13 := chainCore_w_ge hcore
  -- Step 1: Analyze `stA`.
  set stA : DynBlockState w :=
    if dynFreeBlocks st ≤ 32 * w then
      finalizeDrainIfEmpty (drainChainsToBv10 8 (alignBvToWindow st))
    else
      cleanOldChains 4 st
  have hstA_cases :
      (stA.useChain = false ∧ DynBlockRep w mb stA ∧ dynBlockPot w stA ≤ dynBlockPot w st) ∨
      (stA.useChain = true ∧ stA.fullInit = false ∧ ChainCoreRep w mb stA ∧
        stA.numBlocks = st.numBlocks ∧ dynFreeBlocks stA = dynFreeBlocks st ∧
        2 ≤ dynFreeBlocks stA ∧ dynBlockPot w stA ≤ dynBlockPot w st + 2080 ∧
        ((dynFreeBlocks st ≤ 32 * w ∧ stA.bvBase = stA.threshold ∧ stA.bvEnd = stA.numBlocks ∧
            oldDrainQ stA + curChains stA + 8 ≤ oldDrainQ st + curChains st ∧
            (oldDrainQ stA + 8 ≤ oldDrainQ st ∨ oldDrainQ stA = 0)) ∨
          (32 * w < dynFreeBlocks st ∧
            (oldDrainQ stA + 4 ≤ oldDrainQ st ∨ oldDrainQ stA = 0)))) := by
    by_cases hdz : dynFreeBlocks st ≤ 32 * w
    · have hstA_eq : stA = finalizeDrainIfEmpty (drainChainsToBv10 8 (alignBvToWindow st)) := by
        dsimp only [stA]; simp only [hdz, ↓reduceIte]
      have hwin_le : st.numBlocks - st.threshold ≤ 64 * w := by
        have h01_le := activeBv01Count_le hrep
        simp only [dynFreeBlocks_eq] at hdz; omega
      obtain ⟨hcore1, hbb1, hbe1, ht1, hN1, hfr1, hpot1, hod1, hcc1⟩ :=
        alignBvToWindow_core_spec hcore hwin_le
      obtain ⟨hcore2, hN2, ht2, hbb2, hbe2, _, _, hfr2, hpot2, hprog2⟩ :=
        drainChainsToBv10_spec 8 (alignBvToWindow st) hcore1 ⟨hbb1, hbe1⟩
      have hwin2 : (drainChainsToBv10 8 (alignBvToWindow st)).numBlocks -
          (drainChainsToBv10 8 (alignBvToWindow st)).threshold ≤ 64 * w := by
        rw [hN2, ht2, hN1, ht1]; exact hwin_le
      rcases finalizeDrainIfEmpty_spec hcore2 hbb2 hbe2 hwin2 with ⟨hucA, hrepA, hpotA⟩ |
          ⟨heqA, hposA⟩
      · left; rw [hstA_eq]; exact ⟨hucA, hrepA, by omega⟩
      · right; rw [hstA_eq, heqA]
        rcases hprog2 with ⟨hsum2, hod2⟩ | ⟨hz2, _⟩
        · exact ⟨hcore2.huc, hcore2.hfull, hcore2, hN2.trans hN1, hfr2.trans hfr1, by omega,
            by omega, Or.inl ⟨hdz, hbb2, hbe2, by omega, by rw [← hod1]; exact hod2⟩⟩
        · omega
    · have hstA_eq : stA = cleanOldChains 4 st := by dsimp only [stA]; simp only [hdz, ↓reduceIte]
      obtain ⟨hcoreA, hNA, _, _, _, _, _, hfrA, _, hodA, hpotA⟩ := cleanOldChains_spec 4 st hcore
      right; rw [hstA_eq]
      exact ⟨hcoreA.huc, hcoreA.hfull, hcoreA, hNA, hfrA, by omega, by omega,
        Or.inr ⟨by omega, hodA⟩⟩
  exact dynBlockWriteChainBody_spec (st := st) (stA := stA) hi hx hdrain0 hstA_cases

/-- Unified specification of `dynBlockExecStep w st (.write i x)` across Modes 1, 2, and 3. -/
theorem dynBlockExecStep_write_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {i x : ℕ} (hrep : DynBlockRep w mb st)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w) :
    let r := dynBlockExecStep w st (.write i x)
    DynBlockRep w (dynBlockStep mb (.write i x)).1 r.1 ∧
    r.2.1 = (dynBlockStep mb (.write i x)).2 ∧
    r.2.2 + dynBlockPot w r.1 ≤ 3100 + dynBlockPot w st := by
  simp only [dynBlockExecStep_write]
  by_cases hf : st.fullInit = true
  · rw [ite_eq_left_iff.mpr fun hn => absurd hf hn]
    obtain ⟨hrep', hpot'⟩ := fullInit_write_rep hrep hf hi hx
    exact ⟨hrep', trivial, by dsimp only; omega⟩
  · have hff : st.fullInit = false := Bool.eq_false_iff.mpr hf
    rw [ite_eq_right_iff.mpr fun ht => absurd ht hf]
    by_cases hu : st.useChain = true
    · rw [ite_eq_right_iff.mpr (by rw [hu]; simp)]
      obtain ⟨hrep', hpot'⟩ := dynBlockWriteChain_spec hrep hu hi hx
      exact ⟨hrep', trivial, hpot'⟩
    · have huf : st.useChain = false := Bool.eq_false_iff.mpr hu
      rw [ite_eq_left_iff.mpr (by rw [huf]; simp)]
      obtain ⟨hrep', hpot'⟩ := dynBlockWriteBitvec_spec hrep hff huf hi hx
      exact ⟨hrep', trivial, by dsimp only; omega⟩

end Papers.arxiv_1803_09675
