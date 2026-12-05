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

public import Papers.arxiv_1803_09675.DynamicBlockInitInc
import Mathlib.Tactic.Linarith

/-!
# Mode `bitvec` Frontier Advancement and Write Correctness

This module proves full representation preservation, logical correctness, and non-increasing
potential for Mode `bitvec` `advanceBitvecOnce` and `dynBlockWriteBitvec`.

## Main definitions

* `BvModeState`: Mode `bitvec` invariant parametrized by birth-time slack `slack ∈ {0, 1, 2}`.

## Main results

* `advanceBitvecOnce_spec`: advances `threshold` by 1, increments `slack`, preserves logical
  values, and never increases `dynBlockPot`.
* `dynBlockWriteBitvec_spec`: full correctness & potential bound for Mode `bitvec` `write`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Block-Division & `BvModeState` Helpers -/

theorem ptrAddr_div (B : ℕ) : dynBlockLayout.ptrAddr B / dynBlockLayout.b = B := by
  simp only [BlockLayout.ptrAddr_eq, BlockLayout.cell_eq, dynBlockLayout_b]
  rw [Nat.mul_comm B 4096, Nat.mul_add_div (by decide)]
  omega

theorem chainedDataAddr_div_mem {B_w B_u r : ℕ} (hne : B_w ≠ B_u)
    (hr : r < dynBlockLayout.b) :
    dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B_w ∨
    dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B_u := by
  have hre := dynBlockLayout.chained_rearrangement hne
  rcases hre.2.1 ⟨r, hr⟩ with ⟨o, ho, heq⟩ | ⟨o, ho, heq⟩
  · left; rw [heq]; simp only [BlockLayout.cell_eq, dynBlockLayout_b] at ho ⊢
    rw [Nat.mul_comm _ 4096, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ho, Nat.add_zero]
  · right; rw [heq]; simp only [BlockLayout.cell_eq, dynBlockLayout_b] at ho ⊢
    rw [Nat.mul_comm _ 4096, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ho, Nat.add_zero]

theorem lt_mul_of_div_lt {i N : ℕ} (h : i / dynBlockLayout.b < N) :
    i < N * dynBlockLayout.b :=
  (Nat.div_lt_iff_lt_mul (by decide)).mp h

/-- Mode-`bitvec` invariant parametrized by birth-time slack `slack` (`slack = 2` matches
`DynBlockRep` in Mode `bitvec`; `slack = 0` holds right after setting one new `bv01` bit). -/
structure BvModeState (w slack : ℕ) (mb : DynBlockModel) (st : DynBlockState w) : Prop where
  hN : st.numBlocks = mb.numBlocks
  hinit : st.initVal = mb.initVal
  hinit_bd : st.initVal < 2 ^ w
  hfull : st.fullInit = false
  huc : st.useChain = false
  ht_lt : st.threshold < st.numBlocks
  hN_bd : st.numBlocks * dynBlockLayout.b < 2 ^ w
  hmem_bd : ∀ a, st.mem a < 2 ^ w
  hread : ∀ i < st.numBlocks * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i
  hbvBase : st.bvBase = st.threshold
  hbvEnd : st.bvEnd = st.numBlocks
  hwin : st.numBlocks - st.threshold ≤ 64 * w
  hbvz : ∀ k, st.numBlocks - st.threshold ≤ k →
    st.bv01.testBit k = false ∧ st.bv10.testBit k = false
  hclean : st.verDict = VerDictState.empty 3 w ∧ st.vCur = 0 ∧
    (∀ id, st.sgMap id = none) ∧ st.nextSgId = 0 ∧ st.freeSgIds = [] ∧
    st.latestSg = none ∧ st.curFull = [] ∧ (∀ v, st.verSgs v = []) ∧
    (∀ v, st.verChainCnt v = 0)
  hbirth : ∃ birth : ℕ → ℕ,
    (∀ B, st.threshold ≤ B → B < st.numBlocks → st.bv01.testBit (B - st.threshold) = true →
      birth B + slack ≤ st.threshold ∧ B < birth B + 64 * w) ∧
    (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.numBlocks →
      st.bv01.testBit (B₁ - st.threshold) = true →
      st.threshold ≤ B₂ → B₂ < st.numBlocks →
      st.bv01.testBit (B₂ - st.threshold) = true →
      B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)
  hbv10_wf :
    (∀ B_u, st.threshold ≤ B_u → B_u < st.numBlocks →
      st.bv10.testBit (B_u - st.threshold) = true →
      st.bv01.testBit (B_u - st.threshold) = false ∧
      let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
      B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
    (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.numBlocks →
      st.bv10.testBit (B₁ - st.threshold) = true →
      st.threshold ≤ B₂ → B₂ < st.numBlocks →
      st.bv10.testBit (B₂ - st.threshold) = true →
      st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)

theorem bvModeState_of_rep {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hfull : st.fullInit = false) (huc : st.useChain = false) :
    BvModeState w 2 mb st := by
  have hm := hrep.hmode_bv hfull huc
  have hw := hrep.hbv_win hfull
  have h10 := hrep.hbv10_wf hfull
  have hb := hrep.hbv01_birth hfull
  refine
    { hN := hrep.hN, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
      hfull := hfull, huc := huc, ht_lt := hm.1, hN_bd := hrep.hN_bd,
      hmem_bd := hrep.hmem_bd, hread := hrep.hread,
      hbvBase := hm.2.1, hbvEnd := hm.2.2.1, hwin := hm.2.2.2.1,
      hbvz := by rw [hm.2.1, hm.2.2.1] at hw; exact hw.2.2.2.2,
      hclean := hm.2.2.2.2,
      hbirth := by rw [hm.2.1, hm.2.2.1] at hb; exact hb,
      hbv10_wf := by rw [hm.2.1, hm.2.2.1] at h10; exact h10 }

theorem rep_of_bvModeState {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : BvModeState w 2 mb st) : DynBlockRep w mb st where
  hN := h.hN
  hinit := h.hinit
  hinit_bd := h.hinit_bd
  ht_le := le_of_lt h.ht_lt
  hN_bd := h.hN_bd
  hmem_bd := h.hmem_bd
  hread := h.hread
  hmode_full := fun hf => by rw [h.hfull] at hf; simp at hf
  hmode_bv := fun _ _ => ⟨h.ht_lt, h.hbvBase, h.hbvEnd, h.hwin, h.hclean⟩
  hbv_win := fun _ => by
    rw [h.hbvBase, h.hbvEnd]
    exact ⟨le_rfl, le_of_lt h.ht_lt, le_rfl, h.hwin, h.hbvz⟩
  hbv01_birth := fun _ => by rw [h.hbvBase, h.hbvEnd]; exact h.hbirth
  hbv10_wf := fun _ => by rw [h.hbvBase, h.hbvEnd]; exact h.hbv10_wf
  hchain_ver := fun hc => by rw [h.huc] at hc; simp at hc
  hchain_inv := fun hc => by rw [h.huc] at hc; simp at hc
  hchain_wf := fun hc => by rw [h.huc] at hc; simp at hc
  hchain_drain := fun hc => by rw [h.huc] at hc; simp at hc

private theorem bvMode_isBv10Written_iff {w slack : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : BvModeState w slack mb st) (B_w : ℕ) :
    isBv10Written st B_w = true ↔
      ∃ B_u, st.threshold ≤ B_u ∧ B_u < st.numBlocks ∧
        st.bv10.testBit (B_u - st.threshold) = true ∧
        st.mem (dynBlockLayout.ptrAddr B_u) = B_w := by
  simp only [isBv10Written_eq]
  rw [h.hbvBase, h.hbvEnd]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h2, _, h4, h5, h6⟩
    exact ⟨st.mem (dynBlockLayout.ptrAddr B_w), h2, h4, h5, h6⟩
  · rintro ⟨B_u, h2, h4, h5, h6⟩
    obtain ⟨_, hlt, hback⟩ := h.hbv10_wf.1 B_u h2 h4 h5
    rw [h6] at hlt hback
    rw [hback]
    exact ⟨hlt, h2, h2, h4, h5, h6⟩

private theorem bvMode_pot {w slack : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : BvModeState w slack mb st) :
    dynBlockPot w st = 40 * bvPopcount st.bv10 (st.numBlocks - st.threshold) := by
  obtain ⟨hvd, hvc, _, _, _, hlat, hcf, _, _⟩ := h.hclean
  simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, sgMissingSlots_eq, sgGoldNum_eq,
    curChains_eq, activeBv10Count_eq]
  rw [hvc, hlat, hcf, hvd, bitsetPopcount_empty, h.hbvBase, h.hbvEnd, Nat.sub_self,
    Nat.shiftRight_zero]
  simp

/-! ### Clean Read Evaluation Lemmas for Mode `bitvec` -/

private theorem bvRead_lt_bv10 {w : ℕ} {st : DynBlockState w} {i : ℕ}
    (hfull : st.fullInit = false) (hBt : i / dynBlockLayout.b < st.threshold)
    (h10 : isBv10Written st (i / dynBlockLayout.b) = true) :
    (dynBlockRead st i).1 = st.initVal := by
  simp only [dynBlockRead_eq]
  simp [hfull, hBt, h10]

private theorem bvRead_lt_plain {w : ℕ} {st : DynBlockState w} {i : ℕ}
    (hfull : st.fullInit = false) (huc : st.useChain = false)
    (hBt : i / dynBlockLayout.b < st.threshold)
    (h10 : isBv10Written st (i / dynBlockLayout.b) = false) :
    (dynBlockRead st i).1 = st.mem i := by
  simp only [dynBlockRead_eq]
  simp [hfull, hBt, h10, lookupSgWritten_of_useChain_false huc]

private theorem bvRead_ge_bv01 {w : ℕ} {st : DynBlockState w} {i : ℕ}
    (hfull : st.fullInit = false) (hbb : st.bvBase = st.threshold) (hbe : st.bvEnd = st.numBlocks)
    (hge : st.threshold ≤ i / dynBlockLayout.b) (hlt : i / dynBlockLayout.b < st.numBlocks)
    (h01 : st.bv01.testBit (i / dynBlockLayout.b - st.threshold) = true) :
    (dynBlockRead st i).1 = st.mem i := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, hbb, hbe, hge, hlt, h01]

private theorem bvRead_ge_bv10 {w : ℕ} {st : DynBlockState w} {i : ℕ}
    (hfull : st.fullInit = false) (hbb : st.bvBase = st.threshold) (hbe : st.bvEnd = st.numBlocks)
    (hge : st.threshold ≤ i / dynBlockLayout.b) (hlt : i / dynBlockLayout.b < st.numBlocks)
    (h01 : st.bv01.testBit (i / dynBlockLayout.b - st.threshold) = false)
    (h10 : st.bv10.testBit (i / dynBlockLayout.b - st.threshold) = true) :
    (dynBlockRead st i).1 =
      st.mem (dynBlockLayout.chainedDataAddr
        (st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)))
        (i / dynBlockLayout.b) (i % dynBlockLayout.b)) := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, hbb, hbe, hge, hlt, h01, h10]

private theorem bvRead_ge_00 {w : ℕ} {st : DynBlockState w} {i : ℕ}
    (hfull : st.fullInit = false) (huc : st.useChain = false)
    (hbb : st.bvBase = st.threshold) (hbe : st.bvEnd = st.numBlocks)
    (hge : st.threshold ≤ i / dynBlockLayout.b) (hlt : i / dynBlockLayout.b < st.numBlocks)
    (h01 : st.bv01.testBit (i / dynBlockLayout.b - st.threshold) = false)
    (h10 : st.bv10.testBit (i / dynBlockLayout.b - st.threshold) = false) :
    (dynBlockRead st i).1 = st.initVal := by
  simp only [dynBlockRead_eq]
  have hnot : ¬(i / dynBlockLayout.b < st.threshold) := by omega
  simp [hfull, hnot, hbb, hbe, hge, hlt, h01, h10, lookupSgUnwritten_of_useChain_false huc]

/-! ## Section 2: `advanceBitvecOnce` Correctness & Slack Increment -/

/-- Advancing `threshold` by 1 in Mode `bitvec` preserves logical values, never increases
`dynBlockPot`, and either enters Mode `full` (`t + 1 = N`, with `DynBlockRep`) or stays in
`BvModeState w (slack + 1) mb`. -/
theorem advanceBitvecOnce_spec {w slack : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : BvModeState w slack mb st) :
    let st' := advanceBitvecOnce st
    ((st'.fullInit = true ∧ DynBlockRep w mb st') ∨ BvModeState w (slack + 1) mb st') ∧
    dynBlockPot w st' ≤ dynBlockPot w st := by
  simp only [advanceBitvecOnce_eq]
  simp only [h.ht_lt, ↓reduceIte]
  set t := st.threshold
  set mem1 : ℕ → ℕ :=
    if st.bv01.testBit 0 then st.mem
    else if st.bv10.testBit 0 then
      let B_w := st.mem (dynBlockLayout.ptrAddr t)
      unchainBlockMem st.mem B_w t st.initVal
    else
      initBlockMem st.mem t st.initVal
  have hmem1_bd : ∀ a, mem1 a < 2 ^ w := fun a => by
    dsimp only [mem1]
    split_ifs
    · exact h.hmem_bd a
    · exact unchainBlockMem_bd h.hmem_bd h.hinit_bd a
    · exact initBlockMem_bd h.hmem_bd h.hinit_bd a
  have hmem1_t : ∀ i, i / dynBlockLayout.b = t → mem1 i = mb.val i := by
    intro i hiB
    have hiN : i < st.numBlocks * dynBlockLayout.b := lt_mul_of_div_lt (by rw [hiB]; exact h.ht_lt)
    have hr := h.hread i hiN
    have hsub : i / dynBlockLayout.b - st.threshold = 0 := by rw [hiB]; exact Nat.sub_self t
    dsimp only [mem1]
    cases h01 : st.bv01.testBit 0 with
    | true =>
      simp only [↓reduceIte]
      rw [bvRead_ge_bv01 h.hfull h.hbvBase h.hbvEnd (by rw [hiB]) (by rw [hiB]; exact h.ht_lt)
        (by rw [hsub]; exact h01)] at hr
      exact hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h10 : st.bv10.testBit 0 with
      | true =>
        simp only [↓reduceIte]
        rw [bvRead_ge_bv10 h.hfull h.hbvBase h.hbvEnd (by rw [hiB]) (by rw [hiB]; exact h.ht_lt)
          (by rw [hsub]; exact h01) (by rw [hsub]; exact h10), hiB] at hr
        rw [unchainBlockMem_unwritten hiB]
        exact hr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bvRead_ge_00 h.hfull h.huc h.hbvBase h.hbvEnd (by rw [hiB])
          (by rw [hiB]; exact h.ht_lt) (by rw [hsub]; exact h01) (by rw [hsub]; exact h10)] at hr
        rw [initBlockMem_eq hiB]
        exact hr
  have hmem1_other : ∀ a, a / dynBlockLayout.b ≠ t →
      (st.bv01.testBit 0 = false → st.bv10.testBit 0 = true →
        a / dynBlockLayout.b ≠ st.mem (dynBlockLayout.ptrAddr t)) →
      mem1 a = st.mem a := by
    intro a hat hneW
    dsimp only [mem1]
    cases h01 : st.bv01.testBit 0 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h10 : st.bv10.testBit 0 with
      | true =>
        simp only [↓reduceIte]
        exact unchainBlockMem_other hat (hneW h01 h10)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact initBlockMem_ne hat
  have hmem1_Bw : ∀ i, st.bv01.testBit 0 = false → st.bv10.testBit 0 = true →
      i / dynBlockLayout.b = st.mem (dynBlockLayout.ptrAddr t) → mem1 i = mb.val i := by
    intro i h01 h10 hiBw
    have h10t : st.bv10.testBit (t - st.threshold) = true := by simpa [t] using h10
    obtain ⟨_, hBwlt, _⟩ := h.hbv10_wf.1 t le_rfl h.ht_lt h10t
    have hiN : i < st.numBlocks * dynBlockLayout.b :=
      lt_mul_of_div_lt (by rw [hiBw]; exact lt_trans hBwlt h.ht_lt)
    have hr := h.hread i hiN
    have his10 : isBv10Written st (i / dynBlockLayout.b) = true := by
      rw [hiBw]; exact (bvMode_isBv10Written_iff h _).mpr ⟨t, le_rfl, h.ht_lt, h10t, rfl⟩
    rw [bvRead_lt_bv10 h.hfull (by rw [hiBw]; exact hBwlt) his10] at hr
    dsimp only [mem1]
    simp only [h01, Bool.false_eq_true, ↓reduceIte, h10]
    rw [unchainBlockMem_written (ne_of_lt hBwlt) hiBw]
    exact hr
  have hsurv_ptr : ∀ B_u, t + 1 ≤ B_u → B_u < st.numBlocks →
      st.bv10.testBit (B_u - t) = true →
      mem1 (dynBlockLayout.ptrAddr B_u) = st.mem (dynBlockLayout.ptrAddr B_u) ∧
      st.mem (dynBlockLayout.ptrAddr B_u) < t ∧
      mem1 (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr B_u))) = B_u ∧
      (st.bv01.testBit 0 = false → st.bv10.testBit 0 = true →
        st.mem (dynBlockLayout.ptrAddr B_u) ≠ st.mem (dynBlockLayout.ptrAddr t)) := by
    intro B_u h1 h2 h3
    obtain ⟨_, hBwlt, hback⟩ := h.hbv10_wf.1 B_u (by omega) h2 h3
    have hne_W : st.bv01.testBit 0 = false → st.bv10.testBit 0 = true →
        st.mem (dynBlockLayout.ptrAddr B_u) ≠ st.mem (dynBlockLayout.ptrAddr t) := by
      intro _ h10 heq
      have h10t : st.bv10.testBit (t - st.threshold) = true := by simpa [t] using h10
      have hBeq := h.hbv10_wf.2 B_u t (by omega) h2 h3 le_rfl h.ht_lt h10t heq
      omega
    have hpU : mem1 (dynBlockLayout.ptrAddr B_u) = st.mem (dynBlockLayout.ptrAddr B_u) := by
      apply hmem1_other
      · rw [ptrAddr_div]; omega
      · intro _ h10
        rw [ptrAddr_div]
        have h10t : st.bv10.testBit (t - st.threshold) = true := by simpa [t] using h10
        have hlt := (h.hbv10_wf.1 t le_rfl h.ht_lt h10t).2.1
        omega
    have hpW : mem1 (dynBlockLayout.ptrAddr (st.mem (dynBlockLayout.ptrAddr B_u))) = B_u := by
      rw [hmem1_other]
      · exact hback
      · rw [ptrAddr_div]; omega
      · intro h01 h10; rw [ptrAddr_div]; exact hne_W h01 h10
    exact ⟨hpU, hBwlt, hpW, hne_W⟩
  by_cases hdone : t + 1 = st.numBlocks
  · simp only [hdone, ↓reduceIte]
    set st' : DynBlockState w :=
      { st with
          mem := mem1, fullInit := true, threshold := st.numBlocks,
          bvBase := st.numBlocks, bvEnd := st.numBlocks, bv01 := 0, bv10 := 0 }
    have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b, (dynBlockRead st' i).1 = mb.val i := by
      intro i hi
      simp only [dynBlockRead_eq]
      rw [show st'.fullInit = true from rfl, show st'.mem = mem1 from rfl]
      simp only [↓reduceIte]
      have hBlt : i / dynBlockLayout.b < st.numBlocks :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
      by_cases hBt : i / dynBlockLayout.b = t
      · exact hmem1_t i hBt
      · by_cases hBw : st.bv01.testBit 0 = false ∧ st.bv10.testBit 0 = true ∧
            i / dynBlockLayout.b = st.mem (dynBlockLayout.ptrAddr t)
        · exact hmem1_Bw i hBw.1 hBw.2.1 hBw.2.2
        · rw [hmem1_other i hBt (fun h01 h10 heq => hBw ⟨h01, h10, heq⟩)]
          have hr := h.hread i hi
          have hnot10 : isBv10Written st (i / dynBlockLayout.b) = false := by
            cases h10w : isBv10Written st (i / dynBlockLayout.b) with
            | false => rfl
            | true =>
              obtain ⟨B_u, h1, h2, h3, h4⟩ := (bvMode_isBv10Written_iff h _).mp h10w
              have hBut : B_u = t := by omega
              subst hBut
              have h100 : st.bv10.testBit 0 = true := by simpa [t] using h3
              have h010 : st.bv01.testBit 0 = false := by
                have := (h.hbv10_wf.1 t le_rfl h.ht_lt h3).1
                simpa [t] using this
              exact absurd ⟨h010, h100, h4.symm⟩ hBw
          rw [bvRead_lt_plain h.hfull h.huc (by omega) hnot10] at hr
          exact hr
    have hrep' : DynBlockRep w mb st' :=
      { hN := h.hN, hinit := h.hinit, hinit_bd := h.hinit_bd, ht_le := le_rfl,
        hN_bd := h.hN_bd, hmem_bd := hmem1_bd, hread := hread',
        hmode_full := fun _ => ⟨rfl, h.huc, rfl, rfl, rfl, rfl, h.hclean⟩,
        hmode_bv := fun hf => by simp [st'] at hf,
        hbv_win := fun hf => by simp [st'] at hf,
        hbv01_birth := fun hf => by simp [st'] at hf,
        hbv10_wf := fun hf => by simp [st'] at hf,
        hchain_ver := fun hc => by simp [st', h.huc] at hc,
        hchain_inv := fun hc => by simp [st', h.huc] at hc,
        hchain_wf := fun hc => by simp [st', h.huc] at hc,
        hchain_drain := fun hc => by simp [st', h.huc] at hc }
    refine ⟨Or.inl ⟨trivial, hrep'⟩, ?_⟩
    rw [dynBlockPot_of_fullInit hrep' rfl]
    exact Nat.zero_le _
  · simp only [hdone, ↓reduceIte]
    set st' : DynBlockState w :=
      { st with
          mem := mem1, threshold := t + 1, bvBase := t + 1,
          bv01 := st.bv01 >>> 1, bv10 := st.bv10 >>> 1 }
    have ht1_lt : t + 1 < st.numBlocks := by have := h.ht_lt; omega
    have hbv10_wf' :
        (∀ B_u, t + 1 ≤ B_u → B_u < st.numBlocks →
          (st.bv10 >>> 1).testBit (B_u - (t + 1)) = true →
          (st.bv01 >>> 1).testBit (B_u - (t + 1)) = false ∧
          let B_w := mem1 (dynBlockLayout.ptrAddr B_u)
          B_w < t + 1 ∧ mem1 (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, t + 1 ≤ B₁ → B₁ < st.numBlocks →
          (st.bv10 >>> 1).testBit (B₁ - (t + 1)) = true →
          t + 1 ≤ B₂ → B₂ < st.numBlocks →
          (st.bv10 >>> 1).testBit (B₂ - (t + 1)) = true →
          mem1 (dynBlockLayout.ptrAddr B₁) = mem1 (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
      constructor
      · intro B_u h1 h2 h3
        rw [bv_shiftRight_testBit, show B_u - (t + 1) + 1 = B_u - t by omega] at h3
        rw [bv_shiftRight_testBit, show B_u - (t + 1) + 1 = B_u - t by omega]
        obtain ⟨hpU, hBwlt, hpW, _⟩ := hsurv_ptr B_u h1 h2 h3
        have h01f := (h.hbv10_wf.1 B_u (by omega) h2 h3).1
        rw [hpU]
        exact ⟨h01f, by omega, hpW⟩
      · intro B₁ B₂ h1 h2 h3 h4 h5 h6 heq
        rw [bv_shiftRight_testBit, show B₁ - (t + 1) + 1 = B₁ - t by omega] at h3
        rw [bv_shiftRight_testBit, show B₂ - (t + 1) + 1 = B₂ - t by omega] at h6
        rw [(hsurv_ptr B₁ h1 h2 h3).1, (hsurv_ptr B₂ h4 h5 h6).1] at heq
        exact h.hbv10_wf.2 B₁ B₂ (by omega) h2 h3 (by omega) h5 h6 heq
    have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b, (dynBlockRead st' i).1 = mb.val i := by
      intro i hi
      have hBlt : i / dynBlockLayout.b < st.numBlocks :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
      have hr := h.hread i hi
      by_cases hBt1 : i / dynBlockLayout.b < t + 1
      · by_cases hBt : i / dynBlockLayout.b = t
        · have hnot10 : isBv10Written st' (i / dynBlockLayout.b) = false := by
            rw [hBt]
            simp only [isBv10Written_eq]; dsimp only [st']
            rw [h.hbvEnd]
            simp only [decide_eq_false_iff_not, not_and]
            intro _ h2 _ h4 h5 h6
            generalize hBu_eq : mem1 (dynBlockLayout.ptrAddr t) = B_u at h2 h4 h5 h6
            rw [bv_shiftRight_testBit, show B_u - (t + 1) + 1 = B_u - t by omega] at h5
            have hsp := hsurv_ptr B_u h2 h4 h5
            rw [hsp.1] at h6
            have := hsp.2.1; omega
          rw [bvRead_lt_plain (st := st') h.hfull h.huc hBt1 hnot10]
          exact hmem1_t i hBt
        · have hBlt_t : i / dynBlockLayout.b < t := by omega
          cases his10' : isBv10Written st' (i / dynBlockLayout.b) with
          | true =>
            rw [bvRead_lt_bv10 (st := st') h.hfull hBt1 his10']
            simp only [isBv10Written_eq] at his10'; dsimp only [st'] at his10'
            rw [h.hbvEnd] at his10'
            simp only [decide_eq_true_eq] at his10'
            obtain ⟨_, h2, _, h4, h5, h6⟩ := his10'
            generalize hBu_eq : mem1 (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) = B_u
              at h2 h4 h5 h6
            rw [bv_shiftRight_testBit, show B_u - (t + 1) + 1 = B_u - t by omega] at h5
            rw [(hsurv_ptr B_u h2 h4 h5).1] at h6
            have his10 : isBv10Written st (i / dynBlockLayout.b) = true :=
              (bvMode_isBv10Written_iff h _).mpr ⟨B_u, by omega, h4, h5, h6⟩
            rw [bvRead_lt_bv10 h.hfull hBlt_t his10] at hr
            exact hr
          | false =>
            rw [bvRead_lt_plain (st := st') h.hfull h.huc hBt1 his10']
            change mem1 i = mb.val i
            by_cases hBw : st.bv01.testBit 0 = false ∧ st.bv10.testBit 0 = true ∧
                i / dynBlockLayout.b = st.mem (dynBlockLayout.ptrAddr t)
            · exact hmem1_Bw i hBw.1 hBw.2.1 hBw.2.2
            · rw [hmem1_other i hBt (fun h01 h10 heq => hBw ⟨h01, h10, heq⟩)]
              have hnot10 : isBv10Written st (i / dynBlockLayout.b) = false := by
                cases h10w : isBv10Written st (i / dynBlockLayout.b) with
                | false => rfl
                | true =>
                  obtain ⟨B_u, h1, h2, h3, h4⟩ := (bvMode_isBv10Written_iff h _).mp h10w
                  by_cases hBut : B_u = t
                  · subst hBut
                    have h100 : st.bv10.testBit 0 = true := by simpa [t] using h3
                    have h010 : st.bv01.testBit 0 = false := by
                      have := (h.hbv10_wf.1 t le_rfl h.ht_lt h3).1
                      simpa [t] using this
                    exact absurd ⟨h010, h100, h4.symm⟩ hBw
                  · have h1' : t + 1 ≤ B_u := by omega
                    obtain ⟨hpU, _, hpW, _⟩ := hsurv_ptr B_u h1' h2 h3
                    have h3' : (st.bv10 >>> 1).testBit (B_u - (t + 1)) = true := by
                      rw [bv_shiftRight_testBit, show B_u - (t + 1) + 1 = B_u - t by omega]
                      exact h3
                    have hcontr : isBv10Written st' (i / dynBlockLayout.b) = true := by
                      simp only [isBv10Written_eq]; dsimp only [st']
                      rw [h.hbvEnd, decide_eq_true_eq]
                      rw [h4] at hpW
                      rw [hpW]
                      exact ⟨hBt1, h1', h1', h2, h3', hpU.trans h4⟩
                    rw [hcontr] at his10'; simp at his10'
              rw [bvRead_lt_plain h.hfull h.huc hBlt_t hnot10] at hr
              exact hr
      · have hge : t + 1 ≤ i / dynBlockLayout.b := by omega
        have heq_sub : i / dynBlockLayout.b - (t + 1) + 1 = i / dynBlockLayout.b - t := by omega
        cases h01 : st.bv01.testBit (i / dynBlockLayout.b - t) with
        | true =>
          have h01' : st'.bv01.testBit (i / dynBlockLayout.b - st'.threshold) = true := by
            dsimp only [st']; rw [bv_shiftRight_testBit, heq_sub]; exact h01
          rw [bvRead_ge_bv01 (st := st') h.hfull rfl h.hbvEnd hge hBlt h01']
          rw [bvRead_ge_bv01 h.hfull h.hbvBase h.hbvEnd (by omega) hBlt h01] at hr
          exact (hmem1_other i (by omega) (fun _ h10 => by
            have h10t : st.bv10.testBit (t - st.threshold) = true := by simpa [t] using h10
            have hlt := (h.hbv10_wf.1 t le_rfl h.ht_lt h10t).2.1
            omega)).trans hr
        | false =>
          have h01' : st'.bv01.testBit (i / dynBlockLayout.b - st'.threshold) = false := by
            dsimp only [st']; rw [bv_shiftRight_testBit, heq_sub]; exact h01
          cases h10 : st.bv10.testBit (i / dynBlockLayout.b - t) with
          | true =>
            have h10' : st'.bv10.testBit (i / dynBlockLayout.b - st'.threshold) = true := by
              dsimp only [st']; rw [bv_shiftRight_testBit, heq_sub]; exact h10
            rw [bvRead_ge_bv10 (st := st') h.hfull rfl h.hbvEnd hge hBlt h01' h10']
            rw [bvRead_ge_bv10 h.hfull h.hbvBase h.hbvEnd (by omega) hBlt h01 h10] at hr
            obtain ⟨hpU, hBwlt, _, hneW⟩ := hsurv_ptr _ hge hBlt h10
            dsimp only [st']
            rw [hpU]
            have hdiv := chainedDataAddr_div_mem (by omega :
              st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) ≠ i / dynBlockLayout.b)
              (Nat.mod_lt i (by decide))
            rw [hmem1_other]
            · exact hr
            · rcases hdiv with h1 | h1 <;> omega
            · intro h010 h100
              have h10t : st.bv10.testBit (t - st.threshold) = true := by simpa [t] using h100
              have hlt0 := (h.hbv10_wf.1 t le_rfl h.ht_lt h10t).2.1
              rcases hdiv with h1 | h1
              · rw [h1]; exact hneW h010 h100
              · omega
          | false =>
            have h10' : st'.bv10.testBit (i / dynBlockLayout.b - st'.threshold) = false := by
              dsimp only [st']; rw [bv_shiftRight_testBit, heq_sub]; exact h10
            rw [bvRead_ge_00 (st := st') h.hfull h.huc rfl h.hbvEnd hge hBlt h01' h10']
            rw [bvRead_ge_00 h.hfull h.huc h.hbvBase h.hbvEnd (by omega) hBlt h01 h10] at hr
            exact hr
    have hbv' : BvModeState w (slack + 1) mb st' :=
      { hN := h.hN, hinit := h.hinit, hinit_bd := h.hinit_bd, hfull := h.hfull, huc := h.huc,
        ht_lt := ht1_lt, hN_bd := h.hN_bd, hmem_bd := hmem1_bd, hread := hread',
        hbvBase := rfl, hbvEnd := h.hbvEnd, hwin := by have := h.hwin; dsimp only [st']; omega,
        hbvz := fun k hk => by
          dsimp only [st'] at hk ⊢
          rw [bv_shiftRight_testBit, bv_shiftRight_testBit]
          exact h.hbvz (k + 1) (by omega),
        hclean := h.hclean,
        hbirth := by
          obtain ⟨birth, hbr, hsep⟩ := h.hbirth
          refine ⟨birth, fun B h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 hne => ?_⟩
          · dsimp only [st'] at h1 h2 h3
            rw [bv_shiftRight_testBit, show B - (t + 1) + 1 = B - t by omega] at h3
            obtain ⟨ha, hb⟩ := hbr B (by omega) h2 h3
            exact ⟨by dsimp only [st']; omega, hb⟩
          · dsimp only [st'] at h1 h2 h3 h4 h5 h6
            rw [bv_shiftRight_testBit, show B₁ - (t + 1) + 1 = B₁ - t by omega] at h3
            rw [bv_shiftRight_testBit, show B₂ - (t + 1) + 1 = B₂ - t by omega] at h6
            exact hsep B₁ B₂ (by omega) h2 h3 (by omega) h5 h6 hne,
        hbv10_wf := hbv10_wf' }
    refine ⟨Or.inr hbv', ?_⟩
    rw [bvMode_pot hbv', bvMode_pot h]
    have hsplit : st.numBlocks - t = 1 + (st.numBlocks - (t + 1)) := by omega
    have hpop : bvPopcount st.bv10 (st.numBlocks - t) =
        bvPopcount st.bv10 1 + bvPopcount (st.bv10 >>> 1) (st.numBlocks - (t + 1)) := by
      conv_lhs => rw [hsplit]
      exact bvPopcount_add st.bv10 1 (st.numBlocks - (t + 1))
    change 40 * bvPopcount (st.bv10 >>> 1) (st.numBlocks - (t + 1)) ≤
      40 * bvPopcount st.bv10 (st.numBlocks - t)
    omega

theorem advanceBitvecOnce_of_fullInit {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hf : st.fullInit = true) :
    advanceBitvecOnce st = st := by
  have htN := (hrep.hmode_full hf).1
  simp only [advanceBitvecOnce_eq]
  simp [htN]

/-! ## Section 3: `dynBlockWriteBitvec` Specification -/

/-- Helper: setting one new `bv01` bit at `B_new ∈ [t, N)` preserves the birth-time separation
invariant with slack `0` (ready for two `advanceBitvecOnce` steps). -/
private theorem birth_insert_zero {w t N bv01 B_new : ℕ} (hwin : N - t ≤ 64 * w)
    (htB : t ≤ B_new) (hBN : B_new < N)
    (hbirth : ∃ birth : ℕ → ℕ,
      (∀ B, t ≤ B → B < N → bv01.testBit (B - t) = true →
        birth B + 2 ≤ t ∧ B < birth B + 64 * w) ∧
      (∀ B₁ B₂, t ≤ B₁ → B₁ < N → bv01.testBit (B₁ - t) = true →
        t ≤ B₂ → B₂ < N → bv01.testBit (B₂ - t) = true →
        B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)) :
    ∃ birth' : ℕ → ℕ,
      (∀ B, t ≤ B → B < N → (bv01 ||| (1 <<< (B_new - t))).testBit (B - t) = true →
        birth' B + 0 ≤ t ∧ B < birth' B + 64 * w) ∧
      (∀ B₁ B₂, t ≤ B₁ → B₁ < N → (bv01 ||| (1 <<< (B_new - t))).testBit (B₁ - t) = true →
        t ≤ B₂ → B₂ < N → (bv01 ||| (1 <<< (B_new - t))).testBit (B₂ - t) = true →
        B₁ ≠ B₂ → birth' B₁ + 2 ≤ birth' B₂ ∨ birth' B₂ + 2 ≤ birth' B₁) := by
  obtain ⟨birth, hbr, hsep⟩ := hbirth
  refine ⟨Function.update birth B_new t,
    fun B h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 hne => ?_⟩
  · rw [testBit_or_one_shiftLeft] at h3
    by_cases hBeq : B = B_new
    · subst hBeq; rw [Function.update_self]; omega
    · have hneO : B - t ≠ B_new - t := by omega
      simp only [hneO, decide_false, Bool.or_false] at h3
      rw [Function.update_of_ne hBeq]
      obtain ⟨ha, hb⟩ := hbr B h1 h2 h3
      exact ⟨by omega, hb⟩
  · rw [testBit_or_one_shiftLeft] at h3 h6
    by_cases h1e : B₁ = B_new
    · subst h1e
      have hneO2 : B₂ - t ≠ B₁ - t := by omega
      simp only [hneO2, decide_false, Bool.or_false] at h6
      rw [Function.update_self, Function.update_of_ne hne.symm]
      right; exact (hbr B₂ h4 h5 h6).1
    · by_cases h2e : B₂ = B_new
      · subst h2e
        have hneO1 : B₁ - t ≠ B₂ - t := by omega
        simp only [hneO1, decide_false, Bool.or_false] at h3
        rw [Function.update_of_ne h1e, Function.update_self]
        left; exact (hbr B₁ h1 h2 h3).1
      · have hneO1 : B₁ - t ≠ B_new - t := by omega
        have hneO2 : B₂ - t ≠ B_new - t := by omega
        simp only [hneO1, decide_false, Bool.or_false] at h3
        simp only [hneO2, decide_false, Bool.or_false] at h6
        rw [Function.update_of_ne h1e, Function.update_of_ne h2e]
        exact hsep B₁ B₂ h1 h2 h3 h4 h5 h6 hne

/-- Full specification of `dynBlockWriteBitvec`: preserves `DynBlockRep`, implements exact
`write(i, x)`, and never increases `dynBlockPot`. -/
theorem dynBlockWriteBitvec_spec {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    {i x : ℕ} (hrep : DynBlockRep w mb st) (hfull : st.fullInit = false) (huc : st.useChain = false)
    (hi : i < mb.numBlocks * dynBlockLayout.b) (hx : x < 2 ^ w) :
    let st' := dynBlockWriteBitvec st i x
    DynBlockRep w (dynBlockStep mb (.write i x)).1 st' ∧
    dynBlockPot w st' ≤ dynBlockPot w st := by
  have hbv := bvModeState_of_rep hrep hfull huc
  have hiN : i < st.numBlocks * dynBlockLayout.b := by rw [hrep.hN]; exact hi
  have hBlt : i / dynBlockLayout.b < st.numBlocks :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr hiN
  set mb' : DynBlockModel := (dynBlockStep mb (.write i x)).1
  have hmb'_N : mb'.numBlocks = mb.numBlocks := by simp [mb']
  have hmb'_iv : mb'.initVal = mb.initVal := by simp [mb']
  have hmb'_val : ∀ j, mb'.val j = if j = i then x else mb.val j := fun j => by
    simp [mb', Function.update]
  set B := i / dynBlockLayout.b
  set st1 : DynBlockState w :=
    if B < st.threshold then
      if isBv10Written st B then
        let B_u := st.mem (dynBlockLayout.ptrAddr B)
        let mem1 := unchainBlockMem st.mem B B_u st.initVal
        let bit := 1 <<< (B_u - st.bvBase)
        { st with
            mem := Function.update mem1 i x,
            bv10 := st.bv10 ^^^ bit,
            bv01 := st.bv01 ||| bit }
      else
        { st with mem := Function.update st.mem i x }
    else
      let off := B - st.bvBase
      if st.bv01.testBit off then
        { st with mem := Function.update st.mem i x }
      else if st.bv10.testBit off then
        let B_w := st.mem (dynBlockLayout.ptrAddr B)
        { st with
            mem := Function.update st.mem
              (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)) x }
      else
        { st with
            mem := Function.update (initBlockMem st.mem B st.initVal) i x,
            bv01 := st.bv01 ||| (1 <<< off) }
  have hst1 : BvModeState w 0 mb' st1 ∧ dynBlockPot w st1 ≤ dynBlockPot w st := by
    by_cases hBt : B < st.threshold
    · cases h10B : isBv10Written st B with
      | true =>
        -- Subcase 1a: `B < t` chained to `B_u` in `bv10`: unchain `(B, B_u)` and set `bv01`.
        obtain ⟨B_u, htBu, hBuN, hbit10, hptrU⟩ := (bvMode_isBv10Written_iff hbv B).mp h10B
        obtain ⟨hbit01, _, hptrW⟩ := hbv.hbv10_wf.1 B_u htBu hBuN hbit10
        rw [hptrU] at hptrW
        have hBneBu : B ≠ B_u := by omega
        set offU := B_u - st.threshold
        set mem1 := Function.update (unchainBlockMem st.mem B B_u st.initVal) i x
        set st1' : DynBlockState w :=
          { st with
              mem := mem1, bv10 := st.bv10 ^^^ (1 <<< offU), bv01 := st.bv01 ||| (1 <<< offU) }
        have hst1_eq : st1 = st1' := by
          simp only [st1, st1', hBt, h10B, ↓reduceIte, hptrW, hbv.hbvBase, offU, mem1]
        have hmem1_bd : ∀ a, mem1 a < 2 ^ w := fun a => by
          dsimp only [mem1]
          by_cases ha : a = i
          · rw [ha, Function.update_self]; exact hx
          · rw [Function.update_of_ne ha]; exact unchainBlockMem_bd hbv.hmem_bd hbv.hinit_bd a
        have hother_mem : ∀ a, a / dynBlockLayout.b ≠ B → a / dynBlockLayout.b ≠ B_u →
            mem1 a = st.mem a := fun a haB haBu => by
          dsimp only [mem1]
          rw [Function.update_of_ne (fun h => haB (by rw [h]))]
          exact unchainBlockMem_other haBu haB
        have hbit_iff : ∀ Bu', st.threshold ≤ Bu' →
            ((st.bv10 ^^^ (1 <<< offU)).testBit (Bu' - st.threshold) = true ↔
              st.bv10.testBit (Bu' - st.threshold) = true ∧ Bu' ≠ B_u) := by
          intro Bu' h1
          rw [testBit_xor_one_shiftLeft]
          by_cases heq : Bu' = B_u
          · subst heq; simp [offU, hbit10]
          · have hne : Bu' - st.threshold ≠ offU := by dsimp only [offU]; omega
            simp [hne, heq]
        have hst1_bv : BvModeState w 0 mb' st1' :=
          { hN := hbv.hN.trans hmb'_N.symm, hinit := hbv.hinit.trans hmb'_iv.symm,
            hinit_bd := hbv.hinit_bd, hfull := hbv.hfull, huc := hbv.huc, ht_lt := hbv.ht_lt,
            hN_bd := hbv.hN_bd, hmem_bd := hmem1_bd,
            hread := fun j hj => by
              rw [hmb'_val j]
              have hBjlt : j / dynBlockLayout.b < st.numBlocks :=
                (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
              have hr := hbv.hread j hj
              by_cases hBjt : j / dynBlockLayout.b < st.threshold
              · by_cases hBjB : j / dynBlockLayout.b = B
                · have hnot10 : isBv10Written st1' (j / dynBlockLayout.b) = false := by
                    simp only [isBv10Written_eq]; dsimp only [st1']
                    rw [hbv.hbvBase, hbv.hbvEnd, decide_eq_false_iff_not]
                    rintro ⟨_, h2, _, h4, h5, h6⟩
                    generalize hBu'_eq : mem1 (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) =
                      B_u' at h2 h4 h5 h6
                    obtain ⟨h5old, hneU⟩ := (hbit_iff B_u' h2).mp h5
                    rw [hother_mem _ (by rw [ptrAddr_div]; omega) (by rw [ptrAddr_div]; exact hneU),
                      hBjB] at h6
                    exact hneU (hbv.hbv10_wf.2 B_u' B_u h2 h4 h5old htBu hBuN hbit10
                      (h6.trans hptrU.symm))
                  rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt hnot10]
                  dsimp only [st1', mem1]
                  by_cases hji : j = i
                  · subst hji; simp
                  · rw [Function.update_of_ne hji, unchainBlockMem_written hBneBu hBjB]
                    simp only [hji, ↓reduceIte]
                    rw [bvRead_lt_bv10 hbv.hfull hBjt (by rw [hBjB]; exact h10B)] at hr
                    exact hr
                · have hji : j ≠ i := fun h => hBjB (by rw [h])
                  simp only [hji, ↓reduceIte]
                  have his_eq : isBv10Written st1' (j / dynBlockLayout.b) =
                      isBv10Written st (j / dynBlockLayout.b) := by
                    simp only [isBv10Written_eq]; dsimp only [st1']
                    rw [decide_eq_decide, hbv.hbvBase, hbv.hbvEnd,
                      hother_mem _ (by rw [ptrAddr_div]; exact hBjB) (by rw [ptrAddr_div]; omega)]
                    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
                    · obtain ⟨h5old, hneU⟩ := (hbit_iff _ h2).mp h5
                      rw [hother_mem _ (by rw [ptrAddr_div]; omega)
                        (by rw [ptrAddr_div]; exact hneU)] at h6
                      exact ⟨h1, h2, h3, h4, h5old, h6⟩
                    · have hneU : st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠ B_u := by
                        intro heq; rw [heq, hptrU] at h6; exact hBjB h6.symm
                      refine ⟨h1, h2, h3, h4, (hbit_iff _ h2).mpr ⟨h5, hneU⟩, ?_⟩
                      rw [hother_mem _ (by rw [ptrAddr_div]; omega)
                        (by rw [ptrAddr_div]; exact hneU)]
                      exact h6
                  cases h10j : isBv10Written st (j / dynBlockLayout.b) with
                  | true =>
                    rw [bvRead_lt_bv10 (st := st1') hbv.hfull hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_bv10 hbv.hfull hBjt h10j] at hr; exact hr
                  | false =>
                    rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_plain hbv.hfull hbv.huc hBjt h10j] at hr
                    exact (hother_mem j hBjB (by omega)).trans hr
              · have hji : j ≠ i := fun h => hBjt (by rw [h]; exact hBt)
                simp only [hji, ↓reduceIte]
                have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
                by_cases hBjU : j / dynBlockLayout.b = B_u
                · have h01' : st1'.bv01.testBit (j / dynBlockLayout.b - st1'.threshold) = true := by
                    dsimp only [st1']; rw [testBit_or_one_shiftLeft, hBjU]; simp [offU]
                  rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01']
                  rw [bvRead_ge_bv10 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                    (by rw [hBjU]; exact hbit01) (by rw [hBjU]; exact hbit10), hBjU, hptrU] at hr
                  dsimp only [st1', mem1]
                  rw [Function.update_of_ne hji, unchainBlockMem_unwritten hBjU]
                  exact hr
                · have hneO : j / dynBlockLayout.b - st.threshold ≠ offU := by
                    dsimp only [offU]; omega
                  have h01eq : st1'.bv01.testBit (j / dynBlockLayout.b - st.threshold) =
                      st.bv01.testBit (j / dynBlockLayout.b - st.threshold) := by
                    dsimp only [st1']; rw [testBit_or_one_shiftLeft]; simp [hneO]
                  have h10eq : st1'.bv10.testBit (j / dynBlockLayout.b - st.threshold) =
                      st.bv10.testBit (j / dynBlockLayout.b - st.threshold) := by
                    dsimp only [st1']; rw [testBit_xor_one_shiftLeft]; simp [hneO]
                  cases h01j : st.bv01.testBit (j / dynBlockLayout.b - st.threshold) with
                  | true =>
                    rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                      (h01eq.trans h01j)]
                    rw [bvRead_ge_bv01 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j] at hr
                    exact (hother_mem j (by omega) hBjU).trans hr
                  | false =>
                    cases h10j : st.bv10.testBit (j / dynBlockLayout.b - st.threshold) with
                    | true =>
                      rw [bvRead_ge_bv10 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                        (h01eq.trans h01j) (h10eq.trans h10j)]
                      rw [bvRead_ge_bv10 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j] at hr
                      obtain ⟨_, hBwlt, _⟩ := hbv.hbv10_wf.1 _ hge hBjlt h10j
                      have hneW : st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠ B :=
                        fun heq => hBjU (hbv.hbv10_wf.2 _ B_u hge hBjlt h10j htBu hBuN hbit10
                          (heq.trans hptrU.symm))
                      dsimp only [st1']
                      rw [hother_mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                        (by rw [ptrAddr_div]; omega) (by rw [ptrAddr_div]; exact hBjU)]
                      have hdiv := chainedDataAddr_div_mem (by omega :
                        st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠
                          j / dynBlockLayout.b) (Nat.mod_lt j (by decide))
                      rw [hother_mem]
                      · exact hr
                      · rcases hdiv with h1 | h1
                        · rw [h1]; exact hneW
                        · omega
                      · rcases hdiv with h1 | h1
                        · omega
                        · rw [h1]; exact hBjU
                    | false =>
                      rw [bvRead_ge_00 (st := st1') hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge
                        hBjlt (h01eq.trans h01j) (h10eq.trans h10j)]
                      rw [bvRead_ge_00 hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j]
                        at hr
                      exact hr,
            hbvBase := hbv.hbvBase, hbvEnd := hbv.hbvEnd, hwin := hbv.hwin,
            hbvz := fun k hk => by
              dsimp only [st1'] at hk ⊢
              have hne : k ≠ offU := by dsimp only [offU]; omega
              rw [testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
              have hz := hbv.hbvz k hk
              simp [hz.1, hz.2, hne],
            hclean := hbv.hclean,
            hbirth := birth_insert_zero hbv.hwin htBu hBuN hbv.hbirth,
            hbv10_wf := by
              refine ⟨fun Bu' h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
              · dsimp only [st1'] at h1 h2 h3 ⊢
                obtain ⟨h3old, hneU⟩ := (hbit_iff Bu' h1).mp h3
                obtain ⟨h01f, hltW, hbkW⟩ := hbv.hbv10_wf.1 Bu' h1 h2 h3old
                have hneW : st.mem (dynBlockLayout.ptrAddr Bu') ≠ B := fun heq =>
                  hneU (hbv.hbv10_wf.2 Bu' B_u h1 h2 h3old htBu hBuN hbit10 (heq.trans hptrU.symm))
                have hneO : Bu' - st.threshold ≠ offU := by dsimp only [offU]; omega
                rw [testBit_or_one_shiftLeft,
                  hother_mem _ (by rw [ptrAddr_div]; omega) (by rw [ptrAddr_div]; exact hneU),
                  hother_mem _ (by rw [ptrAddr_div]; exact hneW) (by rw [ptrAddr_div]; omega)]
                exact ⟨by simp [h01f, hneO], hltW, hbkW⟩
              · dsimp only [st1'] at h1 h2 h3 h4 h5 h6 heq
                obtain ⟨h3old, hne1⟩ := (hbit_iff B₁ h1).mp h3
                obtain ⟨h6old, hne2⟩ := (hbit_iff B₂ h4).mp h6
                rw [hother_mem _ (by rw [ptrAddr_div]; omega) (by rw [ptrAddr_div]; exact hne1),
                  hother_mem _ (by rw [ptrAddr_div]; omega) (by rw [ptrAddr_div]; exact hne2)]
                  at heq
                exact hbv.hbv10_wf.2 B₁ B₂ h1 h2 h3old h4 h5 h6old heq }
        rw [hst1_eq]
        refine ⟨hst1_bv, ?_⟩
        rw [bvMode_pot hst1_bv, bvMode_pot hbv]
        dsimp only [st1']
        have hcl := bvPopcount_clearBit_true (bv := st.bv10) (len := st.numBlocks - st.threshold)
          (k := offU) (by dsimp only [offU]; omega) hbit10
        omega
      | false =>
        -- Subcase 1b: `B < t`, NOT `isBv10Written`: direct `Function.update st.mem i x`.
        set st1' : DynBlockState w := { st with mem := Function.update st.mem i x }
        have hst1_eq : st1 = st1' := by simp [st1, st1', hBt, h10B]
        have hnot_partner : ∀ Bu', st.threshold ≤ Bu' → Bu' < st.numBlocks →
            st.bv10.testBit (Bu' - st.threshold) = true →
            st.mem (dynBlockLayout.ptrAddr Bu') ≠ B := fun Bu' h1 h2 h3 heq => by
          have := (bvMode_isBv10Written_iff hbv B).mpr ⟨Bu', h1, h2, h3, heq⟩
          rw [this] at h10B; simp at h10B
        have hmem_other : ∀ a, a / dynBlockLayout.b ≠ B → Function.update st.mem i x a = st.mem a :=
          fun a ha => Function.update_of_ne (fun h => ha (by rw [h])) _ _
        have hst1_bv : BvModeState w 0 mb' st1' :=
          { hN := hbv.hN.trans hmb'_N.symm, hinit := hbv.hinit.trans hmb'_iv.symm,
            hinit_bd := hbv.hinit_bd, hfull := hbv.hfull, huc := hbv.huc, ht_lt := hbv.ht_lt,
            hN_bd := hbv.hN_bd,
            hmem_bd := fun a => by
              dsimp only [st1']
              by_cases ha : a = i
              · rw [ha, Function.update_self]; exact hx
              · rw [Function.update_of_ne ha]; exact hbv.hmem_bd a,
            hread := fun j hj => by
              rw [hmb'_val j]
              have hBjlt : j / dynBlockLayout.b < st.numBlocks :=
                (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
              have hr := hbv.hread j hj
              by_cases hBjt : j / dynBlockLayout.b < st.threshold
              · by_cases hBjB : j / dynBlockLayout.b = B
                · have hnot10' : isBv10Written st1' (j / dynBlockLayout.b) = false := by
                    simp only [isBv10Written_eq]; dsimp only [st1']
                    rw [hbv.hbvBase, hbv.hbvEnd, decide_eq_false_iff_not]
                    rintro ⟨_, h2, _, h4, h5, h6⟩
                    generalize hBu'_eq :
                      Function.update st.mem i x (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) =
                        B_u' at h2 h4 h5 h6
                    rw [hmem_other _ (by rw [ptrAddr_div]; omega), hBjB] at h6
                    exact hnot_partner B_u' h2 h4 h5 h6
                  rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt hnot10']
                  dsimp only [st1']
                  by_cases hji : j = i
                  · subst hji; simp
                  · rw [Function.update_of_ne hji]
                    simp only [hji, ↓reduceIte]
                    rw [bvRead_lt_plain hbv.hfull hbv.huc hBjt (by rw [hBjB]; exact h10B)] at hr
                    exact hr
                · have hji : j ≠ i := fun h => hBjB (by rw [h])
                  simp only [hji, ↓reduceIte]
                  have his_eq : isBv10Written st1' (j / dynBlockLayout.b) =
                      isBv10Written st (j / dynBlockLayout.b) := by
                    simp only [isBv10Written_eq]; dsimp only [st1']
                    rw [decide_eq_decide, hbv.hbvBase, hbv.hbvEnd,
                      hmem_other _ (by rw [ptrAddr_div]; exact hBjB)]
                    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
                    · rw [hmem_other _ (by rw [ptrAddr_div]; omega)] at h6
                      exact ⟨h1, h2, h3, h4, h5, h6⟩
                    · rw [hmem_other _ (by rw [ptrAddr_div]; omega)]
                      exact ⟨h1, h2, h3, h4, h5, h6⟩
                  cases h10j : isBv10Written st (j / dynBlockLayout.b) with
                  | true =>
                    rw [bvRead_lt_bv10 (st := st1') hbv.hfull hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_bv10 hbv.hfull hBjt h10j] at hr; exact hr
                  | false =>
                    rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_plain hbv.hfull hbv.huc hBjt h10j] at hr
                    exact (Function.update_of_ne hji _ _).trans hr
              · have hji : j ≠ i := fun h => hBjt (by rw [h]; exact hBt)
                simp only [hji, ↓reduceIte]
                have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
                cases h01j : st.bv01.testBit (j / dynBlockLayout.b - st.threshold) with
                | true =>
                  rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j]
                  rw [bvRead_ge_bv01 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j] at hr
                  exact (Function.update_of_ne hji _ _).trans hr
                | false =>
                  cases h10j : st.bv10.testBit (j / dynBlockLayout.b - st.threshold) with
                  | true =>
                    rw [bvRead_ge_bv10 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                      h01j h10j]
                    rw [bvRead_ge_bv10 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j] at hr
                    have hneW := hnot_partner _ hge hBjlt h10j
                    have hBwlt := (hbv.hbv10_wf.1 _ hge hBjlt h10j).2.1
                    dsimp only [st1']
                    rw [hmem_other (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                      (by rw [ptrAddr_div]; omega)]
                    have hdiv := chainedDataAddr_div_mem (by omega :
                      st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠
                        j / dynBlockLayout.b) (Nat.mod_lt j (by decide))
                    rw [hmem_other]
                    · exact hr
                    · rcases hdiv with h1 | h1
                      · rw [h1]; exact hneW
                      · omega
                  | false =>
                    rw [bvRead_ge_00 (st := st1') hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge
                      hBjlt h01j h10j]
                    rw [bvRead_ge_00 hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j]
                      at hr
                    exact hr,
            hbvBase := hbv.hbvBase, hbvEnd := hbv.hbvEnd, hwin := hbv.hwin,
            hbvz := hbv.hbvz, hclean := hbv.hclean,
            hbirth := by
              obtain ⟨birth, hbr, hsep⟩ := hbv.hbirth
              exact ⟨birth, fun B' h1 h2 h3 => by
                dsimp only [st1'] at h1 h2 h3 ⊢
                exact ⟨by have := (hbr B' h1 h2 h3).1; omega, (hbr B' h1 h2 h3).2⟩, hsep⟩,
            hbv10_wf := by
              refine ⟨fun Bu' h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
              · dsimp only [st1'] at h1 h2 h3 ⊢
                obtain ⟨h01, hlt, hbk⟩ := hbv.hbv10_wf.1 Bu' h1 h2 h3
                have hne := hnot_partner Bu' h1 h2 h3
                rw [hmem_other _ (by rw [ptrAddr_div]; omega),
                  hmem_other _ (by rw [ptrAddr_div]; exact hne)]
                exact ⟨h01, hlt, hbk⟩
              · dsimp only [st1'] at h1 h2 h3 h4 h5 h6 heq
                rw [hmem_other _ (by rw [ptrAddr_div]; omega),
                  hmem_other _ (by rw [ptrAddr_div]; omega)] at heq
                exact hbv.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq }
        rw [hst1_eq]
        refine ⟨hst1_bv, ?_⟩
        rw [bvMode_pot hst1_bv, bvMode_pot hbv]
    · have hgeB : st.threshold ≤ B := by omega
      cases h01B : st.bv01.testBit (B - st.threshold) with
      | true =>
        -- Subcase 2a: `t ≤ B < N`, `bv01[B - t] = true`: direct `Function.update st.mem i x`.
        set st1' : DynBlockState w := { st with mem := Function.update st.mem i x }
        have hst1_eq : st1 = st1' := by simp [st1, st1', hBt, hbv.hbvBase, h01B]
        have hmem_other : ∀ a, a / dynBlockLayout.b ≠ B → Function.update st.mem i x a = st.mem a :=
          fun a ha => Function.update_of_ne (fun h => ha (by rw [h])) _ _
        have hnot10B : ∀ Bu', st.threshold ≤ Bu' → Bu' < st.numBlocks →
            st.bv10.testBit (Bu' - st.threshold) = true → Bu' ≠ B := fun Bu' h1 h2 h3 heq => by
          subst heq
          have h01f := (hbv.hbv10_wf.1 _ h1 h2 h3).1
          rw [h01B] at h01f; simp at h01f
        have hst1_bv : BvModeState w 0 mb' st1' :=
          { hN := hbv.hN.trans hmb'_N.symm, hinit := hbv.hinit.trans hmb'_iv.symm,
            hinit_bd := hbv.hinit_bd, hfull := hbv.hfull, huc := hbv.huc, ht_lt := hbv.ht_lt,
            hN_bd := hbv.hN_bd,
            hmem_bd := fun a => by
              dsimp only [st1']
              by_cases ha : a = i
              · rw [ha, Function.update_self]; exact hx
              · rw [Function.update_of_ne ha]; exact hbv.hmem_bd a,
            hread := fun j hj => by
              rw [hmb'_val j]
              have hBjlt : j / dynBlockLayout.b < st.numBlocks :=
                (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
              have hr := hbv.hread j hj
              by_cases hBjt : j / dynBlockLayout.b < st.threshold
              · have hji : j ≠ i := fun h => by rw [h] at hBjt; omega
                simp only [hji, ↓reduceIte]
                have his_eq : isBv10Written st1' (j / dynBlockLayout.b) =
                    isBv10Written st (j / dynBlockLayout.b) := by
                  simp only [isBv10Written_eq]; dsimp only [st1']
                  rw [decide_eq_decide, hbv.hbvBase, hbv.hbvEnd,
                    hmem_other _ (by rw [ptrAddr_div]; omega)]
                  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
                  · rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B _ h2 h4 h5)] at h6
                    exact ⟨h1, h2, h3, h4, h5, h6⟩
                  · rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B _ h2 h4 h5)]
                    exact ⟨h1, h2, h3, h4, h5, h6⟩
                cases h10j : isBv10Written st (j / dynBlockLayout.b) with
                | true =>
                  rw [bvRead_lt_bv10 (st := st1') hbv.hfull hBjt (his_eq.trans h10j)]
                  rw [bvRead_lt_bv10 hbv.hfull hBjt h10j] at hr; exact hr
                | false =>
                  rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt (his_eq.trans h10j)]
                  rw [bvRead_lt_plain hbv.hfull hbv.huc hBjt h10j] at hr
                  exact (Function.update_of_ne hji _ _).trans hr
              · have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
                cases h01j : st.bv01.testBit (j / dynBlockLayout.b - st.threshold) with
                | true =>
                  rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j]
                  rw [bvRead_ge_bv01 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j] at hr
                  dsimp only [st1']
                  by_cases hji : j = i
                  · subst hji; simp
                  · rw [Function.update_of_ne hji]; simp [hji, hr]
                | false =>
                  have hji : j ≠ i := fun h => by
                    have : B = j / dynBlockLayout.b := by rw [h]
                    rw [← this, h01B] at h01j; simp at h01j
                  simp only [hji, ↓reduceIte]
                  cases h10j : st.bv10.testBit (j / dynBlockLayout.b - st.threshold) with
                  | true =>
                    rw [bvRead_ge_bv10 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                      h01j h10j]
                    rw [bvRead_ge_bv10 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j] at hr
                    have hneB := hnot10B _ hge hBjlt h10j
                    have hBwlt := (hbv.hbv10_wf.1 _ hge hBjlt h10j).2.1
                    dsimp only [st1']
                    rw [hmem_other (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                      (by rw [ptrAddr_div]; exact hneB)]
                    have hdiv := chainedDataAddr_div_mem (by omega :
                      st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠
                        j / dynBlockLayout.b) (Nat.mod_lt j (by decide))
                    rw [hmem_other]
                    · exact hr
                    · rcases hdiv with h1 | h1
                      · omega
                      · rw [h1]; exact hneB
                  | false =>
                    rw [bvRead_ge_00 (st := st1') hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge
                      hBjlt h01j h10j]
                    rw [bvRead_ge_00 hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j]
                      at hr
                    exact hr,
            hbvBase := hbv.hbvBase, hbvEnd := hbv.hbvEnd, hwin := hbv.hwin,
            hbvz := hbv.hbvz, hclean := hbv.hclean,
            hbirth := by
              obtain ⟨birth, hbr, hsep⟩ := hbv.hbirth
              exact ⟨birth, fun B' h1 h2 h3 => by
                dsimp only [st1'] at h1 h2 h3 ⊢
                exact ⟨by have := (hbr B' h1 h2 h3).1; omega, (hbr B' h1 h2 h3).2⟩, hsep⟩,
            hbv10_wf := by
              refine ⟨fun Bu' h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
              · obtain ⟨h01, hlt, hbk⟩ := hbv.hbv10_wf.1 Bu' h1 h2 h3
                dsimp only [st1']
                rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B Bu' h1 h2 h3),
                  hmem_other _ (by rw [ptrAddr_div]; omega)]
                exact ⟨h01, hlt, hbk⟩
              · dsimp only [st1'] at heq
                rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B B₁ h1 h2 h3),
                  hmem_other _ (by rw [ptrAddr_div]; exact hnot10B B₂ h4 h5 h6)] at heq
                exact hbv.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq }
        rw [hst1_eq]
        refine ⟨hst1_bv, ?_⟩
        rw [bvMode_pot hst1_bv, bvMode_pot hbv]
      | false =>
        cases h10B : st.bv10.testBit (B - st.threshold) with
        | true =>
          -- Subcase 2b: `bv10[B - t] = true`: update `chainedDataAddr B_w B (i % b)`.
          set B_w := st.mem (dynBlockLayout.ptrAddr B)
          set addr := dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)
          set st1' : DynBlockState w := { st with mem := Function.update st.mem addr x }
          have hst1_eq : st1 = st1' := by
            simp [st1, st1', hBt, hbv.hbvBase, h01B, h10B, B_w, addr]
          obtain ⟨_, hBwlt, _⟩ := hbv.hbv10_wf.1 B hgeB hBlt h10B
          have hre := dynBlockLayout.chained_rearrangement (by omega : B_w ≠ B)
          have hmod_lt : i % dynBlockLayout.b < dynBlockLayout.b := Nat.mod_lt i (by decide)
          have haddr_ne_ptr : ∀ B', addr ≠ dynBlockLayout.ptrAddr B' := by
            intro B' heq
            have hnp := hre.2.2.1 ⟨i % dynBlockLayout.b, hmod_lt⟩
            have hdiv := chainedDataAddr_div_mem (by omega : B_w ≠ B) hmod_lt
            have hB' : B' = addr / dynBlockLayout.b := by rw [heq, ptrAddr_div]
            dsimp only [addr] at heq hB'
            rcases hdiv with h1 | h1
            · rw [h1] at hB'; subst hB'; exact hnp.1 heq
            · rw [h1] at hB'; subst hB'; exact hnp.2 heq
          have haddr_ne_blk : ∀ a, a / dynBlockLayout.b ≠ B_w → a / dynBlockLayout.b ≠ B →
              Function.update st.mem addr x a = st.mem a := by
            intro a h1 h2
            refine Function.update_of_ne (fun heq => ?_) _ _
            have hdiv := chainedDataAddr_div_mem (by omega : B_w ≠ B) hmod_lt
            dsimp only [addr] at heq
            rw [← heq] at hdiv
            rcases hdiv with h3 | h3
            · exact h1 h3
            · exact h2 h3
          have hst1_bv : BvModeState w 0 mb' st1' :=
            { hN := hbv.hN.trans hmb'_N.symm, hinit := hbv.hinit.trans hmb'_iv.symm,
              hinit_bd := hbv.hinit_bd, hfull := hbv.hfull, huc := hbv.huc, ht_lt := hbv.ht_lt,
              hN_bd := hbv.hN_bd,
              hmem_bd := fun a => by
                dsimp only [st1']
                by_cases ha : a = addr
                · rw [ha, Function.update_self]; exact hx
                · rw [Function.update_of_ne ha]; exact hbv.hmem_bd a,
              hread := fun j hj => by
                rw [hmb'_val j]
                have hBjlt : j / dynBlockLayout.b < st.numBlocks :=
                  (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
                have hr := hbv.hread j hj
                by_cases hBjt : j / dynBlockLayout.b < st.threshold
                · have hji : j ≠ i := fun h => by rw [h] at hBjt; omega
                  simp only [hji, ↓reduceIte]
                  have his_eq : isBv10Written st1' (j / dynBlockLayout.b) =
                      isBv10Written st (j / dynBlockLayout.b) := by
                    simp only [isBv10Written_eq]; dsimp only [st1']
                    rw [hbv.hbvBase, hbv.hbvEnd, decide_eq_decide]
                    rw [Function.update_of_ne (Ne.symm (haddr_ne_ptr _)),
                      Function.update_of_ne (Ne.symm (haddr_ne_ptr _))]
                  cases h10j : isBv10Written st (j / dynBlockLayout.b) with
                  | true =>
                    rw [bvRead_lt_bv10 (st := st1') hbv.hfull hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_bv10 hbv.hfull hBjt h10j] at hr; exact hr
                  | false =>
                    rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_plain hbv.hfull hbv.huc hBjt h10j] at hr
                    have hneBw : j / dynBlockLayout.b ≠ B_w := fun heq => by
                      have := (bvMode_isBv10Written_iff hbv _).mpr ⟨B, hgeB, hBlt, h10B, heq.symm⟩
                      rw [this] at h10j; simp at h10j
                    exact (haddr_ne_blk j hneBw (by omega)).trans hr
                · have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
                  cases h01j : st.bv01.testBit (j / dynBlockLayout.b - st.threshold) with
                  | true =>
                    have hneB : j / dynBlockLayout.b ≠ B := fun h => by
                      rw [h, h01B] at h01j; simp at h01j
                    have hji : j ≠ i := fun h => hneB (by rw [h])
                    simp only [hji, ↓reduceIte]
                    rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j]
                    rw [bvRead_ge_bv01 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j] at hr
                    exact (haddr_ne_blk j (by omega) hneB).trans hr
                  | false =>
                    cases h10j : st.bv10.testBit (j / dynBlockLayout.b - st.threshold) with
                    | true =>
                      rw [bvRead_ge_bv10 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                        h01j h10j]
                      rw [bvRead_ge_bv10 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j] at hr
                      dsimp only [st1']
                      rw [Function.update_of_ne (Ne.symm (haddr_ne_ptr _))]
                      by_cases hBjB : j / dynBlockLayout.b = B
                      · rw [hBjB] at hr ⊢
                        by_cases hji : j = i
                        · subst hji; simp [addr, B_w, B]
                        · have hmod_ne : j % dynBlockLayout.b ≠ i % dynBlockLayout.b := by
                            intro hmeq
                            have h1 := Nat.div_add_mod j dynBlockLayout.b
                            have h2 := Nat.div_add_mod i dynBlockLayout.b
                            change dynBlockLayout.b * B + i % dynBlockLayout.b = i at h2
                            rw [hBjB, hmeq] at h1
                            exact hji (by omega)
                          have hne_addr :
                              dynBlockLayout.chainedDataAddr B_w B (j % dynBlockLayout.b) ≠
                                addr := fun heq =>
                            hmod_ne (congrArg Fin.val
                              (hre.1 (a₁ := ⟨j % dynBlockLayout.b, Nat.mod_lt j (by decide)⟩)
                                (a₂ := ⟨i % dynBlockLayout.b, hmod_lt⟩) heq))
                          rw [Function.update_of_ne hne_addr]
                          simp only [hji, ↓reduceIte]; exact hr
                      · have hji : j ≠ i := fun h => hBjB (by rw [h])
                        simp only [hji, ↓reduceIte]
                        have hneW : st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠ B_w :=
                          fun heq => hBjB (hbv.hbv10_wf.2 _ B hge hBjlt h10j hgeB hBlt h10B heq)
                        have hBwlt' := (hbv.hbv10_wf.1 _ hge hBjlt h10j).2.1
                        have hdiv := chainedDataAddr_div_mem (by omega :
                          st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠
                            j / dynBlockLayout.b) (Nat.mod_lt j (by decide))
                        rw [haddr_ne_blk]
                        · exact hr
                        · rcases hdiv with h1 | h1
                          · rw [h1]; exact hneW
                          · omega
                        · rcases hdiv with h1 | h1
                          · omega
                          · rw [h1]; exact hBjB
                    | false =>
                      have hneB : j / dynBlockLayout.b ≠ B := fun h => by
                        rw [h, h10B] at h10j; simp at h10j
                      have hji : j ≠ i := fun h => hneB (by rw [h])
                      simp only [hji, ↓reduceIte]
                      rw [bvRead_ge_00 (st := st1') hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge
                        hBjlt h01j h10j]
                      rw [bvRead_ge_00 hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j]
                        at hr
                      exact hr,
              hbvBase := hbv.hbvBase, hbvEnd := hbv.hbvEnd, hwin := hbv.hwin,
              hbvz := hbv.hbvz, hclean := hbv.hclean,
              hbirth := by
                obtain ⟨birth, hbr, hsep⟩ := hbv.hbirth
                exact ⟨birth, fun B' h1 h2 h3 => by
                  dsimp only [st1'] at h1 h2 h3 ⊢
                  exact ⟨by have := (hbr B' h1 h2 h3).1; omega, (hbr B' h1 h2 h3).2⟩, hsep⟩,
              hbv10_wf := by
                refine ⟨fun Bu' h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
                · obtain ⟨h01, hlt, hbk⟩ := hbv.hbv10_wf.1 Bu' h1 h2 h3
                  dsimp only [st1']
                  rw [Function.update_of_ne (Ne.symm (haddr_ne_ptr Bu')),
                    Function.update_of_ne (Ne.symm (haddr_ne_ptr _))]
                  exact ⟨h01, hlt, hbk⟩
                · dsimp only [st1'] at heq
                  rw [Function.update_of_ne (Ne.symm (haddr_ne_ptr B₁)),
                    Function.update_of_ne (Ne.symm (haddr_ne_ptr B₂))] at heq
                  exact hbv.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq }
          rw [hst1_eq]
          refine ⟨hst1_bv, ?_⟩
          rw [bvMode_pot hst1_bv, bvMode_pot hbv]
        | false =>
          -- Subcase 2c: `00` unwritten block `B`: init `B`, write `x`, set `bv01[B - t]`.
          set offB := B - st.threshold
          set mem1 := Function.update (initBlockMem st.mem B st.initVal) i x
          set st1' : DynBlockState w := { st with mem := mem1, bv01 := st.bv01 ||| (1 <<< offB) }
          have hst1_eq : st1 = st1' := by
            simp [st1, st1', hBt, hbv.hbvBase, h01B, h10B, offB, mem1]
          have hmem_other : ∀ a, a / dynBlockLayout.b ≠ B → mem1 a = st.mem a := fun a ha => by
            dsimp only [mem1]
            rw [Function.update_of_ne (fun h => ha (by rw [h])), initBlockMem_ne ha]
          have hnot10B : ∀ Bu', st.threshold ≤ Bu' → Bu' < st.numBlocks →
              st.bv10.testBit (Bu' - st.threshold) = true → Bu' ≠ B := fun Bu' _ _ h3 heq => by
            subst heq; rw [h10B] at h3; simp at h3
          have hst1_bv : BvModeState w 0 mb' st1' :=
            { hN := hbv.hN.trans hmb'_N.symm, hinit := hbv.hinit.trans hmb'_iv.symm,
              hinit_bd := hbv.hinit_bd, hfull := hbv.hfull, huc := hbv.huc, ht_lt := hbv.ht_lt,
              hN_bd := hbv.hN_bd,
              hmem_bd := fun a => by
                dsimp only [st1', mem1]
                by_cases ha : a = i
                · rw [ha, Function.update_self]; exact hx
                · rw [Function.update_of_ne ha]; exact initBlockMem_bd hbv.hmem_bd hbv.hinit_bd a,
              hread := fun j hj => by
                rw [hmb'_val j]
                have hBjlt : j / dynBlockLayout.b < st.numBlocks :=
                  (Nat.div_lt_iff_lt_mul (by decide)).mpr hj
                have hr := hbv.hread j hj
                by_cases hBjt : j / dynBlockLayout.b < st.threshold
                · have hji : j ≠ i := fun h => by rw [h] at hBjt; omega
                  simp only [hji, ↓reduceIte]
                  have his_eq : isBv10Written st1' (j / dynBlockLayout.b) =
                      isBv10Written st (j / dynBlockLayout.b) := by
                    simp only [isBv10Written_eq]; dsimp only [st1']
                    rw [decide_eq_decide, hbv.hbvBase, hbv.hbvEnd,
                      hmem_other _ (by rw [ptrAddr_div]; omega)]
                    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
                    · rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B _ h2 h4 h5)] at h6
                      exact ⟨h1, h2, h3, h4, h5, h6⟩
                    · rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B _ h2 h4 h5)]
                      exact ⟨h1, h2, h3, h4, h5, h6⟩
                  cases h10j : isBv10Written st (j / dynBlockLayout.b) with
                  | true =>
                    rw [bvRead_lt_bv10 (st := st1') hbv.hfull hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_bv10 hbv.hfull hBjt h10j] at hr; exact hr
                  | false =>
                    rw [bvRead_lt_plain (st := st1') hbv.hfull hbv.huc hBjt (his_eq.trans h10j)]
                    rw [bvRead_lt_plain hbv.hfull hbv.huc hBjt h10j] at hr
                    exact (hmem_other j (by omega)).trans hr
                · have hge : st.threshold ≤ j / dynBlockLayout.b := by omega
                  by_cases hBjB : j / dynBlockLayout.b = B
                  · have h01' :
                        st1'.bv01.testBit (j / dynBlockLayout.b - st1'.threshold) = true := by
                      dsimp only [st1']; rw [testBit_or_one_shiftLeft, hBjB]; simp [offB]
                    rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01']
                    dsimp only [st1', mem1]
                    by_cases hji : j = i
                    · subst hji; simp
                    · rw [Function.update_of_ne hji, initBlockMem_eq hBjB]
                      simp only [hji, ↓reduceIte]
                      rw [bvRead_ge_00 hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge hBjlt
                        (by rw [hBjB]; exact h01B) (by rw [hBjB]; exact h10B)] at hr
                      exact hr
                  · have hji : j ≠ i := fun h => hBjB (by rw [h])
                    have hneO : j / dynBlockLayout.b - st.threshold ≠ offB := by
                      dsimp only [offB]; omega
                    have h01eq : st1'.bv01.testBit (j / dynBlockLayout.b - st.threshold) =
                        st.bv01.testBit (j / dynBlockLayout.b - st.threshold) := by
                      dsimp only [st1']; rw [testBit_or_one_shiftLeft]; simp [hneO]
                    simp only [hji, ↓reduceIte]
                    cases h01j : st.bv01.testBit (j / dynBlockLayout.b - st.threshold) with
                    | true =>
                      rw [bvRead_ge_bv01 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                        (h01eq.trans h01j)]
                      rw [bvRead_ge_bv01 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j] at hr
                      exact (hmem_other j hBjB).trans hr
                    | false =>
                      cases h10j : st.bv10.testBit (j / dynBlockLayout.b - st.threshold) with
                      | true =>
                        rw [bvRead_ge_bv10 (st := st1') hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt
                          (h01eq.trans h01j) h10j]
                        rw [bvRead_ge_bv10 hbv.hfull hbv.hbvBase hbv.hbvEnd hge hBjlt h01j h10j]
                          at hr
                        have hBwlt := (hbv.hbv10_wf.1 _ hge hBjlt h10j).2.1
                        dsimp only [st1']
                        rw [hmem_other (dynBlockLayout.ptrAddr (j / dynBlockLayout.b))
                          (by rw [ptrAddr_div]; exact hBjB)]
                        have hdiv := chainedDataAddr_div_mem (by omega :
                          st.mem (dynBlockLayout.ptrAddr (j / dynBlockLayout.b)) ≠
                            j / dynBlockLayout.b) (Nat.mod_lt j (by decide))
                        rw [hmem_other]
                        · exact hr
                        · rcases hdiv with h1 | h1
                          · omega
                          · rw [h1]; exact hBjB
                      | false =>
                        rw [bvRead_ge_00 (st := st1') hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge
                          hBjlt (h01eq.trans h01j) h10j]
                        rw [bvRead_ge_00 hbv.hfull hbv.huc hbv.hbvBase hbv.hbvEnd hge hBjlt
                          h01j h10j] at hr
                        exact hr,
              hbvBase := hbv.hbvBase, hbvEnd := hbv.hbvEnd, hwin := hbv.hwin,
              hbvz := fun k hk => by
                dsimp only [st1'] at hk ⊢
                have hne : k ≠ offB := by dsimp only [offB]; omega
                rw [testBit_or_one_shiftLeft]
                have hz := hbv.hbvz k hk
                simp [hz.1, hz.2, hne],
              hclean := hbv.hclean,
              hbirth := birth_insert_zero hbv.hwin hgeB hBlt hbv.hbirth,
              hbv10_wf := by
                refine ⟨fun Bu' h1 h2 h3 => ?_, fun B₁ B₂ h1 h2 h3 h4 h5 h6 heq => ?_⟩
                · dsimp only [st1'] at h1 h2 h3 ⊢
                  obtain ⟨h01, hlt, hbk⟩ := hbv.hbv10_wf.1 Bu' h1 h2 h3
                  have hneB := hnot10B Bu' h1 h2 h3
                  have hneO : Bu' - st.threshold ≠ offB := by dsimp only [offB]; omega
                  rw [testBit_or_one_shiftLeft,
                    hmem_other _ (by rw [ptrAddr_div]; exact hneB),
                    hmem_other _ (by rw [ptrAddr_div]; omega)]
                  exact ⟨by simp [h01, hneO], hlt, hbk⟩
                · dsimp only [st1'] at h1 h2 h3 h4 h5 h6 heq
                  rw [hmem_other _ (by rw [ptrAddr_div]; exact hnot10B B₁ h1 h2 h3),
                    hmem_other _ (by rw [ptrAddr_div]; exact hnot10B B₂ h4 h5 h6)] at heq
                  exact hbv.hbv10_wf.2 B₁ B₂ h1 h2 h3 h4 h5 h6 heq }
          rw [hst1_eq]
          refine ⟨hst1_bv, ?_⟩
          rw [bvMode_pot hst1_bv, bvMode_pot hbv]
  simp only [dynBlockWriteBitvec_eq]
  change DynBlockRep w mb' (advanceBitvecOnce (advanceBitvecOnce st1)) ∧
    dynBlockPot w (advanceBitvecOnce (advanceBitvecOnce st1)) ≤ dynBlockPot w st
  obtain ⟨hstep1, hpot1⟩ := advanceBitvecOnce_spec hst1.1
  rcases hstep1 with ⟨hfull2, hrep2⟩ | hbv2
  · rw [advanceBitvecOnce_of_fullInit hrep2 hfull2]
    exact ⟨hrep2, le_trans hpot1 hst1.2⟩
  · obtain ⟨hstep2, hpot2⟩ := advanceBitvecOnce_spec hbv2
    rcases hstep2 with ⟨_, hrep3⟩ | hbv3
    · exact ⟨hrep3, le_trans hpot2 (le_trans hpot1 hst1.2)⟩
    · exact ⟨rep_of_bvModeState hbv3, le_trans hpot2 (le_trans hpot1 hst1.2)⟩

end Papers.arxiv_1803_09675
