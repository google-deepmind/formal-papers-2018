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

public import Papers.arxiv_1803_09675.DynamicBlockInv
import Mathlib.Tactic.Linarith

/-!
# Correctness and Amortization of `init`, `read`, and `increase` (`DynBlockState`)

This module proves representation preservation, exact output fidelity, and `O(1)` amortized
potential bounds for the `init`, `read`, and `increase` operations of `dynBlockExecStep`
(`DynamicBlockOps.lean`) with respect to `DynBlockRep` (`DynamicBlockInv.lean`).

## Main results

* `dynBlockExecStep_init_spec`: correctness and `O(1)` potential bound for `init`.
* `dynBlockExecStep_read_spec`: correctness and `O(1)` potential bound for `read`.
* `dynBlockExecStep_increase_spec`: correctness and `O(1)` potential bound for `increase`
  across all modes (Mode `full` → `bitvec`/`chain`, Mode `bitvec` → `bitvec`/`chain`, Mode `chain`
  → `chain`, and no-op `Nnew = N`).
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Address-Range Helpers -/

theorem cell_lt_numBlocks {B o N : ℕ} (hB : B < N) (ho : o < dynBlockLayout.b) :
    dynBlockLayout.cell B o < N * dynBlockLayout.b := by
  simp only [BlockLayout.cell_eq]
  have h1 : (B + 1) * dynBlockLayout.b ≤ N * dynBlockLayout.b :=
    Nat.mul_le_mul_right _ hB
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem ptrAddr_lt_numBlocks {B N : ℕ} (hB : B < N) :
    dynBlockLayout.ptrAddr B < N * dynBlockLayout.b :=
  cell_lt_numBlocks hB (by decide)

theorem sgIdAddr_lt_numBlocks {B N : ℕ} (hB : B < N) :
    dynSgIdAddr B < N * dynBlockLayout.b :=
  cell_lt_numBlocks hB (by decide)

theorem slotAddr_lt_numBlocks {B N : ℕ} (hB : B < N) :
    dynSlotAddr B < N * dynBlockLayout.b :=
  cell_lt_numBlocks hB (by decide)

theorem chainedDataAddr_lt_numBlocks {B_w B_u N r : ℕ} (hBw : B_w < N) (hBu : B_u < N)
    (hr : r < dynBlockLayout.b) :
    dynBlockLayout.chainedDataAddr B_w B_u r < N * dynBlockLayout.b := by
  simp only [BlockLayout.chainedDataAddr_eq_ite]
  split_ifs with h
  · exact cell_lt_numBlocks hBw (by
      rw [dynBlockLayout_userInWritten] at h; rw [dynBlockLayout_b, dynBlockLayout_cW]; omega)
  · exact cell_lt_numBlocks hBu (by
      rw [dynBlockLayout_userInWritten] at h ⊢; rw [dynBlockLayout_b] at hr ⊢
      rw [dynBlockLayout_cU]; omega)

/-! ## Section 2: `init` and `read` Specifications -/

private theorem lookupSgWritten_of_sgMap_none {w : ℕ} {st : DynBlockState w}
    (h : ∀ id, st.sgMap id = none) (B : ℕ) : lookupSgWritten st B = none := by
  simp only [lookupSgWritten_eq]
  split_ifs
  · simp [h]
  · rfl
  · rfl

private theorem lookupSgUnwritten_of_sgMap_none {w : ℕ} {st : DynBlockState w}
    (h : ∀ id, st.sgMap id = none) (B : ℕ) : lookupSgUnwritten st B = none := by
  simp only [lookupSgUnwritten_eq]
  split_ifs
  · rw [lookupSgWritten_of_sgMap_none h]
  · rfl
  · rfl

theorem dynBlockExecStep_init_spec (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w)
    (N initv : ℕ) (garbage : ℕ → ℕ)
    (hv : dynBlockValid w mb (.init N initv garbage)) :
    let r := dynBlockExecStep w st (.init N initv garbage)
    DynBlockRep w (dynBlockStep mb (.init N initv garbage)).1 r.1 ∧
    r.2.1 = (dynBlockStep mb (.init N initv garbage)).2 ∧
    r.2.2 + dynBlockPot w r.1 ≤ 65 + dynBlockPot w st := by
  obtain ⟨hNbd, hiv, hgarb⟩ := hv
  simp only [dynBlockExecStep_init, dynBlockStep_init]
  by_cases h0 : N = 0
  · subst h0
    simp only [↓reduceIte]
    have hrep' : DynBlockRep w ⟨0, initv, fun _ => initv⟩
        { DynBlockState.empty w with mem := garbage, initVal := initv } :=
      { hN := rfl, hinit := rfl, hinit_bd := hiv, ht_le := le_rfl,
        hN_bd := hNbd, hmem_bd := hgarb,
        hread := fun i hi => by simp at hi,
        hmode_full := fun _ => by simp,
        hmode_bv := fun h => by simp at h,
        hbv_win := fun h => by simp at h,
        hbv01_birth := fun h => by simp at h,
        hbv10_wf := fun h => by simp at h,
        hchain_ver := fun h => by simp at h,
        hchain_inv := fun h => by simp at h,
        hchain_wf := fun h => by simp at h,
        hchain_drain := fun h => by simp at h }
    refine ⟨hrep', trivial, ?_⟩
    rw [dynBlockPot_of_fullInit hrep' rfl]
    omega
  · by_cases hle : N ≤ 64 * w
    · simp only [h0, hle, ↓reduceIte]
      have hrep' : DynBlockRep w ⟨N, initv, fun _ => initv⟩
          { DynBlockState.empty w with
              mem := garbage, fullInit := false, numBlocks := N, initVal := initv,
              bvBase := 0, bvEnd := N } :=
        { hN := rfl, hinit := rfl, hinit_bd := hiv, ht_le := Nat.zero_le N,
          hN_bd := hNbd, hmem_bd := hgarb,
          hread := fun i _ => by
            simp only [dynBlockRead_eq]
            simp [lookupSgUnwritten_eq],
          hmode_full := fun h => by simp at h,
          hmode_bv := fun _ _ => by simp; omega,
          hbv_win := fun _ => by simp; omega,
          hbv01_birth := fun _ => ⟨fun _ => 0, by simp,
            by simp⟩,
          hbv10_wf := fun _ => by simp,
          hchain_ver := fun h => by simp at h,
          hchain_inv := fun h => by simp at h,
          hchain_wf := fun h => by simp at h,
          hchain_drain := fun h => by simp at h }
      refine ⟨hrep', trivial, ?_⟩
      rw [dynBlockPot_of_not_useChain hrep' rfl]
      simp only [activeBv10Count_eq]
      simp [bvPopcount_zero]
    · simp only [h0, hle, ↓reduceIte]
      set st' : DynBlockState w :=
        { DynBlockState.empty w with
            mem := garbage, fullInit := false, numBlocks := N, initVal := initv, useChain := true }
      have hpos : 0 < N := by omega
      have hw13 : 13 ≤ w := by
        have hlt : 4096 < 2 ^ w := by
          rw [dynBlockLayout_b] at hNbd
          have : 1 * 4096 ≤ N * 4096 := Nat.mul_le_mul_right 4096 hpos
          omega
        by_contra hlt13
        have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
        have h4096 : 2 ^ 12 = 4096 := by decide
        omega
      have hfree : dynFreeBlocks st' = N := by
        simp only [dynFreeBlocks_eq, activeBv01Count_eq]
        simp [st', bvPopcount_zero]
      have hlu_none : ∀ B, lookupSgUnwritten st' B = none :=
        lookupSgUnwritten_of_sgMap_none (fun _ => rfl)
      have hrep' : DynBlockRep w ⟨N, initv, fun _ => initv⟩ st' :=
        { hN := rfl, hinit := rfl, hinit_bd := hiv, ht_le := Nat.zero_le N,
          hN_bd := hNbd, hmem_bd := hgarb,
          hread := fun i _ => by
            simp only [dynBlockRead_eq]
            rw [show st'.fullInit = false from rfl, show st'.threshold = 0 from rfl,
              show st'.bv01 = 0 from rfl, show st'.bv10 = 0 from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero, Nat.zero_testBit,
              and_false, hlu_none]
            rfl,
          hmode_full := fun h => by simp [st'] at h,
          hmode_bv := fun _ h => by simp [st'] at h,
          hbv_win := fun _ => by simp [st'],
          hbv01_birth := fun _ => ⟨fun _ => 0, by simp [st'],
            by simp [st']⟩,
          hbv10_wf := fun _ => by simp [st'],
          hchain_ver := fun _ => ⟨rfl, hpos, [], verDictRep_empty 3 w, rfl,
            by change 0 < 2 * w; omega,
            fun _ hv => by simp at hv, fun _ _ _ h2 => by simp at h2⟩,
          hchain_inv := fun _ => by
            refine ⟨by simp [allActiveSgIds_eq, st'],
              fun _ => by simp [allActiveSgIds_eq, st'],
              List.nodup_nil, fun _ h => by simp [st'] at h,
              fun _ h => by simp [allActiveSgIds_eq, st'] at h,
              by simp [st', sgTotalCount_eq],
              Nat.two_pow_pos w,
              fun _ _ => rfl, fun _ _ => rfl, fun _ h => by simp [st'] at h,
              by simp [st', curChains_eq],
              fun _ h => by simp [st'] at h,
              fun _ h => by simp [st'] at h⟩,
          hchain_wf := fun _ _ _ _ _ h => by simp [st'] at h,
          hchain_drain := fun _ => by
            have hq : oldDrainQ st' = 0 := by
              simp [oldDrainQ_eq, oldSubgroups_eq, st']
            have hcc : curChains st' = 0 := by
              simp [curChains_eq, st']
            rw [hq, hcc, hfree]
            omega }
      refine ⟨hrep', trivial, ?_⟩
      have hpot' : dynBlockPot w st' = 0 := by
        simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, sgMissingSlots_eq,
          sgGoldNum_eq, curChains_eq, activeBv10Count_eq]
        simp [st', bvPopcount_zero, bitsetPopcount_empty]
      change 65 + dynBlockPot w st' ≤ 65 + dynBlockPot w st
      rw [hpot']
      omega

theorem dynBlockExecStep_read_spec (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w) (i : ℕ)
    (hrep : DynBlockRep w mb st) (hv : dynBlockValid w mb (.read i)) :
    let r := dynBlockExecStep w st (.read i)
    DynBlockRep w (dynBlockStep mb (.read i)).1 r.1 ∧
    r.2.1 = (dynBlockStep mb (.read i)).2 ∧
    r.2.2 + dynBlockPot w r.1 ≤ 400 + dynBlockPot w st := by
  have hi_mb : i < mb.numBlocks * dynBlockLayout.b := hv
  have hi : i < st.numBlocks * dynBlockLayout.b := by rw [hrep.hN]; exact hi_mb
  have hwc := dynBlockExecStep_wc_le w st (.read i)
  simp only [dynBlockExecStep_read, dynBlockStep_read] at hwc ⊢
  refine ⟨hrep, ?_, by omega⟩
  rw [hrep.hread i hi, ite_eq_left_iff.mpr (fun h => absurd hi_mb h)]

/-! ## Section 3: `increase` Specification -/

theorem pot_eq_of_fields {w : ℕ} {st st' : DynBlockState w}
    (ht : st'.threshold = st.threshold) (hbb : st'.bvBase = st.bvBase)
    (hbe : st'.bvEnd = st.bvEnd) (h10 : st'.bv10 = st.bv10)
    (hvd : st'.verDict = st.verDict) (hvc : st'.vCur = st.vCur)
    (hsm : st'.sgMap = st.sgMap) (hls : st'.latestSg = st.latestSg)
    (hcf : st'.curFull = st.curFull) (hvs : st'.verSgs = st.verSgs) :
    dynBlockPot w st' = dynBlockPot w st := by
  simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, sgMissingSlots_eq,
    sgGoldNum_eq, curChains_eq, activeBv10Count_eq]
  rw [ht, hbb, hbe, h10, hvd, hvc, hsm, hls, hcf, hvs]

private theorem isBv10Written_eq_of_mem_agree {w : ℕ} {mb : DynBlockModel}
    {st st' : DynBlockState w} (hrep : DynBlockRep w mb st)
    (hmem : ∀ a < st.numBlocks * dynBlockLayout.b, st'.mem a = st.mem a)
    (ht : st'.threshold = st.threshold) (hbb : st'.bvBase = st.bvBase)
    (hbe : st'.bvEnd = st.bvEnd) (h10 : st'.bv10 = st.bv10)
    {B : ℕ} (hB : B < st.threshold) :
    isBv10Written st' B = isBv10Written st B := by
  simp only [isBv10Written_eq]
  rw [ht, hbb, hbe, h10, hmem _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hB hrep.ht_le))]
  rw [decide_eq_decide]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
  · refine ⟨h1, h2, h3, h4, h5, ?_⟩
    by_cases hf : st.fullInit = true
    · have hm := hrep.hmode_full hf
      have htN := hm.1
      have hbeN := hm.2.2.2.1
      omega
    · have hbeN := (hrep.hbv_win (Bool.eq_false_iff.mpr hf)).2.2.1
      rw [← hmem _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h4 hbeN))]; exact h6
  · refine ⟨h1, h2, h3, h4, h5, ?_⟩
    by_cases hf : st.fullInit = true
    · have hm := hrep.hmode_full hf
      have htN := hm.1
      have hbeN := hm.2.2.2.1
      omega
    · have hbeN := (hrep.hbv_win (Bool.eq_false_iff.mpr hf)).2.2.1
      rw [hmem _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h4 hbeN))]; exact h6

private theorem lookupSgWritten_eq_of_mem_agree {w : ℕ} {mb : DynBlockModel}
    {st st' : DynBlockState w} (hrep : DynBlockRep w mb st)
    (hmem : ∀ a < st.numBlocks * dynBlockLayout.b, st'.mem a = st.mem a)
    (huc : st'.useChain = st.useChain) (ht : st'.threshold = st.threshold)
    (hsm : st'.sgMap = st.sgMap) {B : ℕ} (hB : B < st.threshold) :
    lookupSgWritten st' B = lookupSgWritten st B := by
  simp only [lookupSgWritten_eq]
  rw [huc, ht, hsm,
    hmem _ (sgIdAddr_lt_numBlocks (lt_of_lt_of_le hB hrep.ht_le)),
    hmem _ (slotAddr_lt_numBlocks (lt_of_lt_of_le hB hrep.ht_le))]

private theorem lookupSgUnwritten_eq_of_mem_agree {w : ℕ} {mb : DynBlockModel}
    {st st' : DynBlockState w} (hrep : DynBlockRep w mb st)
    (hmem : ∀ a < st.numBlocks * dynBlockLayout.b, st'.mem a = st.mem a)
    (huc : st'.useChain = st.useChain) (ht : st'.threshold = st.threshold)
    (hsm : st'.sgMap = st.sgMap) (hvc : st'.vCur = st.vCur) (hvd : st'.verDict = st.verDict)
    (hge : st.numBlocks ≤ st'.numBlocks) {B : ℕ} (hB : B < st.numBlocks) :
    lookupSgUnwritten st' B = lookupSgUnwritten st B := by
  have hB' : B < st'.numBlocks := lt_of_lt_of_le hB hge
  simp only [lookupSgUnwritten_eq]
  rw [huc, ht, hmem _ (ptrAddr_lt_numBlocks hB)]
  simp only [hB, hB', and_true]
  by_cases h1 : st.useChain = true ∧ st.threshold ≤ B
  · simp only [h1, and_self, ↓reduceIte]
    by_cases h2 : st.mem (dynBlockLayout.ptrAddr B) < st.threshold
    · have hpeq := hmem _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hrep.ht_le))
      have hlw := lookupSgWritten_eq_of_mem_agree hrep hmem huc ht hsm h2
      have hlive : ∀ v, isChainLive st' v B = isChainLive st v B := fun v => by
        simp only [isChainLive_eq]; rw [hvc, hvd]
      rw [hpeq, hlw]
      split_ifs
      · cases lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr B)) with
        | none => rfl
        | some val =>
          rcases val with ⟨sgId, s, e, B_u'⟩
          simp only [hlive]
      · rfl
    · simp [h2]
  · simp [h1]

theorem dynBlockExecStep_increase_spec (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w)
    (Nnew : ℕ) (garbage : ℕ → ℕ)
    (hrep : DynBlockRep w mb st) (hv : dynBlockValid w mb (.increase Nnew garbage)) :
    let r := dynBlockExecStep w st (.increase Nnew garbage)
    DynBlockRep w (dynBlockStep mb (.increase Nnew garbage)).1 r.1 ∧
    r.2.1 = (dynBlockStep mb (.increase Nnew garbage)).2 ∧
    r.2.2 + dynBlockPot w r.1 ≤ 400 + dynBlockPot w st := by
  obtain ⟨hge, hNnew_bd, hgarb⟩ := hv
  have hge' : st.numBlocks ≤ Nnew := by rw [hrep.hN]; exact hge
  set mem' : ℕ → ℕ := fun a =>
    if a < st.numBlocks * dynBlockLayout.b then st.mem a else garbage a
  have hmem'_lt : ∀ a < st.numBlocks * dynBlockLayout.b, mem' a = st.mem a :=
    fun a ha => by simp [mem', ha]
  have hmem'_bd : ∀ a, mem' a < 2 ^ w := fun a => by
    dsimp only [mem']; split_ifs <;> [exact hrep.hmem_bd a; exact hgarb a]
  simp only [dynBlockExecStep_increase, dynBlockStep_increase]
  by_cases hsame : Nnew = st.numBlocks
  · simp only [hsame, ↓reduceIte]
    set st' : DynBlockState w := { st with mem := mem' }
    have hbv10_eq : ∀ B < st.threshold, isBv10Written st' B = isBv10Written st B :=
      fun _ hB => isBv10Written_eq_of_mem_agree (st' := st') hrep hmem'_lt rfl rfl rfl rfl hB
    have hlw_eq : ∀ B < st.threshold, lookupSgWritten st' B = lookupSgWritten st B :=
      fun _ hB => lookupSgWritten_eq_of_mem_agree (st' := st') hrep hmem'_lt rfl rfl rfl hB
    have hlu_eq : ∀ B < st.numBlocks, lookupSgUnwritten st' B = lookupSgUnwritten st B :=
      fun _ hB => lookupSgUnwritten_eq_of_mem_agree (st' := st') hrep hmem'_lt rfl rfl rfl rfl rfl
        le_rfl hB
    have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b,
        (dynBlockRead st' i).1 =
          if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal := by
      intro i hi
      have hiN : i < st.numBlocks * dynBlockLayout.b := hi
      have hB : i / dynBlockLayout.b < st.numBlocks :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr hiN
      rw [ite_eq_left_iff.mpr (fun h => absurd (hrep.hN ▸ hiN) h), ← hrep.hread i hiN]
      simp only [dynBlockRead_eq]
      rw [show st'.fullInit = st.fullInit from rfl, show st'.threshold = st.threshold from rfl,
        show st'.bvBase = st.bvBase from rfl, show st'.bvEnd = st.bvEnd from rfl,
        show st'.bv01 = st.bv01 from rfl, show st'.bv10 = st.bv10 from rfl,
        show st'.initVal = st.initVal from rfl]
      cases hf : st.fullInit with
      | true =>
        simp only [↓reduceIte]; exact hmem'_lt i hiN
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hBt : i / dynBlockLayout.b < st.threshold
        · simp only [hBt, ↓reduceIte]
          rw [hbv10_eq _ hBt]
          split_ifs
          · rfl
          · rw [hlw_eq _ hBt]
            cases lookupSgWritten st (i / dynBlockLayout.b) with
            | none => exact hmem'_lt i hiN
            | some _ => rfl
        · simp only [hBt, ↓reduceIte]
          split_ifs with h01 h10
          · exact hmem'_lt i hiN
          · have hBwlt : st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) < st.threshold :=
              ((hrep.hbv10_wf hf).1 _ (by omega) h10.2.1 h10.2.2).2.1
            change mem' (dynBlockLayout.chainedDataAddr
              (mem' (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))) _ _) = _
            rw [hmem'_lt _ (ptrAddr_lt_numBlocks hB)]
            exact hmem'_lt _ (chainedDataAddr_lt_numBlocks (lt_of_lt_of_le hBwlt hrep.ht_le) hB
              (Nat.mod_lt i (by decide)))
          · rw [hlu_eq _ hB]
            cases hlu : lookupSgUnwritten st (i / dynBlockLayout.b) with
            | none => rfl
            | some val =>
              rcases val with ⟨sgId, s, e, B_w⟩
              have hc : st.useChain = true := by
                cases huc : st.useChain with
                | true => rfl
                | false => rw [lookupSgUnwritten_of_useChain_false huc] at hlu; simp at hlu
              obtain ⟨hsg, hv, hp, _⟩ := (lookupSgUnwritten_some_iff hrep hc _ sgId s e B_w).mp hlu
              have hBwlt : B_w < st.threshold := by
                rw [← hp]; exact (hrep.hchain_wf hc sgId e s _ hsg hv).1
              exact hmem'_lt _ (chainedDataAddr_lt_numBlocks (lt_of_lt_of_le hBwlt hrep.ht_le) hB
                (Nat.mod_lt i (by decide)))
    have hrep' : DynBlockRep w ⟨Nnew, mb.initVal,
        fun i => if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal⟩ st' :=
      { hN := hsame.symm, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
        ht_le := hrep.ht_le, hN_bd := hrep.hN_bd, hmem_bd := hmem'_bd, hread := hread',
        hmode_full := hrep.hmode_full, hmode_bv := hrep.hmode_bv, hbv_win := hrep.hbv_win,
        hbv01_birth := hrep.hbv01_birth,
        hbv10_wf := fun hf => by
          obtain ⟨hw1, hw2⟩ := hrep.hbv10_wf hf
          have hbe := (hrep.hbv_win hf).2.2.1
          refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
          · obtain ⟨h01, hlt, hbk⟩ := hw1 Bu h1 h2 h3
            dsimp only [st']
            rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hbe)),
              hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]
            exact ⟨h01, hlt, hbk⟩
          · dsimp only [st'] at heq
            rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hbe)),
              hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h5 hbe))] at heq
            exact hw2 B1 B2 h1 h2 h3 h4 h5 h6 heq,
        hchain_ver := hrep.hchain_ver, hchain_inv := hrep.hchain_inv,
        hchain_wf := fun hc sgId e s Bu hsg hv => by
          obtain ⟨hlt, h1, h2, h3, h4, h5⟩ := hrep.hchain_wf hc sgId e s Bu hsg hv
          have hbe := (hrep.hbv_win (hrep.hchain_ver hc).1).2.2.1
          dsimp only [st']
          refine ⟨hlt,
            by rw [hmem'_lt _ (sgIdAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]; exact h1,
            by rw [hmem'_lt _ (slotAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]; exact h2,
            fun Bu' ha hb hc' => by
              rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hb hbe))]
              exact h3 Bu' ha hb hc',
            h4, fun hlive => ?_⟩
          obtain ⟨ha, hb, hc', hd, he, hf⟩ := h5 hlive
          exact ⟨ha, hb,
            by rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]; exact hc',
            by rw [hmem'_lt _ (ptrAddr_lt_numBlocks hb)]; exact hd, he, hf⟩,
        hchain_drain := hrep.hchain_drain }
    rw [hsame] at hrep'
    refine ⟨hrep', trivial, ?_⟩
    rw [pot_eq_of_fields (st := st) (st' := st') rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    omega
  · have hltN : st.numBlocks < Nnew := by omega
    have hw13 : 13 ≤ w := by
      have hlt : 4096 < 2 ^ w := by
        rw [dynBlockLayout_b] at hNnew_bd
        have : 1 * 4096 ≤ Nnew * 4096 := Nat.mul_le_mul_right 4096 (by omega)
        omega
      by_contra hlt13
      have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      have h4096 : 2 ^ 12 = 4096 := by decide
      omega
    cases hfull : st.fullInit with
    | true =>
      have hm := hrep.hmode_full hfull
      simp only [hsame, ↓reduceIte]
      by_cases hwin : Nnew - st.numBlocks ≤ 64 * w
      · simp only [hwin, ↓reduceIte]
        set st' : DynBlockState w :=
          { st with
              mem := mem', fullInit := false, numBlocks := Nnew,
              useChain := false, bvBase := st.numBlocks, bvEnd := Nnew, bv01 := 0, bv10 := 0 }
        have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b,
            (dynBlockRead st' i).1 =
              if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal := by
          intro i _
          simp only [dynBlockRead_eq]
          rw [show st'.fullInit = false from rfl, show st'.threshold = st.numBlocks from hm.1,
            show st'.bv01 = 0 from rfl, show st'.bv10 = 0 from rfl]
          by_cases hlt : i < st.numBlocks * dynBlockLayout.b
          · have hB : i / dynBlockLayout.b < st.numBlocks :=
              (Nat.div_lt_iff_lt_mul (by decide)).mpr hlt
            have h10 : isBv10Written st' (i / dynBlockLayout.b) = false := by
              simp only [isBv10Written_eq]; simp [st']
            have hlw : lookupSgWritten st' (i / dynBlockLayout.b) = none :=
              lookupSgWritten_of_useChain_false rfl _
            simp only [Bool.false_eq_true, ↓reduceIte, hB, h10, hlw]
            rw [ite_eq_left_iff.mpr (fun h => absurd (hrep.hN ▸ hlt) h)]
            change mem' i = mb.val i
            rw [hmem'_lt i hlt]
            have hr := hrep.hread i hlt
            simp only [dynBlockRead_eq] at hr; rw [hfull] at hr; exact hr
          · have hB : ¬(i / dynBlockLayout.b < st.numBlocks) := by
              intro h; exact hlt ((Nat.div_lt_iff_lt_mul (by decide)).mp h)
            have hlu : lookupSgUnwritten st' (i / dynBlockLayout.b) = none :=
              lookupSgUnwritten_of_useChain_false rfl _
            simp only [Bool.false_eq_true, ↓reduceIte, hB, Nat.zero_testBit, and_false, hlu]
            rw [ite_eq_right_iff.mpr (fun h => absurd (hrep.hN ▸ h) hlt)]
            exact hrep.hinit
        have hrep' : DynBlockRep w ⟨Nnew, mb.initVal,
            fun i => if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal⟩ st' :=
          { hN := rfl, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
            ht_le := by dsimp only [st']; omega,
            hN_bd := hNnew_bd, hmem_bd := hmem'_bd, hread := hread',
            hmode_full := fun h => by simp [st'] at h,
            hmode_bv := fun _ _ => by
              dsimp only [st']
              exact ⟨by omega, hm.1.symm, rfl, by omega, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
                hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1,
                hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
            hbv_win := fun _ => by
              dsimp only [st']; exact ⟨by omega, by omega, le_rfl, hwin, fun _ _ => by simp⟩,
            hbv01_birth := fun _ => ⟨fun _ => 0, by simp [st'], by simp [st']⟩,
            hbv10_wf := fun _ => by simp [st'],
            hchain_ver := fun h => by simp [st'] at h,
            hchain_inv := fun h => by simp [st'] at h,
            hchain_wf := fun h => by simp [st'] at h,
            hchain_drain := fun h => by simp [st'] at h }
        refine ⟨hrep', trivial, ?_⟩
        rw [dynBlockPot_of_not_useChain hrep' rfl]
        simp only [activeBv10Count_eq]
        simp only [st', Nat.zero_shiftRight, bvPopcount_zero]
        omega
      · simp only [hwin, ↓reduceIte]
        set st' : DynBlockState w :=
          { st with
              mem := mem', fullInit := false, numBlocks := Nnew,
              useChain := true, bvBase := st.numBlocks, bvEnd := st.numBlocks,
              bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
        have hlw_none : ∀ B, lookupSgWritten st' B = none :=
          lookupSgWritten_of_sgMap_none (fun _ => rfl)
        have hlu_none : ∀ B, lookupSgUnwritten st' B = none :=
          lookupSgUnwritten_of_sgMap_none (fun _ => rfl)
        have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b,
            (dynBlockRead st' i).1 =
              if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal := by
          intro i _
          simp only [dynBlockRead_eq]
          rw [show st'.fullInit = false from rfl, show st'.threshold = st.numBlocks from hm.1,
            show st'.bv01 = 0 from rfl, show st'.bv10 = 0 from rfl]
          by_cases hlt : i < st.numBlocks * dynBlockLayout.b
          · have hB : i / dynBlockLayout.b < st.numBlocks :=
              (Nat.div_lt_iff_lt_mul (by decide)).mpr hlt
            have h10 : isBv10Written st' (i / dynBlockLayout.b) = false := by
              simp only [isBv10Written_eq]; simp [st']
            simp only [Bool.false_eq_true, ↓reduceIte, hB, h10, hlw_none]
            rw [ite_eq_left_iff.mpr (fun h => absurd (hrep.hN ▸ hlt) h)]
            change mem' i = mb.val i
            rw [hmem'_lt i hlt]
            have hr := hrep.hread i hlt
            simp only [dynBlockRead_eq] at hr; rw [hfull] at hr; exact hr
          · have hB : ¬(i / dynBlockLayout.b < st.numBlocks) := by
              intro h; exact hlt ((Nat.div_lt_iff_lt_mul (by decide)).mp h)
            simp only [Bool.false_eq_true, ↓reduceIte, hB, Nat.zero_testBit, and_false, hlu_none]
            rw [ite_eq_right_iff.mpr (fun h => absurd (hrep.hN ▸ h) hlt)]
            exact hrep.hinit
        have hfree' : dynFreeBlocks st' = Nnew - st.numBlocks := by
          simp only [dynFreeBlocks_eq, activeBv01Count_eq]
          simp [st', hm.1, bvPopcount_zero]
        have hrep' : DynBlockRep w ⟨Nnew, mb.initVal,
            fun i => if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal⟩ st' :=
          { hN := rfl, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
            ht_le := by dsimp only [st']; omega,
            hN_bd := hNnew_bd, hmem_bd := hmem'_bd, hread := hread',
            hmode_full := fun h => by simp [st'] at h,
            hmode_bv := fun _ h => by simp [st'] at h,
            hbv_win := fun _ => by dsimp only [st']; exact ⟨by omega, le_rfl, by omega,
              by omega, fun _ _ => by simp⟩,
            hbv01_birth := fun _ => ⟨fun _ => 0, by simp [st'], by simp [st']⟩,
            hbv10_wf := fun _ => by simp [st'],
            hchain_ver := fun _ => ⟨rfl, by dsimp only [st']; omega, [], verDictRep_empty 3 w,
              rfl, by change 0 < 2 * w; omega,
              fun _ hv => by simp at hv, fun _ _ _ h2 => by simp at h2⟩,
            hchain_inv := fun _ => by
              refine ⟨by simp [allActiveSgIds_eq, st'], fun _ => by simp [allActiveSgIds_eq, st'],
                List.nodup_nil, fun _ h => by simp [st'] at h,
                fun _ h => by simp [allActiveSgIds_eq, st'] at h,
                by simp [st', sgTotalCount_eq], Nat.two_pow_pos w,
                fun _ _ => rfl, fun _ _ => rfl, fun _ h => by simp [st'] at h,
                by simp [st', curChains_eq],
                fun _ h => by simp [st'] at h, fun _ h => by simp [st'] at h⟩,
            hchain_wf := fun _ _ _ _ _ h => by simp [st'] at h,
            hchain_drain := fun _ => by
              have hq : oldDrainQ st' = 0 := by simp [oldDrainQ_eq, oldSubgroups_eq, st']
              have hcc : curChains st' = 0 := by simp [curChains_eq, st']
              rw [hq, hcc, hfree']; omega }
        refine ⟨hrep', trivial, ?_⟩
        have hpot' : dynBlockPot w st' = 0 := by
          simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, sgMissingSlots_eq,
            sgGoldNum_eq, curChains_eq, activeBv10Count_eq]
          simp [st', bvPopcount_zero, bitsetPopcount_empty]
        change 65 + dynBlockPot w st' ≤ 400 + dynBlockPot w st
        rw [hpot']; omega
    | false =>
      simp only [hsame, ↓reduceIte, Bool.false_eq_true]
      cases huc : st.useChain with
      | false =>
        have hmbv := hrep.hmode_bv hfull huc
        obtain ⟨hbt, hbbe, hbeN, hbvlen, hbvz⟩ := hrep.hbv_win hfull
        obtain ⟨hwf1, hwf2⟩ := hrep.hbv10_wf hfull
        simp only [Bool.not_false, ↓reduceIte]
        by_cases hwin : Nnew - st.threshold ≤ 64 * w
        · simp only [hwin, ↓reduceIte]
          set st' : DynBlockState w :=
            { st with
                mem := mem', fullInit := false, numBlocks := Nnew,
                useChain := false, bvEnd := Nnew }
          have hbv10_eq : ∀ B < st.threshold, isBv10Written st' B = isBv10Written st B := by
            intro B hB
            simp only [isBv10Written_eq]
            rw [show st'.threshold = st.threshold from rfl, show st'.bvBase = st.bvBase from rfl,
              show st'.bvEnd = Nnew from rfl, show st'.bv10 = st.bv10 from rfl,
              show st'.mem = mem' from rfl,
              hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hB hrep.ht_le))]
            rw [decide_eq_decide]
            constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
            · have hlt_old : st.mem (dynBlockLayout.ptrAddr B) < st.bvEnd := by
                by_contra hge0
                have hzero := (hbvz (st.mem (dynBlockLayout.ptrAddr B) - st.bvBase) (by omega)).2
                rw [hzero] at h5; simp at h5
              refine ⟨h1, h2, h3, hlt_old, h5, ?_⟩
              rw [← hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt_old hbeN))]; exact h6
            · refine ⟨h1, h2, h3, by omega, h5, ?_⟩
              rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h4 hbeN))]; exact h6
          have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b,
              (dynBlockRead st' i).1 =
                if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal := by
            intro i _
            by_cases hlt : i < st.numBlocks * dynBlockLayout.b
            · have hB : i / dynBlockLayout.b < st.numBlocks :=
                (Nat.div_lt_iff_lt_mul (by decide)).mpr hlt
              rw [ite_eq_left_iff.mpr (fun h => absurd (hrep.hN ▸ hlt) h), ← hrep.hread i hlt]
              simp only [dynBlockRead_eq]
              rw [show st'.fullInit = false from rfl, hfull,
                show st'.threshold = st.threshold from rfl,
                show st'.bvBase = st.bvBase from rfl, show st'.bvEnd = Nnew from rfl,
                show st'.bv01 = st.bv01 from rfl, show st'.bv10 = st.bv10 from rfl,
                show st'.initVal = st.initVal from rfl]
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hBt : i / dynBlockLayout.b < st.threshold
              · simp only [hBt, ↓reduceIte]
                rw [hbv10_eq _ hBt]
                split_ifs
                · rfl
                · rw [lookupSgWritten_of_useChain_false rfl,
                    lookupSgWritten_of_useChain_false huc]
                  exact hmem'_lt i hlt
              · simp only [hBt, ↓reduceIte]
                have h1 : st.bvBase ≤ i / dynBlockLayout.b := by omega
                have h2 : i / dynBlockLayout.b < st.bvEnd := by omega
                have h3 : i / dynBlockLayout.b < Nnew := by omega
                simp only [h1, h2, h3, true_and]
                split_ifs with h01 h10
                · exact hmem'_lt i hlt
                · have hBwlt : st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) <
                      st.threshold := (hwf1 _ (by omega) h2 h10).2.1
                  change mem' (dynBlockLayout.chainedDataAddr
                    (mem' (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))) _ _) = _
                  rw [hmem'_lt _ (ptrAddr_lt_numBlocks hB)]
                  exact hmem'_lt _ (chainedDataAddr_lt_numBlocks (lt_of_lt_of_le hBwlt hrep.ht_le)
                    hB (Nat.mod_lt i (by decide)))
                · rw [lookupSgUnwritten_of_useChain_false rfl,
                    lookupSgUnwritten_of_useChain_false huc]
            · have hB : st.numBlocks ≤ i / dynBlockLayout.b := by
                by_contra h; exact hlt ((Nat.div_lt_iff_lt_mul (by decide)).mp (by omega))
              rw [ite_eq_right_iff.mpr (fun h => absurd (hrep.hN ▸ h) hlt), ← hrep.hinit]
              simp only [dynBlockRead_eq]
              rw [show st'.fullInit = false from rfl, show st'.threshold = st.threshold from rfl,
                show st'.bvBase = st.bvBase from rfl, show st'.bv01 = st.bv01 from rfl,
                show st'.bv10 = st.bv10 from rfl, show st'.initVal = st.initVal from rfl]
              have hnotBt : ¬(i / dynBlockLayout.b < st.threshold) := by omega
              have hz := hbvz (i / dynBlockLayout.b - st.bvBase) (by omega)
              have hlu : lookupSgUnwritten st' (i / dynBlockLayout.b) = none :=
                lookupSgUnwritten_of_useChain_false rfl _
              simp only [Bool.false_eq_true, ↓reduceIte, hnotBt, hz.1, hz.2, and_false, hlu]
          have hrep' : DynBlockRep w ⟨Nnew, mb.initVal,
              fun i => if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal⟩ st' :=
            { hN := rfl, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
              ht_le := by dsimp only [st']; omega, hN_bd := hNnew_bd, hmem_bd := hmem'_bd,
              hread := hread',
              hmode_full := fun h => by simp [st'] at h,
              hmode_bv := fun _ _ => by
                dsimp only [st']
                exact ⟨by omega, hmbv.2.1, rfl, hwin, hmbv.2.2.2.2.1, hmbv.2.2.2.2.2.1,
                  hmbv.2.2.2.2.2.2.1, hmbv.2.2.2.2.2.2.2.1, hmbv.2.2.2.2.2.2.2.2.1,
                  hmbv.2.2.2.2.2.2.2.2.2.1, hmbv.2.2.2.2.2.2.2.2.2.2.1,
                  hmbv.2.2.2.2.2.2.2.2.2.2.2.1, hmbv.2.2.2.2.2.2.2.2.2.2.2.2⟩,
              hbv_win := fun _ => by
                dsimp only [st']
                exact ⟨hbt, by omega, le_rfl, by omega, fun k hk => hbvz k (by omega)⟩,
              hbv01_birth := fun _ => by
                obtain ⟨birth, hbr, hsep⟩ := hrep.hbv01_birth hfull
                refine ⟨birth, fun B h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 hne => ?_⟩
                · have hlt_old : B < st.bvEnd := by
                    by_contra hge0; rw [(hbvz (B - st.bvBase) (by omega)).1] at h3; simp at h3
                  exact hbr B h1 hlt_old h3
                · have hlt1 : B1 < st.bvEnd := by
                    by_contra hge0; rw [(hbvz (B1 - st.bvBase) (by omega)).1] at h3; simp at h3
                  have hlt2 : B2 < st.bvEnd := by
                    by_contra hge0; rw [(hbvz (B2 - st.bvBase) (by omega)).1] at h6; simp at h6
                  exact hsep B1 B2 h1 hlt1 h3 h4 hlt2 h6 hne,
              hbv10_wf := fun _ => by
                dsimp only [st']
                refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
                · have hlt_old : Bu < st.bvEnd := by
                    by_contra hge0; rw [(hbvz (Bu - st.bvBase) (by omega)).2] at h3; simp at h3
                  obtain ⟨h01, hlt, hbk⟩ := hwf1 Bu h1 hlt_old h3
                  rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt_old hbeN)),
                    hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]
                  exact ⟨h01, hlt, hbk⟩
                · have hlt1 : B1 < st.bvEnd := by
                    by_contra hge0; rw [(hbvz (B1 - st.bvBase) (by omega)).2] at h3; simp at h3
                  have hlt2 : B2 < st.bvEnd := by
                    by_contra hge0; rw [(hbvz (B2 - st.bvBase) (by omega)).2] at h6; simp at h6
                  rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt1 hbeN)),
                    hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt2 hbeN))] at heq
                  exact hwf2 B1 B2 h1 hlt1 h3 h4 hlt2 h6 heq,
              hchain_ver := fun h => by simp [st'] at h,
              hchain_inv := fun h => by simp [st'] at h,
              hchain_wf := fun h => by simp [st'] at h,
              hchain_drain := fun h => by simp [st'] at h }
          refine ⟨hrep', trivial, ?_⟩
          rw [dynBlockPot_of_not_useChain hrep' rfl, dynBlockPot_of_not_useChain hrep huc]
          have h10eq : activeBv10Count st' = activeBv10Count st := by
            simp only [activeBv10Count_eq]; dsimp only [st']
            have hsplit : Nnew - st.threshold = (st.bvEnd - st.threshold) + (Nnew - st.bvEnd) := by
              omega
            rw [hsplit, bvPopcount_add]
            have hz0 : bvPopcount (st.bv10 >>> (st.threshold - st.bvBase) >>>
                (st.bvEnd - st.threshold)) (Nnew - st.bvEnd) = 0 := by
              rw [← bvPopcount_zero (Nnew - st.bvEnd)]
              refine bvPopcount_congr fun k _ => ?_
              rw [bv_shiftRight_testBit, bv_shiftRight_testBit, Nat.zero_testBit]
              exact (hbvz _ (by omega)).2
            omega
          rw [h10eq]; omega
        · simp only [hwin, ↓reduceIte]
          set st' : DynBlockState w :=
            { st with
                mem := mem', fullInit := false, numBlocks := Nnew, useChain := true,
                verDict := VerDictState.empty 3 w, vCur := 0,
                sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
                curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
          have hbv10_eq : ∀ B < st.threshold, isBv10Written st' B = isBv10Written st B :=
            fun _ hB => isBv10Written_eq_of_mem_agree (st' := st') hrep hmem'_lt rfl rfl rfl rfl hB
          have hlw_none : ∀ B, lookupSgWritten st' B = none :=
            lookupSgWritten_of_sgMap_none (fun _ => rfl)
          have hlu_none : ∀ B, lookupSgUnwritten st' B = none :=
            lookupSgUnwritten_of_sgMap_none (fun _ => rfl)
          have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b,
              (dynBlockRead st' i).1 =
                if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal := by
            intro i _
            by_cases hlt : i < st.numBlocks * dynBlockLayout.b
            · have hB : i / dynBlockLayout.b < st.numBlocks :=
                (Nat.div_lt_iff_lt_mul (by decide)).mpr hlt
              rw [ite_eq_left_iff.mpr (fun h => absurd (hrep.hN ▸ hlt) h), ← hrep.hread i hlt]
              simp only [dynBlockRead_eq]
              rw [show st'.fullInit = false from rfl, hfull,
                show st'.threshold = st.threshold from rfl,
                show st'.bvBase = st.bvBase from rfl, show st'.bvEnd = st.bvEnd from rfl,
                show st'.bv01 = st.bv01 from rfl, show st'.bv10 = st.bv10 from rfl,
                show st'.initVal = st.initVal from rfl]
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hBt : i / dynBlockLayout.b < st.threshold
              · simp only [hBt, ↓reduceIte]
                rw [hbv10_eq _ hBt]
                split_ifs
                · rfl
                · rw [lookupSgWritten_of_useChain_false huc, hlw_none]
                  exact hmem'_lt i hlt
              · simp only [hBt, ↓reduceIte]
                have h1 : st.bvBase ≤ i / dynBlockLayout.b := by omega
                have h2 : i / dynBlockLayout.b < st.bvEnd := by omega
                simp only [h1, h2, true_and]
                split_ifs with h01 h10
                · exact hmem'_lt i hlt
                · have hBwlt : st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) <
                      st.threshold := (hwf1 _ (by omega) h2 h10).2.1
                  change mem' (dynBlockLayout.chainedDataAddr
                    (mem' (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))) _ _) = _
                  rw [hmem'_lt _ (ptrAddr_lt_numBlocks hB)]
                  exact hmem'_lt _ (chainedDataAddr_lt_numBlocks (lt_of_lt_of_le hBwlt hrep.ht_le)
                    hB (Nat.mod_lt i (by decide)))
                · rw [lookupSgUnwritten_of_useChain_false huc, hlu_none]
            · have hB : st.numBlocks ≤ i / dynBlockLayout.b := by
                by_contra h; exact hlt ((Nat.div_lt_iff_lt_mul (by decide)).mp (by omega))
              rw [ite_eq_right_iff.mpr (fun h => absurd (hrep.hN ▸ h) hlt), ← hrep.hinit]
              simp only [dynBlockRead_eq]
              rw [show st'.fullInit = false from rfl, show st'.threshold = st.threshold from rfl,
                show st'.bvEnd = st.bvEnd from rfl, show st'.initVal = st.initVal from rfl]
              have hnotBt : ¬(i / dynBlockLayout.b < st.threshold) := by omega
              have hnotEnd : ¬(i / dynBlockLayout.b < st.bvEnd) := by omega
              simp only [Bool.false_eq_true, ↓reduceIte, hnotBt, hnotEnd, and_false, false_and,
                hlu_none]
          have hbv01_le := activeBv01Count_le hrep
          have hfree' : 32 * w < dynFreeBlocks st' := by
            simp only [dynFreeBlocks_eq]
            have h01eq : activeBv01Count st' = activeBv01Count st := rfl
            rw [h01eq]; dsimp only [st']; omega
          have hrep' : DynBlockRep w ⟨Nnew, mb.initVal,
              fun i => if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal⟩ st' :=
            { hN := rfl, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
              ht_le := by dsimp only [st']; omega, hN_bd := hNnew_bd, hmem_bd := hmem'_bd,
              hread := hread',
              hmode_full := fun h => by simp [st'] at h,
              hmode_bv := fun _ h => by simp [st'] at h,
              hbv_win := fun _ => by
                dsimp only [st']; exact ⟨hbt, hbbe, by omega, hbvlen, hbvz⟩,
              hbv01_birth := fun _ => hrep.hbv01_birth hfull,
              hbv10_wf := fun _ => by
                dsimp only [st']
                refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
                · obtain ⟨h01, hlt, hbk⟩ := hwf1 Bu h1 h2 h3
                  rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hbeN)),
                    hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]
                  exact ⟨h01, hlt, hbk⟩
                · rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hbeN)),
                    hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h5 hbeN))] at heq
                  exact hwf2 B1 B2 h1 h2 h3 h4 h5 h6 heq,
              hchain_ver := fun _ => ⟨rfl, by dsimp only [st']; omega, [], verDictRep_empty 3 w,
                rfl, by change 0 < 2 * w; omega,
                fun _ hv => by simp at hv, fun _ _ _ h2 => by simp at h2⟩,
              hchain_inv := fun _ => by
                refine ⟨by simp [allActiveSgIds_eq, st'], fun _ => by simp [allActiveSgIds_eq, st'],
                  List.nodup_nil, fun _ h => by simp [st'] at h,
                  fun _ h => by simp [allActiveSgIds_eq, st'] at h,
                  by simp [st', sgTotalCount_eq], Nat.two_pow_pos w,
                  fun _ _ => rfl, fun _ _ => rfl, fun _ h => by simp [st'] at h,
                  by simp [st', curChains_eq],
                  fun _ h => by simp [st'] at h, fun _ h => by simp [st'] at h⟩,
              hchain_wf := fun _ _ _ _ _ h => by simp [st'] at h,
              hchain_drain := fun _ => by
                have hq : oldDrainQ st' = 0 := by simp [oldDrainQ_eq, oldSubgroups_eq, st']
                have hcc : curChains st' = 0 := by simp [curChains_eq, st']
                rw [hq, hcc]; omega }
          refine ⟨hrep', trivial, ?_⟩
          rw [dynBlockPot_of_not_useChain hrep huc]
          have hpot' : dynBlockPot w st' = 40 * activeBv10Count st := by
            simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, sgMissingSlots_eq,
              sgGoldNum_eq, curChains_eq, activeBv10Count_eq]
            simp [st', bitsetPopcount_empty]
          rw [hpot']; omega
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set st' : DynBlockState w :=
          { st with mem := mem', fullInit := false, numBlocks := Nnew, useChain := true }
        obtain ⟨hbt, hbbe, hbeN, hbvlen, hbvz⟩ := hrep.hbv_win hfull
        obtain ⟨hwf1, hwf2⟩ := hrep.hbv10_wf hfull
        have hbv10_eq : ∀ B < st.threshold, isBv10Written st' B = isBv10Written st B :=
          fun _ hB => isBv10Written_eq_of_mem_agree (st' := st') hrep hmem'_lt rfl rfl rfl rfl hB
        have hlw_eq : ∀ B < st.threshold, lookupSgWritten st' B = lookupSgWritten st B :=
          fun _ hB => lookupSgWritten_eq_of_mem_agree (st' := st') hrep hmem'_lt huc.symm rfl rfl hB
        have hlu_eq : ∀ B < st.numBlocks, lookupSgUnwritten st' B = lookupSgUnwritten st B :=
          fun _ hB => lookupSgUnwritten_eq_of_mem_agree (st' := st') hrep hmem'_lt huc.symm rfl rfl
            rfl rfl hge' hB
        have hlu_new : ∀ B, st.numBlocks ≤ B → lookupSgUnwritten st' B = none := by
          intro B hB
          simp only [lookupSgUnwritten_eq]
          rw [show st'.useChain = true from rfl, show st'.threshold = st.threshold from rfl,
            show st'.numBlocks = Nnew from rfl, show st'.mem = mem' from rfl]
          split_ifs with h1 h2
          · cases hlw : lookupSgWritten st' (mem' (dynBlockLayout.ptrAddr B)) with
            | none => rfl
            | some val =>
              rcases val with ⟨sgId, s, e, B_u'⟩
              rw [hlw_eq _ h2.1] at hlw
              obtain ⟨hsg, hv, _⟩ := (lookupSgWritten_some_iff hrep huc _ sgId s e B_u').mp hlw
              have hnot : ¬(B_u' = B ∧ isChainLive st' e.ver B = true) := by
                rintro ⟨hBeq, hlive⟩
                subst hBeq
                have hlive0 : isChainLive st e.ver B_u' = true := hlive
                have hBuN := ((hrep.hchain_wf huc sgId e s B_u' hsg hv).2.2.2.2.2 hlive0).2.1
                omega
              simp [hnot]
          · rfl
          · rfl
        have hread' : ∀ i < st'.numBlocks * dynBlockLayout.b,
            (dynBlockRead st' i).1 =
              if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal := by
          intro i _
          by_cases hlt : i < st.numBlocks * dynBlockLayout.b
          · have hB : i / dynBlockLayout.b < st.numBlocks :=
              (Nat.div_lt_iff_lt_mul (by decide)).mpr hlt
            rw [ite_eq_left_iff.mpr (fun h => absurd (hrep.hN ▸ hlt) h), ← hrep.hread i hlt]
            simp only [dynBlockRead_eq]
            rw [show st'.fullInit = false from rfl, hfull,
              show st'.threshold = st.threshold from rfl,
              show st'.bvBase = st.bvBase from rfl, show st'.bvEnd = st.bvEnd from rfl,
              show st'.bv01 = st.bv01 from rfl, show st'.bv10 = st.bv10 from rfl,
              show st'.initVal = st.initVal from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hBt : i / dynBlockLayout.b < st.threshold
            · simp only [hBt, ↓reduceIte]
              rw [hbv10_eq _ hBt]
              split_ifs
              · rfl
              · rw [hlw_eq _ hBt]
                cases lookupSgWritten st (i / dynBlockLayout.b) with
                | none => exact hmem'_lt i hlt
                | some _ => rfl
            · simp only [hBt, ↓reduceIte]
              split_ifs with h01 h10
              · exact hmem'_lt i hlt
              · have hBwlt : st.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) <
                    st.threshold := (hwf1 _ (by omega) h10.2.1 h10.2.2).2.1
                change mem' (dynBlockLayout.chainedDataAddr
                  (mem' (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))) _ _) = _
                rw [hmem'_lt _ (ptrAddr_lt_numBlocks hB)]
                exact hmem'_lt _ (chainedDataAddr_lt_numBlocks (lt_of_lt_of_le hBwlt hrep.ht_le)
                  hB (Nat.mod_lt i (by decide)))
              · rw [hlu_eq _ hB]
                cases hlu : lookupSgUnwritten st (i / dynBlockLayout.b) with
                | none => rfl
                | some val =>
                  rcases val with ⟨sgId, s, e, B_w⟩
                  obtain ⟨hsg, hv, hp, _⟩ :=
                    (lookupSgUnwritten_some_iff hrep huc _ sgId s e B_w).mp hlu
                  have hBwlt : B_w < st.threshold := by
                    rw [← hp]; exact (hrep.hchain_wf huc sgId e s _ hsg hv).1
                  exact hmem'_lt _ (chainedDataAddr_lt_numBlocks (lt_of_lt_of_le hBwlt hrep.ht_le)
                    hB (Nat.mod_lt i (by decide)))
          · have hB : st.numBlocks ≤ i / dynBlockLayout.b := by
              by_contra h; exact hlt ((Nat.div_lt_iff_lt_mul (by decide)).mp (by omega))
            rw [ite_eq_right_iff.mpr (fun h => absurd (hrep.hN ▸ h) hlt), ← hrep.hinit]
            simp only [dynBlockRead_eq]
            rw [show st'.fullInit = false from rfl, show st'.threshold = st.threshold from rfl,
              show st'.bvEnd = st.bvEnd from rfl, show st'.initVal = st.initVal from rfl]
            have htle := hrep.ht_le
            have hnotBt : ¬(i / dynBlockLayout.b < st.threshold) := by omega
            have hnotEnd : ¬(i / dynBlockLayout.b < st.bvEnd) := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, hnotBt, hnotEnd, and_false, false_and,
              hlu_new _ hB]
        have hfree_le : dynFreeBlocks st ≤ dynFreeBlocks st' := by
          simp only [dynFreeBlocks_eq]
          have h01eq : activeBv01Count st' = activeBv01Count st := rfl
          rw [h01eq]; dsimp only [st']; omega
        have hrep' : DynBlockRep w ⟨Nnew, mb.initVal,
            fun i => if i < mb.numBlocks * dynBlockLayout.b then mb.val i else mb.initVal⟩ st' :=
          { hN := rfl, hinit := hrep.hinit, hinit_bd := hrep.hinit_bd,
            ht_le := by have := hrep.ht_le; dsimp only [st']; omega,
            hN_bd := hNnew_bd, hmem_bd := hmem'_bd,
            hread := hread',
            hmode_full := fun h => by simp [st'] at h,
            hmode_bv := fun _ h => by simp [st'] at h,
            hbv_win := fun _ => by dsimp only [st']; exact ⟨hbt, hbbe, by omega, hbvlen, hbvz⟩,
            hbv01_birth := fun _ => hrep.hbv01_birth hfull,
            hbv10_wf := fun _ => by
              dsimp only [st']
              refine ⟨fun Bu h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
              · obtain ⟨h01, hlt, hbk⟩ := hwf1 Bu h1 h2 h3
                rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hbeN)),
                  hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hlt hrep.ht_le))]
                exact ⟨h01, hlt, hbk⟩
              · rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h2 hbeN)),
                  hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le h5 hbeN))] at heq
                exact hwf2 B1 B2 h1 h2 h3 h4 h5 h6 heq,
            hchain_ver := fun _ => by
              obtain ⟨_, htl, bounds, hvr, hbl, hvc, hleN, hmono⟩ := hrep.hchain_ver huc
              exact ⟨rfl, by dsimp only [st']; omega, bounds, hvr, hbl, hvc,
                fun v hv => le_trans (hleN v hv) hge', hmono⟩,
            hchain_inv := fun _ => hrep.hchain_inv huc,
            hchain_wf := fun _ sgId e s Bu hsg hv => by
              obtain ⟨hlt, h1, h2, h3, h4, h5⟩ := hrep.hchain_wf huc sgId e s Bu hsg hv
              dsimp only [st']
              have hltN' := lt_of_lt_of_le hlt hrep.ht_le
              refine ⟨hlt,
                by rw [hmem'_lt _ (sgIdAddr_lt_numBlocks hltN')]; exact h1,
                by rw [hmem'_lt _ (slotAddr_lt_numBlocks hltN')]; exact h2,
                fun Bu' ha hb hc' => by
                  rw [hmem'_lt _ (ptrAddr_lt_numBlocks (lt_of_lt_of_le hb hbeN))]
                  exact h3 Bu' ha hb hc',
                h4, fun hlive => ?_⟩
              obtain ⟨ha, hb, hc', hd, he, hf⟩ := h5 hlive
              exact ⟨ha, by omega,
                by rw [hmem'_lt _ (ptrAddr_lt_numBlocks hltN')]; exact hc',
                by rw [hmem'_lt _ (ptrAddr_lt_numBlocks hb)]; exact hd, he, hf⟩,
            hchain_drain := fun _ => by
              obtain ⟨hd1, hd2⟩ := hrep.hchain_drain huc
              have hq : oldDrainQ st' = oldDrainQ st := rfl
              have hcc : curChains st' = curChains st := rfl
              rw [hq, hcc]; omega }
        refine ⟨hrep', trivial, ?_⟩
        rw [pot_eq_of_fields (st := st) (st' := st') rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
        omega

end Papers.arxiv_1803_09675
