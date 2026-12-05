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

public import Papers.arxiv_1803_09675.DynamicBlockPurify
public import Papers.arxiv_1803_09675.DynamicBlockBitvec
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Full Subgroup Draining (`DynamicBlockDrainAll`)

This module proves the specifications of `drainAllSg` (both `toBv10 = false` for shrink Cases 5A
and 5C, and `toBv10 = true` for shrink Case 5B).

## Main definitions

* `UnchainReadInv`: read-correctness invariant maintained while `drainAllSg N_new false` unchains
  remaining `S`-chains directly into `mem` (when `bv10 = 0`).

## Main results

* `drainAllSg_unchain_spec`: draining all remaining `S`-chains with `toBv10 = false` empties `S`,
  resolves every block `< N_new` into `mem` (`∀ i < N_new * b, st'.mem i = mb.val i`), and runs
  in `sgTotalChains st` steps.
* `drainAllSg_toBv10_spec`: draining all remaining `S`-chains with `toBv10 = true` (after window
  alignment to `[threshold, N_new)`) empties `S`, transfers all live `< N_new` chains into `bv10`,
  preserves `dynBlockRead` on `< N_new * b`, and satisfies
  `40 * steps + 40 * activeBv10Count st' ≤ dynBlockPot w st`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Active-Subgroup Selection Helper for `drainAllSg` -/

/-- Whenever `sgTotalChains st > 0` under `SgStoreInv w st maxBu none 0`, the `pickSg` selector in
`drainAllSg` finds a live subgroup `(sgId, e)` and nonempty slot `(s, B_u)` with
`sgId ∈ allActiveSgIds st`. -/
private theorem drainAllSg_pick_some {w maxBu : ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu none 0) (hpos : 0 < sgTotalChains st) :
    ∃ (sgId : ℕ) (e : SubgroupEntry w) (s : Fin w) (B_u : ℕ),
      ((∃ v, firstNonEmptyVer st.verSgs 0 st.vCur = some v ∧ (st.verSgs v).head? = some sgId) ∨
        (firstNonEmptyVer st.verSgs 0 st.vCur = none ∧ ∃ rest, st.curFull = sgId :: rest) ∨
        (firstNonEmptyVer st.verSgs 0 st.vCur = none ∧ st.curFull = [] ∧
          st.latestSg = some sgId)) ∧
      sgId ∈ allActiveSgIds st ∧
      st.sgMap sgId = some e ∧ e.idx.findMax = some (s, B_u) ∧
      e.idx.vals s = some B_u := by
  have hpick_sg :
      ∃ sgId,
        ((∃ v, firstNonEmptyVer st.verSgs 0 st.vCur = some v ∧ (st.verSgs v).head? = some sgId) ∨
          (firstNonEmptyVer st.verSgs 0 st.vCur = none ∧ ∃ rest, st.curFull = sgId :: rest) ∨
          (firstNonEmptyVer st.verSgs 0 st.vCur = none ∧ st.curFull = [] ∧
            st.latestSg = some sgId)) ∧
        sgId ∈ allActiveSgIds st := by
    cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
    | some v =>
      obtain ⟨_, hv_lt, hv_ne, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
      cases hvs : st.verSgs v with
      | nil => exact absurd hvs hv_ne
      | cons sgId rest =>
        exact ⟨sgId, Or.inl ⟨v, rfl, by simp [hvs]⟩,
          (mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, by omega, by simp [hvs]⟩)⟩
    | none =>
      have hall_nil := (firstNonEmptyVer_none_iff st.verSgs 0 st.vCur).mp hfv
      have hold0 : oldChains st = 0 := by
        simp only [oldChains_eq]
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hall_nil v (Nat.zero_le _) (by have := Finset.mem_range.mp hv; omega), sgListChains_nil]
      cases hcf : st.curFull with
      | cons sgId rest =>
        exact ⟨sgId, Or.inr (Or.inl ⟨rfl, rest, rfl⟩),
          (mem_allActiveSgIds_iff st sgId).mpr (Or.inr (Or.inl (by simp [hcf])))⟩
      | nil =>
        cases hlat : st.latestSg with
        | some sgId =>
          exact ⟨sgId, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩),
            (mem_allActiveSgIds_iff st sgId).mpr (Or.inr (Or.inr hlat))⟩
        | none =>
          have h0 : sgTotalChains st = 0 := by
            simp only [sgTotalChains_eq, curChains_eq]; simp [hold0, hcf, hlat]
          omega
  obtain ⟨sgId, hpick, hact⟩ := hpick_sg
  have his : (st.sgMap sgId).isSome := (h.hdom sgId).mp (by simp [hact])
  cases hsg : st.sgMap sgId with
  | none => rw [hsg] at his; simp at his
  | some e =>
    obtain ⟨he_inv, he_pos, _⟩ := sgStore_entry_info h hsg
    have hfm_ne : e.idx.findMax ≠ none := fun hn => by
      have := (DynamicSubgroup.findMax_none_iff_size_zero he_inv.1).mp hn; omega
    cases hfm : e.idx.findMax with
    | none => exact absurd hfm hfm_ne
    | some p =>
      rcases p with ⟨s, B_u⟩
      have hval := ((DynamicSubgroup.findMax_spec he_inv.1).2 s B_u hfm).1
      exact ⟨sgId, e, s, B_u, hpick, hact, hsg, hfm, hval⟩

/-- Conversely, when `sgTotalChains st = 0` under `SgStoreInv w st maxBu none 0`, `S` is empty:
every `sgMap id = none`, `verSgs v = []`, `curFull = []`, `latestSg = none`, and `pickSg = none`. -/
private theorem sgStore_empty_of_chains_zero {w maxBu : ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu none 0) (hz : sgTotalChains st = 0) :
    (∀ id, st.sgMap id = none) ∧
    (∀ v, st.verSgs v = []) ∧ st.curFull = [] ∧ st.latestSg = none := by
  have hold0 : oldChains st = 0 := by simp only [sgTotalChains_eq] at hz; omega
  have hcur0 : curChains st = 0 := by simp only [sgTotalChains_eq] at hz; omega
  have hvs : ∀ v, st.verSgs v = [] := fun v => by
    by_cases hv : v < st.vCur
    · have hzv : sgListChains st.sgMap (st.verSgs v) = 0 := by
        simp only [oldChains_eq] at hold0
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun u =>
          sgListChains st.sgMap (st.verSgs u)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hv)).trans (le_of_eq hold0))
      cases hl : st.verSgs v with
      | nil => rfl
      | cons id rest =>
        obtain ⟨e, he, _, _, hpos⟩ := (h.hver_sgs v hv).2 id (by simp [hl])
        simp only [hl, sgListChains_cons, he] at hzv; omega
    · exact h.hver_hi v (by omega)
  have hcf : st.curFull = [] := by
    cases hc : st.curFull with
    | nil => rfl
    | cons id rest =>
      obtain ⟨e, he, _, _, hsz⟩ := h.hcur_full id (by simp [hc])
      simp only [curChains_eq, hc, sgListChains_cons, he, hsz] at hcur0
      have := h.hw13; omega
  have hlat : st.latestSg = none := by
    cases hl : st.latestSg with
    | none => rfl
    | some lid =>
      obtain ⟨e, he, _, _, hpos, _⟩ := h.hlatest lid hl
      simp only [curChains_eq, hl, he] at hcur0; omega
  refine ⟨fun id => ?_, hvs, hcf, hlat⟩
  cases hsg : st.sgMap id with
  | none => rfl
  | some e =>
    have hm := (h.hdom id).mpr (by simp [hsg])
    simp only [Option.toList_none, List.append_nil, mem_allActiveSgIds_iff, hcf, hlat,
      List.not_mem_nil, reduceCtorEq, or_false] at hm
    rcases hm with ⟨v, _, hmv⟩
    rw [hvs v] at hmv; simp at hmv

/-! ## Section 2: `drainAllSg N_new false` (`UnchainReadInv`, Shrink Cases 5A & 5C) -/

/-- Read-correctness invariant for `drainAllSg N_new false` when `bv10 = 0`: every written block
not in `S` and every unwritten block `< N_new` not live in `S` already holds `mb.val i` in `mem`,
while every `S`-written block has `mb.val i = initVal` and every live `S`-unwritten block `< N_new`
holds `mb.val i` at its `chainedDataAddr`. -/
@[expose] def UnchainReadInv (w : ℕ) (mb : DynBlockModel) (N_new : ℕ)
    (st : DynBlockState w) : Prop :=
  ∀ i < N_new * dynBlockLayout.b,
    let B := i / dynBlockLayout.b
    if B < st.threshold then
      if (lookupSgWritten st B).isSome then mb.val i = st.initVal
      else st.mem i = mb.val i
    else
      match lookupSgUnwritten st B with
      | some (_, _, _, B_w) =>
        st.mem (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)) = mb.val i
      | none => st.mem i = mb.val i

/-- Single-step lemma for `drainAllSg N_new false`: deletes one chain from `S`, unchains it into
`mem` if live & in `[threshold, N_new)` (else initializes `B_w` to `initVal`), preserving
`SgStoreInv`, `bv10 = 0`, and `UnchainReadInv`. -/
private theorem drainAllSg_unchain_step {w : ℕ} {mb : DynBlockModel} {N_new : ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st st.numBlocks none 0)
    (hinit_bd : st.initVal < 2 ^ w)
    (hbv10 : ∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd →
      st.bv10.testBit (B_u - st.bvBase) = false)
    (hN_le : N_new ≤ st.numBlocks) (hpos : 0 < sgTotalChains st)
    (hread : UnchainReadInv w mb N_new st) :
    ∃ st2,
      (∀ fuel, drainAllSg N_new false (fuel + 1) st =
        let r := drainAllSg N_new false fuel st2
        (r.1, r.2 + 1)) ∧
      SgStoreInv w st2 st2.numBlocks none 0 ∧
      st2.numBlocks = st.numBlocks ∧ st2.threshold = st.threshold ∧
      st2.initVal = st.initVal ∧
      (∀ B_u, st2.threshold ≤ B_u → B_u < st2.bvEnd →
        st2.bv10.testBit (B_u - st2.bvBase) = false) ∧
      sgTotalChains st2 + 1 = sgTotalChains st ∧
      UnchainReadInv w mb N_new st2 := by
  obtain ⟨sgId, e, s, B_u, hpick, hact, hsg, hfm, hval⟩ := drainAllSg_pick_some h hpos
  set B_w := e.partner s
  set st1 := deleteFromSg st sgId s
  have hd := deleteFromSg_spec h hact hsg hval
  have ht1 : st1.threshold = st.threshold := hd.ht
  have hinit1 : st1.initVal = st.initVal := hd.hinit
  have hw0 := h.hwf sgId e s B_u hsg hval
  have hBw_lt1 : B_w < st1.threshold := by rw [ht1]; exact hw0.1
  have hBw_nsg1 : ∀ id' e' (s' : Fin w) bu', st1.sgMap id' = some e' →
      e'.idx.vals s' = some bu' → e'.partner s' ≠ B_w :=
    (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
  have hlive_eq : isChainLive st1 e.ver B_u = isChainLive st e.ver B_u := by
    simp only [isChainLive_eq]; rw [hd.hvc, hd.hvd]
  have hbv10_1 : ∀ B_u', st1.threshold ≤ B_u' → B_u' < st1.bvEnd →
      st1.bv10.testBit (B_u' - st1.bvBase) = false := fun Bu' h1 h2 => by
    change (deleteFromSg st sgId s).bv10.testBit (Bu' - (deleteFromSg st sgId s).bvBase) = false
    rw [hd.hbv10, hd.hbb]
    exact hbv10 Bu' (by rw [← hd.ht]; exact h1) (by rw [← hd.hbe]; exact h2)
  have hd_mem_plain : ∀ a, (st.threshold ≤ a / dynBlockLayout.b ∨
      lookupSgWritten st (a / dynBlockLayout.b) = none) → st1.mem a = st.mem a := by
    intro a ha
    by_contra hne
    obtain ⟨lBw, hlt, _, hs, _, hdiv⟩ := hd.hmem_diff a hne
    rcases ha with hge | hnone
    · omega
    · rw [← hdiv, hnone] at hs; simp at hs
  have hstep_eq : ∀ fuel, drainAllSg N_new false (fuel + 1) st =
      let st2 :=
        if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < N_new then
          { st1 with mem := unchainBlockMem st1.mem B_w B_u st1.initVal }
        else
          { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
      let r := drainAllSg N_new false fuel st2
      (r.1, r.2 + 1) := fun fuel => by
    rw [drainAllSg_succ]
    rcases hpick with ⟨v, hfv, hhd⟩ | ⟨hfv, rest, hcf⟩ | ⟨hfv, hcf, hlat⟩
    · simp only [hfv, hhd, hsg, hfm, Bool.false_eq_true, false_and, ↓reduceIte, Bool.not_false,
        true_and]; rfl
    · simp only [hfv, hcf, hsg, hfm, Bool.false_eq_true, false_and, ↓reduceIte, Bool.not_false,
        true_and]; rfl
    · simp only [hfv, hcf, hlat, hsg, hfm, Bool.false_eq_true, false_and, ↓reduceIte,
        Bool.not_false, true_and]; rfl
  have hmem_unch_bd : ∀ (mem : ℕ → ℕ) (Bu : ℕ), (∀ a, mem a < 2 ^ w) →
      ∀ a, unchainBlockMem mem B_w Bu st1.initVal a < 2 ^ w := fun mem Bu hmb a => by
    simp only [unchainBlockMem_apply]
    by_cases h1 : a / dynBlockLayout.b = Bu
    · simp only [h1, ↓reduceIte]; exact hmb _
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a / dynBlockLayout.b = B_w
      · simp only [h2, ↓reduceIte]; rw [hd.hinit]; exact hinit_bd
      · simp only [h2, ↓reduceIte]; exact hmb _
  have hmem_init_bd : ∀ (mem : ℕ → ℕ), (∀ a, mem a < 2 ^ w) →
      ∀ a, initBlockMem mem B_w st1.initVal a < 2 ^ w := fun mem hmb a => by
    simp only [initBlockMem_apply]
    by_cases h1 : a / dynBlockLayout.b = B_w
    · simp only [h1, ↓reduceIte]; rw [hd.hinit]; exact hinit_bd
    · simp only [h1, ↓reduceIte]; exact hmb _
  by_cases hcond : isChainLive st1 e.ver B_u = true ∧ st1.threshold ≤ B_u ∧ B_u < N_new
  · set st2 : DynBlockState w := { st1 with mem := unchainBlockMem st1.mem B_w B_u st1.initVal }
    have hlive0 : isChainLive st e.ver B_u = true := hlive_eq ▸ hcond.1
    have hBu_ge1 : st1.threshold ≤ B_u := hcond.2.1
    have hBu_ltN : B_u < N_new := hcond.2.2
    have hne_wU : B_w ≠ B_u := by omega
    have hBu_nlive1 : ∀ id' e' (s' : Fin w), st1.sgMap id' = some e' →
        e'.idx.vals s' = some B_u → isChainLive st1 e'.ver B_u = false := by
      intro id' e' s' hsg' hv'
      cases hl' : isChainLive st1 e'.ver B_u with
      | false => rfl
      | true =>
        have hsome := (sgStore_lookupSgUnwritten_some_iff hd.hinv B_u id' s' e'
          (e'.partner s')).mpr ⟨by rw [hd.hN]; omega, hsg', hv', rfl, hl'⟩
        rw [hd.hlu_Bu_live hlive0] at hsome; simp at hsome
    have hmem2_other : ∀ a, a / dynBlockLayout.b ≠ B_u → a / dynBlockLayout.b ≠ B_w →
        unchainBlockMem st1.mem B_w B_u st1.initVal a = st1.mem a := fun a h1 h2 => by
      simp only [unchainBlockMem_apply]; simp [h1, h2]
    have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
      { huc := hd.hinv.huc, hfull := hd.hinv.hfull,
        ht_le := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.ht_le,
        hw13 := hd.hinv.hw13, hmax_bd := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.hmax_bd,
        hmem_bd := hmem_unch_bd st1.mem B_u hd.hinv.hmem_bd,
        hbv_base := hd.hinv.hbv_base, hbv_end := hd.hinv.hbv_end, hvd := hd.hinv.hvd,
        hnd_all := hd.hinv.hnd_all, hdom := hd.hinv.hdom, hfree_nd := hd.hinv.hfree_nd,
        hfree_disj := hd.hinv.hfree_disj, hact_lt := hd.hinv.hact_lt,
        hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
        hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
        hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full,
        hlatest := hd.hinv.hlatest, hextra := hd.hinv.hextra,
        hwf := fun id' e' s' bu' hsg' hv' => by
          have hw1 := hd.hinv.hwf id' e' s' bu' hsg' hv'
          have hneW : e'.partner s' ≠ B_w := hBw_nsg1 id' e' s' bu' hsg' hv'
          have hneU : e'.partner s' ≠ B_u := by
            have hlt1 : e'.partner s' < st1.threshold := hw1.1
            omega
          refine ⟨hw1.1,
            (hmem2_other _ (by rw [dynSgIdAddr_div]; exact hneU)
              (by rw [dynSgIdAddr_div]; exact hneW)).trans hw1.2.1,
            (hmem2_other _ (by rw [dynSlotAddr_div]; exact hneU)
              (by rw [dynSlotAddr_div]; exact hneW)).trans hw1.2.2.1,
            fun Bu' h1 h2 h3 => by
              dsimp only [st2] at h1 h2 h3
              rw [hbv10_1 Bu' h1 h2] at h3; simp at h3,
            hw1.2.2.2.2.1, fun hlive => ?_⟩
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlive
          have hbu_neU : bu' ≠ B_u := fun heq => by
            subst heq
            have hf := hBu_nlive1 id' e' s' hsg' hv'
            have hl1 : isChainLive st1 e'.ver bu' = true := hlive
            rw [hf] at hl1; simp at hl1
          have hbu_neW : bu' ≠ B_w := by have := hd.ht; omega
          exact ⟨h1, by dsimp only [st2]; rw [hd.hN]; exact h2,
            (hmem2_other _ (by rw [ptrAddr_div]; exact hneU)
              (by rw [ptrAddr_div]; exact hneW)).trans h3,
            (hmem2_other _ (by rw [ptrAddr_div]; exact hbu_neU)
              (by rw [ptrAddr_div]; exact hbu_neW)).trans h4,
            h5, h6⟩ }
    have hlw2_eq : ∀ B', lookupSgWritten st2 B' = lookupSgWritten st1 B' := fun B' => by
      by_cases hbw : B' = B_w
      · subst hbw
        rw [hd.hlw_Bw, (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr hBw_nsg1]
      · cases hm : lookupSgWritten st1 B' with
        | none =>
          refine (sgStore_lookupSgWritten_none_iff hinv2 B').mpr fun id' e' s' bu' hsg' hv' => ?_
          exact (sgStore_lookupSgWritten_none_iff hd.hinv B').mp hm id' e' s' bu' hsg' hv'
        | some val =>
          rcases val with ⟨id', s', e', bu'⟩
          obtain ⟨hsg', hv', hp'⟩ :=
            (sgStore_lookupSgWritten_some_iff hd.hinv B' id' s' e' bu').mp hm
          exact (sgStore_lookupSgWritten_some_iff hinv2 B' id' s' e' bu').mpr ⟨hsg', hv', hp'⟩
    have hlu2_eq : ∀ B', lookupSgUnwritten st2 B' = lookupSgUnwritten st1 B' := fun B' => by
      by_cases hB' : B' < st1.numBlocks
      · cases hm : lookupSgUnwritten st1 B' with
        | none =>
          refine (sgStore_lookupSgUnwritten_none_iff hinv2 hB').mpr fun id' e' s' hsg' hv' => ?_
          exact (sgStore_lookupSgUnwritten_none_iff hd.hinv hB').mp hm id' e' s' hsg' hv'
        | some val =>
          rcases val with ⟨id', s', e', bw'⟩
          obtain ⟨hN', hsg', hv', hp', hlv'⟩ :=
            (sgStore_lookupSgUnwritten_some_iff hd.hinv B' id' s' e' bw').mp hm
          exact (sgStore_lookupSgUnwritten_some_iff hinv2 B' id' s' e' bw').mpr
            ⟨hN', hsg', hv', hp', hlv'⟩
      · simp only [lookupSgUnwritten_eq]; simp [st2, hB']
    have hread2 : UnchainReadInv w mb N_new st2 := by
      unfold UnchainReadInv; intro i hi
      have h0 := hread i hi
      set B := i / dynBlockLayout.b
      dsimp only at h0 ⊢
      by_cases hBt : B < st.threshold
      · have hBt2 : B < st2.threshold := by dsimp only [st2]; rw [hd.ht]; exact hBt
        simp only [hBt, hBt2, ↓reduceIte] at h0 ⊢
        by_cases hB_w : B = B_w
        · have hlw0 : (lookupSgWritten st B).isSome = true := by
            rw [hB_w, (sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩]
            simp
          simp only [hlw0, ↓reduceIte] at h0
          have hlw2 : lookupSgWritten st2 B = none := by rw [hlw2_eq, hB_w, hd.hlw_Bw]
          simp only [hlw2, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          dsimp only [st2]; simp only [unchainBlockMem_apply]
          change (if B = B_u then _ else if B = B_w then st1.initVal else _) = mb.val i
          simp only [hB_w, hne_wU, ↓reduceIte, hinit1, h0]
        · have hlw_is : (lookupSgWritten st2 B).isSome = (lookupSgWritten st B).isSome := by
            rw [hlw2_eq]; exact Bool.eq_iff_iff.mpr (hd.hlw_other B hB_w).1
          rw [hlw_is]
          cases hlw : lookupSgWritten st B with
          | some _ =>
            simp only [hlw, Option.isSome_some, ↓reduceIte] at h0 ⊢
            dsimp only [st2]; rw [hinit1]; exact h0
          | none =>
            simp only [hlw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
            have hneU : B ≠ B_u := by omega
            dsimp only [st2]
            rw [hmem2_other i hneU hB_w, hd_mem_plain i (Or.inr hlw)]; exact h0
      · have hBt2 : ¬(B < st2.threshold) := by dsimp only [st2]; rw [hd.ht]; exact hBt
        simp only [hBt, hBt2, ↓reduceIte] at h0 ⊢
        by_cases hB_u : B = B_u
        · have hlu0 : lookupSgUnwritten st B = some (sgId, s, e, B_w) := by
            rw [hB_u]
            exact (sgStore_lookupSgUnwritten_some_iff h B_u sgId s e B_w).mpr
              ⟨by omega, hsg, hval, rfl, hlive0⟩
          rw [hlu0] at h0; dsimp only at h0
          have hlu2 : lookupSgUnwritten st2 B = none := by
            rw [hlu2_eq, hB_u]; exact hd.hlu_Bu_live hlive0
          rw [hlu2]; dsimp only [st2]; simp only [unchainBlockMem_apply]
          simp only [show i / dynBlockLayout.b = B_u from hB_u, ↓reduceIte]
          rw [← hB_u, hd.hch B_w B (i % dynBlockLayout.b) (by omega) (Nat.mod_lt _ (by decide))]
          exact h0
        · cases hlu : lookupSgUnwritten st B with
          | none =>
            rw [hlu] at h0; dsimp only at h0
            have hlu2 : lookupSgUnwritten st2 B = none := by
              rw [hlu2_eq]; exact (hd.hlu_other B hB_u).2 hlu
            rw [hlu2]; dsimp only [st2]
            have hneW : B ≠ B_w := by have := hw0.1; omega
            rw [hmem2_other i hB_u hneW, hd_mem_plain i (Or.inl (by omega))]; exact h0
          | some val =>
            rcases val with ⟨id', s', e', bw'⟩
            rw [hlu] at h0; dsimp only at h0
            obtain ⟨id2, s2, e2, hlu1, _⟩ := (hd.hlu_other B hB_u).1 id' s' e' bw' hlu
            rw [hlu2_eq B, hlu1]; dsimp only [st2]
            obtain ⟨_, hsg', hv', hp', _⟩ :=
              (sgStore_lookupSgUnwritten_some_iff h B id' s' e' bw').mp hlu
            have hbw'_neW : bw' ≠ B_w := fun heq => by
              have hu := (h.hwf sgId e s B_u hsg hval).2.2.2.2.1 id' e' s' B hsg' hv'
                (hp'.trans heq)
              obtain ⟨rfl, rfl⟩ := hu
              rw [hsg] at hsg'; cases hsg'; rw [hval] at hv'
              exact hB_u (Option.some.inj hv').symm
            have hbw'_lt : bw' < st.threshold := by
              rw [← hp']; exact (h.hwf id' e' s' B hsg' hv').1
            have hbw'_neU : bw' ≠ B_u := by omega
            have hB_neW : B ≠ B_w := by have := hw0.1; omega
            have hdiv : (dynBlockLayout.chainedDataAddr bw' B (i % dynBlockLayout.b)) /
                dynBlockLayout.b = bw' ∨
                (dynBlockLayout.chainedDataAddr bw' B (i % dynBlockLayout.b)) /
                dynBlockLayout.b = B := by
              by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
              · exact Or.inl (chainedDataAddr_div_lt _ _ _ hr)
              · exact Or.inr (chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide)))
            have hne_addrU : (dynBlockLayout.chainedDataAddr bw' B (i % dynBlockLayout.b)) /
                dynBlockLayout.b ≠ B_u := by rcases hdiv with h1 | h1 <;> rw [h1] <;> assumption
            have hne_addrW : (dynBlockLayout.chainedDataAddr bw' B (i % dynBlockLayout.b)) /
                dynBlockLayout.b ≠ B_w := by rcases hdiv with h1 | h1 <;> rw [h1] <;> assumption
            rw [hmem2_other _ hne_addrU hne_addrW,
              hd.hch bw' B (i % dynBlockLayout.b) (by omega) (Nat.mod_lt _ (by decide))]
            exact h0
    refine ⟨st2, fun fuel => by rw [hstep_eq fuel]; simp only [hcond, and_self, ↓reduceIte],
      hinv2, hd.hN, hd.ht, hd.hinit, hbv10_1, hd.htot, hread2⟩
  · set st2 : DynBlockState w := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
    have hmem2_other : ∀ a, a / dynBlockLayout.b ≠ B_w →
        initBlockMem st1.mem B_w st1.initVal a = st1.mem a := fun a hne => by
      simp only [initBlockMem_apply]; simp [hne]
    have hinv2 : SgStoreInv w st2 st2.numBlocks none 0 :=
      { huc := hd.hinv.huc, hfull := hd.hinv.hfull,
        ht_le := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.ht_le,
        hw13 := hd.hinv.hw13, hmax_bd := by dsimp only [st2]; rw [hd.hN]; exact hd.hinv.hmax_bd,
        hmem_bd := hmem_init_bd st1.mem hd.hinv.hmem_bd,
        hbv_base := hd.hinv.hbv_base, hbv_end := hd.hinv.hbv_end, hvd := hd.hinv.hvd,
        hnd_all := hd.hinv.hnd_all, hdom := hd.hinv.hdom, hfree_nd := hd.hinv.hfree_nd,
        hfree_disj := hd.hinv.hfree_disj, hact_lt := hd.hinv.hact_lt,
        hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
        hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
        hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full,
        hlatest := hd.hinv.hlatest, hextra := hd.hinv.hextra,
        hwf := fun id' e' s' bu' hsg' hv' => by
          have hw1 := hd.hinv.hwf id' e' s' bu' hsg' hv'
          have hneW : e'.partner s' ≠ B_w := hBw_nsg1 id' e' s' bu' hsg' hv'
          refine ⟨hw1.1,
            (hmem2_other _ (by rw [dynSgIdAddr_div]; exact hneW)).trans hw1.2.1,
            (hmem2_other _ (by rw [dynSlotAddr_div]; exact hneW)).trans hw1.2.2.1,
            fun Bu' h1 h2 h3 => by
              dsimp only [st2] at h1 h2 h3
              rw [hbv10_1 Bu' h1 h2] at h3; simp at h3,
            hw1.2.2.2.2.1, fun hlive => ?_⟩
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlive
          exact ⟨h1, by dsimp only [st2]; rw [hd.hN]; exact h2,
            (hmem2_other _ (by rw [ptrAddr_div]; exact hneW)).trans h3,
            (hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega)).trans h4, h5, h6⟩ }
    have hlw2_eq : ∀ B', lookupSgWritten st2 B' = lookupSgWritten st1 B' := fun B' => by
      by_cases hbw : B' = B_w
      · subst hbw; rw [hd.hlw_Bw, (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr hBw_nsg1]
      · cases hm : lookupSgWritten st1 B' with
        | none =>
          exact (sgStore_lookupSgWritten_none_iff hinv2 B').mpr
            ((sgStore_lookupSgWritten_none_iff hd.hinv B').mp hm)
        | some val =>
          rcases val with ⟨id', s', e', bu'⟩
          obtain ⟨hsg', hv', hp'⟩ :=
            (sgStore_lookupSgWritten_some_iff hd.hinv B' id' s' e' bu').mp hm
          exact (sgStore_lookupSgWritten_some_iff hinv2 B' id' s' e' bu').mpr ⟨hsg', hv', hp'⟩
    have hlu2_eq : ∀ B', lookupSgUnwritten st2 B' = lookupSgUnwritten st1 B' := fun B' => by
      by_cases hB' : B' < st1.numBlocks
      · cases hm : lookupSgUnwritten st1 B' with
        | none =>
          exact (sgStore_lookupSgUnwritten_none_iff hinv2 hB').mpr
            ((sgStore_lookupSgUnwritten_none_iff hd.hinv hB').mp hm)
        | some val =>
          rcases val with ⟨id', s', e', bw'⟩
          obtain ⟨hN', hsg', hv', hp', hlv'⟩ :=
            (sgStore_lookupSgUnwritten_some_iff hd.hinv B' id' s' e' bw').mp hm
          exact (sgStore_lookupSgUnwritten_some_iff hinv2 B' id' s' e' bw').mpr
            ⟨hN', hsg', hv', hp', hlv'⟩
      · simp only [lookupSgUnwritten_eq]; simp [st2, hB']
    have hread2 : UnchainReadInv w mb N_new st2 := by
      unfold UnchainReadInv; intro i hi
      have h0 := hread i hi
      set B := i / dynBlockLayout.b
      dsimp only at h0 ⊢
      have hB_ltN : B < N_new := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      by_cases hBt : B < st.threshold
      · have hBt2 : B < st2.threshold := by dsimp only [st2]; rw [hd.ht]; exact hBt
        simp only [hBt, hBt2, ↓reduceIte] at h0 ⊢
        by_cases hB_w : B = B_w
        · have hlw0 : (lookupSgWritten st B).isSome = true := by
            rw [hB_w, (sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩]
            simp
          simp only [hlw0, ↓reduceIte] at h0
          have hlw2 : lookupSgWritten st2 B = none := by rw [hlw2_eq, hB_w, hd.hlw_Bw]
          simp only [hlw2, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          dsimp only [st2]; simp only [initBlockMem_apply]
          change (if B = B_w then st1.initVal else _) = mb.val i
          simp only [hB_w, ↓reduceIte, hinit1, h0]
        · have hlw_is : (lookupSgWritten st2 B).isSome = (lookupSgWritten st B).isSome := by
            rw [hlw2_eq]; exact Bool.eq_iff_iff.mpr (hd.hlw_other B hB_w).1
          rw [hlw_is]
          cases hlw : lookupSgWritten st B with
          | some _ =>
            simp only [hlw, Option.isSome_some, ↓reduceIte] at h0 ⊢
            dsimp only [st2]; rw [hd.hinit]; exact h0
          | none =>
            simp only [hlw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
            dsimp only [st2]
            rw [hmem2_other i hB_w, hd_mem_plain i (Or.inr hlw)]; exact h0
      · have hBt2 : ¬(B < st2.threshold) := by dsimp only [st2]; rw [hd.ht]; exact hBt
        simp only [hBt, hBt2, ↓reduceIte] at h0 ⊢
        have hlu_rel :
            (∀ id1 s1 e1 bw1, lookupSgUnwritten st B = some (id1, s1, e1, bw1) →
              ∃ id2 s2 e2, lookupSgUnwritten st2 B = some (id2, s2, e2, bw1)) ∧
            (lookupSgUnwritten st B = none → lookupSgUnwritten st2 B = none) := by
          by_cases hB_u : B = B_u
          · have hdead : isChainLive st e.ver B_u = false := by
              cases hl : isChainLive st e.ver B_u with
              | false => rfl
              | true =>
                exact absurd ⟨hlive_eq.trans hl, by rw [hd.ht]; omega, by rw [← hB_u]; exact hB_ltN⟩
                  hcond
            have hrel := hd.hlu_Bu_dead hdead
            rw [hB_u, hlu2_eq]
            exact ⟨fun id1 s1 e1 bw1 hm => by
                obtain ⟨id2, s2, e2, h1, _⟩ := hrel.1 id1 s1 e1 bw1 hm
                exact ⟨id2, s2, e2, h1⟩,
              hrel.2⟩
          · have hrel := hd.hlu_other B hB_u
            rw [hlu2_eq]
            exact ⟨fun id1 s1 e1 bw1 hm => by
                obtain ⟨id2, s2, e2, h1, _⟩ := hrel.1 id1 s1 e1 bw1 hm
                exact ⟨id2, s2, e2, h1⟩,
              hrel.2⟩
        cases hlu : lookupSgUnwritten st B with
        | none =>
          rw [hlu] at h0; dsimp only at h0
          rw [hlu_rel.2 hlu]; dsimp only [st2]
          have hneW : B ≠ B_w := by have := hw0.1; omega
          rw [hmem2_other i hneW, hd_mem_plain i (Or.inl (by omega))]; exact h0
        | some val =>
          rcases val with ⟨id', s', e', bw'⟩
          rw [hlu] at h0; dsimp only at h0
          obtain ⟨id2, s2, e2, hlu2⟩ := hlu_rel.1 id' s' e' bw' hlu
          rw [hlu2]; dsimp only [st2]
          obtain ⟨_, hsg', hv', hp', hlv'⟩ :=
            (sgStore_lookupSgUnwritten_some_iff h B id' s' e' bw').mp hlu
          have hbw'_neW : bw' ≠ B_w := fun heq => by
            have hu := (h.hwf sgId e s B_u hsg hval).2.2.2.2.1 id' e' s' B hsg' hv'
              (hp'.trans heq)
            obtain ⟨rfl, rfl⟩ := hu
            rw [hsg] at hsg'; cases hsg'; rw [hval] at hv'
            have hB_eq : B = B_u := (Option.some.inj hv').symm
            exact hcond ⟨hlive_eq.trans (hB_eq ▸ hlv'), by rw [hd.ht]; omega,
              hB_eq ▸ hB_ltN⟩
          have hbw'_lt : bw' < st.threshold := by
            rw [← hp']; exact (h.hwf id' e' s' B hsg' hv').1
          have hB_neW : B ≠ B_w := by have := hw0.1; omega
          have hne_addrW : (dynBlockLayout.chainedDataAddr bw' B (i % dynBlockLayout.b)) /
              dynBlockLayout.b ≠ B_w := by
            by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
            · rw [chainedDataAddr_div_lt _ _ _ hr]; exact hbw'_neW
            · rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide))]; exact hB_neW
          rw [hmem2_other _ hne_addrW,
            hd.hch bw' B (i % dynBlockLayout.b) (by omega) (Nat.mod_lt _ (by decide))]
          exact h0
    refine ⟨st2, fun fuel => by rw [hstep_eq fuel]; simp only [hcond, ↓reduceIte],
      hinv2, hd.hN, hd.ht, hd.hinit, hbv10_1, hd.htot, hread2⟩

/-- Full specification of `drainAllSg N_new false fuel st` (Shrink Cases 5A and 5C):
when `sgTotalChains st ≤ fuel` and `bv10` has no active bits in `[threshold, bvEnd)`, drains every
chain in `S` into `mem` in `sgTotalChains st` steps, producing
`∀ i < N_new * b, r.1.mem i = mb.val i`. -/
theorem drainAllSg_unchain_spec {w : ℕ} {mb : DynBlockModel} {N_new fuel : ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st st.numBlocks none 0)
    (hinit_bd : st.initVal < 2 ^ w)
    (hbv10 : ∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd →
      st.bv10.testBit (B_u - st.bvBase) = false)
    (hN_le : N_new ≤ st.numBlocks) (hfuel : sgTotalChains st ≤ fuel)
    (hread : UnchainReadInv w mb N_new st) :
    let r := drainAllSg N_new false fuel st
    (∀ a, r.1.mem a < 2 ^ w) ∧ r.1.initVal = st.initVal ∧
    r.2 = sgTotalChains st ∧
    (∀ i < N_new * dynBlockLayout.b, r.1.mem i = mb.val i) := by
  induction fuel generalizing st with
  | zero =>
    have hz : sgTotalChains st = 0 := by omega
    obtain ⟨hsg0, hvs0, hcf0, hlat0⟩ := sgStore_empty_of_chains_zero h hz
    rw [drainAllSg_zero]
    refine ⟨h.hmem_bd, rfl, hz.symm, fun i hi => ?_⟩
    have h0 := hread i hi
    dsimp only at h0
    have hlw0 : lookupSgWritten st (i / dynBlockLayout.b) = none :=
      (sgStore_lookupSgWritten_none_iff h _).mpr fun id _ _ _ he => by
        rw [hsg0 id] at he; simp at he
    have hB_lt : i / dynBlockLayout.b < st.numBlocks :=
      lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)) hN_le
    have hlu0 : lookupSgUnwritten st (i / dynBlockLayout.b) = none :=
      (sgStore_lookupSgUnwritten_none_iff h hB_lt).mpr fun id _ _ he _ => by
        rw [hsg0 id] at he; simp at he
    by_cases hBt : i / dynBlockLayout.b < st.threshold
    · simp only [hBt, ↓reduceIte, hlw0, Option.isSome_none, Bool.false_eq_true] at h0; exact h0
    · simp only [hBt, ↓reduceIte, hlu0] at h0; exact h0
  | succ fuel ih =>
    by_cases hz : sgTotalChains st = 0
    · obtain ⟨hsg0, hvs0, hcf0, hlat0⟩ := sgStore_empty_of_chains_zero h hz
      have hfv : firstNonEmptyVer st.verSgs 0 st.vCur = none := by
        cases hf : firstNonEmptyVer st.verSgs 0 st.vCur with
        | none => rfl
        | some v =>
          exact absurd (hvs0 v) (firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hf).2.2.1
      have hbody : drainAllSg N_new false (fuel + 1) st = (st, 0) := by
        rw [drainAllSg_succ]
        simp [hfv, hcf0, hlat0]
      rw [hbody]
      refine ⟨h.hmem_bd, rfl, hz.symm, fun i hi => ?_⟩
      have h0 := hread i hi
      dsimp only at h0
      have hlw0 : lookupSgWritten st (i / dynBlockLayout.b) = none :=
        (sgStore_lookupSgWritten_none_iff h _).mpr fun id _ _ _ he => by
          rw [hsg0 id] at he; simp at he
      have hB_lt : i / dynBlockLayout.b < st.numBlocks :=
        lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)) hN_le
      have hlu0 : lookupSgUnwritten st (i / dynBlockLayout.b) = none :=
        (sgStore_lookupSgUnwritten_none_iff h hB_lt).mpr fun id _ _ he _ => by
          rw [hsg0 id] at he; simp at he
      by_cases hBt : i / dynBlockLayout.b < st.threshold
      · simp only [hBt, ↓reduceIte, hlw0, Option.isSome_none, Bool.false_eq_true] at h0; exact h0
      · simp only [hBt, ↓reduceIte, hlu0] at h0; exact h0
    · obtain ⟨st2, hstep, hinv2, hN2, _, hi2, hbv2, htot2, hread2⟩ :=
        drainAllSg_unchain_step h hinit_bd hbv10 hN_le (by omega) hread
      rw [hstep fuel]
      have hrec := ih hinv2 (by rw [hi2]; exact hinit_bd) hbv2 (by rw [hN2]; exact hN_le)
        (by omega) hread2
      exact ⟨hrec.1, hrec.2.1.trans hi2, by dsimp only; omega, hrec.2.2.2⟩

/-! ## Section 3: `drainAllSg N_new true` (Shrink Case 5B: Chain → Bitvec) -/

/-- Single-step lemma for `drainAllSg N_new true` on an aligned window `[threshold, N_new)`. -/
private theorem drainAllSg_toBv10_step {w maxBu : ℕ} {mb : DynBlockModel} {N_new : ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu none 0)
    (hinit_bd : st.initVal < 2 ^ w) (hN : st.numBlocks = N_new)
    (hbb : st.bvBase = st.threshold) (hbe : st.bvEnd = N_new)
    (hbvz : ∀ k, N_new - st.threshold ≤ k → st.bv01.testBit k = false ∧ st.bv10.testBit k = false)
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < N_new → st.bv10.testBit (B_u - st.threshold) = true →
        st.bv01.testBit (B_u - st.threshold) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < N_new → st.bv10.testBit (B₁ - st.threshold) = true →
        st.threshold ≤ B₂ → B₂ < N_new → st.bv10.testBit (B₂ - st.threshold) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (hread : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i)
    (hpos : 0 < sgTotalChains st) :
    ∃ st2,
      (∀ fuel, drainAllSg N_new true (fuel + 1) st =
        let r := drainAllSg N_new true fuel st2
        (r.1, r.2 + 1)) ∧
      SgStoreInv w st2 maxBu none 0 ∧
      st2.numBlocks = N_new ∧ st2.threshold = st.threshold ∧ st2.initVal = st.initVal ∧
      st2.bvBase = st2.threshold ∧ st2.bvEnd = N_new ∧ st2.bv01 = st.bv01 ∧
      (∀ k, N_new - st2.threshold ≤ k → st2.bv01.testBit k = false ∧ st2.bv10.testBit k = false) ∧
      ((∀ B_u, st2.threshold ≤ B_u → B_u < N_new → st2.bv10.testBit (B_u - st2.threshold) = true →
          st2.bv01.testBit (B_u - st2.threshold) = false ∧
          let B_w := st2.mem (dynBlockLayout.ptrAddr B_u)
          B_w < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
        (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < N_new → st2.bv10.testBit (B₁ - st2.threshold) = true →
          st2.threshold ≤ B₂ → B₂ < N_new → st2.bv10.testBit (B₂ - st2.threshold) = true →
          st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)) ∧
      (∀ i < N_new * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i) ∧
      sgTotalChains st2 + 1 = sgTotalChains st ∧
      dynBlockPot w st2 + 40 ≤ dynBlockPot w st := by
  obtain ⟨sgId, e, s, B_u, hpick, hact, hsg, hfm, hval⟩ := drainAllSg_pick_some h hpos
  set B_w := e.partner s
  set st1 := deleteFromSg st sgId s
  have hd := deleteFromSg_spec h hact hsg hval
  have ht1 : st1.threshold = st.threshold := hd.ht
  have hinit1 : st1.initVal = st.initVal := hd.hinit
  have hbb_le1 : st1.bvBase ≤ st1.threshold := hd.hinv.hbv_base
  have hw0 := h.hwf sgId e s B_u hsg hval
  have hBw_lt1 : B_w < st1.threshold := by rw [ht1]; exact hw0.1
  have hBw_nsg1 : ∀ id' e' (s' : Fin w) bu', st1.sgMap id' = some e' →
      e'.idx.vals s' = some bu' → e'.partner s' ≠ B_w :=
    (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
  have hlive_eq : isChainLive st1 e.ver B_u = isChainLive st e.ver B_u := by
    simp only [isChainLive_eq]; rw [hd.hvc, hd.hvd]
  have hstep_eq : ∀ fuel, drainAllSg N_new true (fuel + 1) st =
      let st2 :=
        if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < N_new ∧
            st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd then
          { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
        else
          { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
      let r := drainAllSg N_new true fuel st2
      (r.1, r.2 + 1) := fun fuel => by
    rw [drainAllSg_succ]
    rcases hpick with ⟨v, hfv, hhd⟩ | ⟨hfv, rest, hcf⟩ | ⟨hfv, hcf, hlat⟩
    · simp only [hfv, hhd, hsg, hfm, true_and, Bool.not_true, Bool.false_eq_true, false_and,
        ↓reduceIte]; rfl
    · simp only [hfv, hcf, hsg, hfm, true_and, Bool.not_true, Bool.false_eq_true, false_and,
        ↓reduceIte]; rfl
    · simp only [hfv, hcf, hlat, hsg, hfm, true_and, Bool.not_true, Bool.false_eq_true, false_and,
        ↓reduceIte]; rfl
  have hpot_del : dynBlockPot w st1 + 80 ≤ dynBlockPot w st := by
    have hmiss := hd.hmiss; have htot := hd.htot; have hgold := hd.hgold
    have hgold_div : (6 * sgGoldNum st1) / w ≤ (6 * sgGoldNum st) / w :=
      Nat.div_le_div_right (by dsimp only [st1]; omega)
    simp only [dynBlockPot_eq]
    dsimp only [st1] at hgold_div ⊢
    rw [hd.hbv10_cnt, hd.hvc, hd.hvd]
    split_ifs at hmiss <;> omega
  by_cases hcond : isChainLive st1 e.ver B_u = true ∧ st1.threshold ≤ B_u ∧ B_u < N_new ∧
      st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd
  · set st2 : DynBlockState w := { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
    have hlive0 : isChainLive st e.ver B_u = true := hlive_eq ▸ hcond.1
    obtain ⟨hBu_ge0, _, hptr_w0, hptr_u0, hnbv0, _⟩ := hw0.2.2.2.2.2 hlive0
    have hBu_nbv1 : st1.bv01.testBit (B_u - st1.bvBase) = false ∧
        st1.bv10.testBit (B_u - st1.bvBase) = false := by
      rw [hd.hbb, hd.hbv01, hd.hbv10]
      exact hnbv0 (by rw [← hd.hbb]; exact hcond.2.2.2.1) (by rw [← hd.hbe]; exact hcond.2.2.2.2)
    have hbv10_bit : ∀ k, st2.bv10.testBit k =
        (st1.bv10.testBit k || decide (k = B_u - st1.bvBase)) :=
      fun k => testBit_or_one_shiftLeft st1.bv10 (B_u - st1.bvBase) k
    have hBu_nlive1 : ∀ id' e' (s' : Fin w), st1.sgMap id' = some e' →
        e'.idx.vals s' = some B_u → isChainLive st1 e'.ver B_u = false := by
      intro id' e' s' hsg' hv'
      cases hl' : isChainLive st1 e'.ver B_u with
      | false => rfl
      | true =>
        have hsome := (sgStore_lookupSgUnwritten_some_iff hd.hinv B_u id' s' e'
          (e'.partner s')).mpr ⟨by rw [hd.hN, hN]; exact hcond.2.2.1, hsg', hv', rfl, hl'⟩
        rw [hd.hlu_Bu_live hlive0] at hsome; simp at hsome
    have hinv2 : SgStoreInv w st2 maxBu none 0 :=
      { huc := hd.hinv.huc, hfull := hd.hinv.hfull, ht_le := hd.hinv.ht_le, hw13 := hd.hinv.hw13,
        hmax_bd := hd.hinv.hmax_bd, hmem_bd := hd.hinv.hmem_bd, hbv_base := hd.hinv.hbv_base,
        hbv_end := hd.hinv.hbv_end, hvd := hd.hinv.hvd, hnd_all := hd.hinv.hnd_all,
        hdom := hd.hinv.hdom, hfree_nd := hd.hinv.hfree_nd, hfree_disj := hd.hinv.hfree_disj,
        hact_lt := hd.hinv.hact_lt, hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
        hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
        hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full,
        hlatest := hd.hinv.hlatest, hextra := hd.hinv.hextra,
        hwf := fun id' e' s' bu' hsg' hv' => by
          have hw1 := hd.hinv.hwf id' e' s' bu' hsg' hv'
          refine ⟨hw1.1, hw1.2.1, hw1.2.2.1, fun Bu2 h1 h2 h3 => ?_, hw1.2.2.2.2.1, fun hlv => ?_⟩
          · dsimp only [st2] at h1 h2 h3 ⊢
            rw [hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h3
            rcases h3 with h3a | h3b
            · exact hw1.2.2.2.1 Bu2 h1 h2 h3a
            · have heq : Bu2 = B_u := by omega
              rw [heq, hd.hptr, hptr_u0]; exact (hBw_nsg1 id' e' s' bu' hsg' hv').symm
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlv
            have hneU : bu' ≠ B_u := fun heq => by
              subst heq; have hf := hBu_nlive1 id' e' s' hsg' hv'
              have hl1 : isChainLive st1 e'.ver bu' = true := hlv
              rw [hf] at hl1; simp at hl1
            refine ⟨h1, h2, h3, h4, fun hb1 hb2 => ?_, h6⟩
            obtain ⟨h01, h10⟩ := h5 hb1 hb2
            refine ⟨h01, ?_⟩
            dsimp only [st2] at hb1 ⊢
            rw [hbv10_bit, h10]; simp [show bu' - st1.bvBase ≠ B_u - st1.bvBase by omega] }
    have hbv10_wf2 :
        (∀ B_u', st2.threshold ≤ B_u' → B_u' < N_new →
          st2.bv10.testBit (B_u' - st2.threshold) = true →
          st2.bv01.testBit (B_u' - st2.threshold) = false ∧
          let B_w' := st2.mem (dynBlockLayout.ptrAddr B_u')
          B_w' < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr B_w') = B_u') ∧
        (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < N_new →
          st2.bv10.testBit (B₁ - st2.threshold) = true →
          st2.threshold ≤ B₂ → B₂ < N_new →
          st2.bv10.testBit (B₂ - st2.threshold) = true →
          st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
      have hbb1 : st1.bvBase = st1.threshold := by rw [hd.hbb, hd.ht, hbb]
      refine ⟨fun Bu' h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
      · dsimp only [st2] at h1 h3 ⊢
        rw [← hbb1, hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h3
        rcases h3 with h3a | h3b
        · rw [hd.hbb, hd.hbv10, hbb] at h3a
          obtain ⟨h01, hlt, hback⟩ := hbv10_wf.1 Bu' (by rw [← hd.ht]; exact h1) h2 h3a
          exact ⟨by rw [hd.ht, hd.hbv01]; exact h01,
            by rw [hd.hptr, hd.ht]; exact hlt, by rw [hd.hptr, hd.hptr]; exact hback⟩
        · have heq : Bu' = B_u := by omega
          rw [heq]
          exact ⟨by rw [← hbb1]; exact hBu_nbv1.1,
            by rw [hd.hptr B_u, hptr_u0]; exact hBw_lt1,
            by rw [hd.hptr B_u, hptr_u0, hd.hptr B_w]; exact hptr_w0⟩
      · dsimp only [st2] at h1 h3 h4 h6 heq
        rw [hd.hptr, hd.hptr] at heq
        rw [← hbb1, hbv10_bit, Bool.or_eq_true, decide_eq_true_iff] at h3 h6
        rcases h3 with h3a | h3b <;> rcases h6 with h6a | h6b
        · rw [hd.hbb, hd.hbv10, hbb] at h3a h6a
          exact hbv10_wf.2 B1 B2 (by rw [← hd.ht]; exact h1) h2 h3a
            (by rw [← hd.ht]; exact h4) h5 h6a heq
        · have hB2 : B2 = B_u := by omega
          subst hB2; rw [hptr_u0] at heq
          rw [hd.hbb, hd.hbv10, hbb] at h3a
          exact absurd heq (hw0.2.2.2.1 B1 (by rw [← hd.ht]; exact h1) (by rw [hbe]; exact h2)
            (by rw [hbb]; exact h3a))
        · have hB1 : B1 = B_u := by omega
          subst hB1; rw [hptr_u0] at heq
          rw [hd.hbb, hd.hbv10, hbb] at h6a
          exact absurd heq.symm (hw0.2.2.2.1 B2 (by rw [← hd.ht]; exact h4) (by rw [hbe]; exact h5)
            (by rw [hbb]; exact h6a))
        · omega
    have hbv10_cnt2 : activeBv10Count st2 = activeBv10Count st1 + 1 := by
      simp only [activeBv10Count_eq]; dsimp only [st2]
      have hbb1 : st1.bvBase = st1.threshold := by rw [hd.hbb, hd.ht, hbb]
      rw [hbb1, Nat.sub_self, Nat.shiftRight_zero, Nat.shiftRight_zero]
      exact bvPopcount_setBit_false (by omega) (by rw [← hbb1]; exact hBu_nbv1.2)
    have hpot2 : dynBlockPot w st2 + 40 ≤ dynBlockPot w st := by
      have heq_pot : dynBlockPot w st2 = dynBlockPot w st1 + 40 := by
        simp only [dynBlockPot_eq]; rw [hbv10_cnt2]
        have : sgTotalChains st2 = sgTotalChains st1 ∧ sgMissingSlots st2 = sgMissingSlots st1 ∧
            sgGoldNum st2 = sgGoldNum st1 ∧ st2.vCur = st1.vCur ∧ st2.verDict = st1.verDict :=
          ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]; omega
      omega
    have hread2 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := by
      intro i hi
      rw [← hread i hi]
      have hfull1 : st1.fullInit = false := hd.hfull.trans h.hfull
      have hfull2 : st2.fullInit = false := hfull1
      by_cases hB : i / dynBlockLayout.b = B_w
      · have hlt2 : i / dynBlockLayout.b < st2.threshold := by rw [hB]; exact hBw_lt1
        have his10_2 : isBv10Written st2 B_w = true := by
          simp only [isBv10Written_eq]; dsimp only [st2]
          rw [hd.hptr B_w, hptr_w0, hd.hptr B_u, hptr_u0, testBit_or_one_shiftLeft]
          simp [hBw_lt1, hcond.2.1, hcond.2.2.2.1, hcond.2.2.2.2]; rfl
        have h10_0 : isBv10Written st B_w = false := by
          simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
          rintro ⟨_, h1, _, h2, h3, h4⟩; exact hw0.2.2.2.1 _ h1 h2 h3 h4
        have hlw0 : lookupSgWritten st B_w = some (sgId, s, e, B_u) :=
          (sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩
        rw [chainRead_lt_bv10 st2 hfull2 hlt2 (by rw [hB]; exact his10_2),
          chainRead_lt_sg st h.hfull (by rw [hB]; exact hw0.1) (by rw [hB]; exact h10_0)
            (by rw [hB]; exact hlw0), hd.hinit]
      · by_cases hU : i / dynBlockLayout.b = B_u
        · have hge2 : st2.threshold ≤ i / dynBlockLayout.b := by rw [hU]; exact hcond.2.1
          have h01_0 : ¬(st.bvBase ≤ B_u ∧ B_u < st.bvEnd ∧
              st.bv01.testBit (B_u - st.bvBase) = true) := by
            rintro ⟨h1, h2, h3⟩; rw [(hnbv0 h1 h2).1] at h3; simp at h3
          have h10_0 : ¬(st.bvBase ≤ B_u ∧ B_u < st.bvEnd ∧
              st.bv10.testBit (B_u - st.bvBase) = true) := by
            rintro ⟨h1, h2, h3⟩; rw [(hnbv0 h1 h2).2] at h3; simp at h3
          have hlu0 : lookupSgUnwritten st B_u = some (sgId, s, e, B_w) :=
            (sgStore_lookupSgUnwritten_some_iff h B_u sgId s e B_w).mpr
              ⟨by rw [hN]; exact hcond.2.2.1, hsg, hval, rfl, hlive0⟩
          rw [chainRead_ge_bv10 st2 hfull2 hge2 (by rw [hU]; exact hcond.2.2.2.1)
              (by rw [hU]; exact hcond.2.2.2.2) (by rw [hU]; exact hBu_nbv1.1)
              (by rw [hU, show st2.bvBase = st1.bvBase from rfl, hbv10_bit]; simp),
            chainRead_ge_sg st h.hfull (by rw [hU]; exact hBu_ge0)
              (by rw [hU]; exact h01_0) (by rw [hU]; exact h10_0) (by rw [hU]; exact hlu0)]
          dsimp only [st2]; rw [hU, hd.hptr, hptr_u0]
          exact hd.hch B_w B_u (i % dynBlockLayout.b) (by omega) (Nat.mod_lt _ (by decide))
        · rw [← deleteFromSg_read_eq h (fun Bu h1 h2 h3 =>
            (hbv10_wf.1 Bu h1 (by rw [← hbe]; exact h2) (by rw [← hbb]; exact h3)).2.1)
            hd hB (Or.inr hU)]
          change (dynBlockRead st2 i).1 = (dynBlockRead st1 i).1
          by_cases hBt : i / dynBlockLayout.b < st1.threshold
          · have his10 : isBv10Written st2 (i / dynBlockLayout.b) =
                isBv10Written st1 (i / dynBlockLayout.b) := by
              simp only [isBv10Written_eq]; dsimp only [st2]; rw [decide_eq_decide]
              constructor
              · rintro ⟨h1, h2, h3, h4, h5, h6⟩
                rw [testBit_or_one_shiftLeft, Bool.or_eq_true, decide_eq_true_iff] at h5
                rcases h5 with h5a | h5b
                · exact ⟨h1, h2, h3, h4, h5a, h6⟩
                · have heq : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) = B_u := by
                    omega
                  rw [heq, hd.hptr, hptr_u0] at h6; exact absurd h6.symm hB
              · rintro ⟨h1, h2, h3, h4, h5, h6⟩
                exact ⟨h1, h2, h3, h4, by rw [testBit_or_one_shiftLeft, h5]; rfl, h6⟩
            have hlw2 : lookupSgWritten st2 (i / dynBlockLayout.b) =
                lookupSgWritten st1 (i / dynBlockLayout.b) := rfl
            cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
            | true =>
              rw [chainRead_lt_bv10 st2 hfull2 hBt (his10.trans h10),
                chainRead_lt_bv10 st1 hfull1 hBt h10]
            | false =>
              cases hlw1 : lookupSgWritten st1 (i / dynBlockLayout.b) with
              | some val =>
                rcases val with ⟨id', s', e', bu'⟩
                rw [chainRead_lt_sg st2 hfull2 hBt (his10.trans h10) (hlw2.trans hlw1),
                  chainRead_lt_sg st1 hfull1 hBt h10 hlw1]
              | none =>
                rw [chainRead_lt_plain st2 hfull2 hBt (his10.trans h10) (hlw2.trans hlw1),
                  chainRead_lt_plain st1 hfull1 hBt h10 hlw1]
          · have hge1 : st1.threshold ≤ i / dynBlockLayout.b := by omega
            have h10_eq : st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) =
                st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) := by
              change st2.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = _
              rw [hbv10_bit]
              have hne : i / dynBlockLayout.b - st1.bvBase ≠ B_u - st1.bvBase := by omega
              simp [hne]
            have hlu2 : lookupSgUnwritten st2 (i / dynBlockLayout.b) =
                lookupSgUnwritten st1 (i / dynBlockLayout.b) := rfl
            by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
                st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
            · rw [chainRead_ge_bv01 st2 hfull2 hge1 h01.1 h01.2.1 h01.2.2,
                chainRead_ge_bv01 st1 hfull1 hge1 h01.1 h01.2.1 h01.2.2]
            · by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
                  st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
              · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
                  cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
                  | false => rfl
                  | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
                rw [chainRead_ge_bv10 st2 hfull2 hge1 h10.1 h10.2.1 h01f (h10_eq.trans h10.2.2),
                  chainRead_ge_bv10 st1 hfull1 hge1 h10.1 h10.2.1 h01f h10.2.2]
              · have h10_2 : ¬(st2.bvBase ≤ i / dynBlockLayout.b ∧
                    i / dynBlockLayout.b < st2.bvEnd ∧
                    st2.bv10.testBit (i / dynBlockLayout.b - st2.bvBase) = true) := by
                  rintro ⟨h1, h2, h3⟩; rw [h10_eq] at h3; exact h10 ⟨h1, h2, h3⟩
                cases hlu1 : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
                | none =>
                  rw [chainRead_ge_00 st2 hfull2 hge1 h01 h10_2 (hlu2.trans hlu1),
                    chainRead_ge_00 st1 hfull1 hge1 h01 h10 hlu1]
                | some val =>
                  rcases val with ⟨id', s', e', bw'⟩
                  rw [chainRead_ge_sg st2 hfull2 hge1 h01 h10_2 (hlu2.trans hlu1),
                    chainRead_ge_sg st1 hfull1 hge1 h01 h10 hlu1]
    refine ⟨st2, fun fuel => by rw [hstep_eq fuel]; simp only [hcond, and_self, ↓reduceIte],
      hinv2, hd.hN.trans hN, hd.ht, hd.hinit, by rw [hd.hbb, hd.ht, hbb], hd.hbe.trans hbe,
      hd.hbv01, fun k hk => ⟨by rw [hd.hbv01]; exact (hbvz k (by rw [← hd.ht]; exact hk)).1,
        by rw [hbv10_bit, hd.hbv10, (hbvz k (by rw [← hd.ht]; exact hk)).2]
           have hbb1 : st1.bvBase = st1.threshold := by rw [hd.hbb, hd.ht, hbb]
           have ht2 : st2.threshold = st1.threshold := rfl
           have hBu_lt : B_u < N_new := hcond.2.2.1
           have hne : k ≠ B_u - st1.bvBase := by omega
           simp [hne]⟩,
      hbv10_wf2, hread2, hd.htot, hpot2⟩
  · set st2 : DynBlockState w := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
    have hmem2_other : ∀ a, a / dynBlockLayout.b ≠ B_w →
        initBlockMem st1.mem B_w st1.initVal a = st1.mem a := fun a hne => by
      simp only [initBlockMem_apply]; simp [hne]
    have hBw_nbv10 : ∀ Bu', st.threshold ≤ Bu' → Bu' < N_new →
        st.bv10.testBit (Bu' - st.threshold) = true →
        st.mem (dynBlockLayout.ptrAddr Bu') ≠ B_w := fun Bu' h1 h2 h3 =>
      hw0.2.2.2.1 Bu' h1 (by rw [hbe]; exact h2) (by rw [hbb]; exact h3)
    have hinv2 : SgStoreInv w st2 maxBu none 0 :=
      { huc := hd.hinv.huc, hfull := hd.hinv.hfull, ht_le := hd.hinv.ht_le, hw13 := hd.hinv.hw13,
        hmax_bd := hd.hinv.hmax_bd,
        hmem_bd := fun a => by
          dsimp only [st2]; simp only [initBlockMem_apply]; split_ifs
          · rw [hd.hinit]; exact hinit_bd
          · exact hd.hinv.hmem_bd a,
        hbv_base := hd.hinv.hbv_base, hbv_end := hd.hinv.hbv_end, hvd := hd.hinv.hvd,
        hnd_all := hd.hinv.hnd_all, hdom := hd.hinv.hdom, hfree_nd := hd.hinv.hfree_nd,
        hfree_disj := hd.hinv.hfree_disj, hact_lt := hd.hinv.hact_lt,
        hnext_eq := hd.hinv.hnext_eq, hnext_bd := hd.hinv.hnext_bd,
        hver_hi := hd.hinv.hver_hi, hcnt_hi := hd.hinv.hcnt_hi, hver_sgs := hd.hinv.hver_sgs,
        hcur_cnt := hd.hinv.hcur_cnt, hcur_full := hd.hinv.hcur_full,
        hlatest := hd.hinv.hlatest, hextra := hd.hinv.hextra,
        hwf := fun id' e' s' bu' hsg' hv' => by
          have hw1 := hd.hinv.hwf id' e' s' bu' hsg' hv'
          have hneW : e'.partner s' ≠ B_w := hBw_nsg1 id' e' s' bu' hsg' hv'
          refine ⟨hw1.1,
            (hmem2_other _ (by rw [dynSgIdAddr_div]; exact hneW)).trans hw1.2.1,
            (hmem2_other _ (by rw [dynSlotAddr_div]; exact hneW)).trans hw1.2.2.1,
            fun Bu' h1 h2 h3 => by
              dsimp only [st2] at h1 h2 h3 ⊢
              rw [hmem2_other _ (by rw [ptrAddr_div]; omega)]
              exact hw1.2.2.2.1 Bu' h1 h2 h3,
            hw1.2.2.2.2.1, fun hlv => ?_⟩
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw1.2.2.2.2.2 hlv
          exact ⟨h1, h2, (hmem2_other _ (by rw [ptrAddr_div]; exact hneW)).trans h3,
            (hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega)).trans h4, h5, h6⟩ }
    have hbv10_wf2 :
        (∀ B_u', st2.threshold ≤ B_u' → B_u' < N_new →
          st2.bv10.testBit (B_u' - st2.threshold) = true →
          st2.bv01.testBit (B_u' - st2.threshold) = false ∧
          let B_w' := st2.mem (dynBlockLayout.ptrAddr B_u')
          B_w' < st2.threshold ∧ st2.mem (dynBlockLayout.ptrAddr B_w') = B_u') ∧
        (∀ B₁ B₂, st2.threshold ≤ B₁ → B₁ < N_new →
          st2.bv10.testBit (B₁ - st2.threshold) = true →
          st2.threshold ≤ B₂ → B₂ < N_new →
          st2.bv10.testBit (B₂ - st2.threshold) = true →
          st2.mem (dynBlockLayout.ptrAddr B₁) = st2.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂) := by
      refine ⟨fun Bu' h1 h2 h3 => ?_, fun B1 B2 h1 h2 h3 h4 h5 h6 heq => ?_⟩
      · dsimp only [st2] at h1 h3 ⊢
        rw [hd.ht, hd.hbv10] at h3
        obtain ⟨h01, hlt, hback⟩ := hbv10_wf.1 Bu' (by rw [← hd.ht]; exact h1) h2 h3
        have hptrU : initBlockMem st1.mem B_w st1.initVal (dynBlockLayout.ptrAddr Bu') =
            st.mem (dynBlockLayout.ptrAddr Bu') :=
          (hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega)).trans (hd.hptr _)
        have hneW := hBw_nbv10 Bu' (by rw [← hd.ht]; exact h1) h2 h3
        exact ⟨by rw [hd.ht, hd.hbv01]; exact h01,
          by rw [hptrU, hd.ht]; exact hlt,
          by rw [hptrU, hmem2_other _ (by rw [ptrAddr_div]; exact hneW), hd.hptr]; exact hback⟩
      · dsimp only [st2] at h1 h3 h4 h6 heq
        rw [hd.ht, hd.hbv10] at h3 h6
        rw [hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega), hd.hptr,
          hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega), hd.hptr] at heq
        exact hbv10_wf.2 B1 B2 (by rw [← hd.ht]; exact h1) h2 h3
          (by rw [← hd.ht]; exact h4) h5 h6 heq
    have hread2 : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st2 i).1 = mb.val i := by
      intro i hi
      rw [← hread i hi]
      have hB_ltN : i / dynBlockLayout.b < N_new :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
      have hfull1 : st1.fullInit = false := hd.hfull.trans h.hfull
      have hfull2 : st2.fullInit = false := hfull1
      by_cases hB : i / dynBlockLayout.b = B_w
      · have hlt2 : i / dynBlockLayout.b < st2.threshold := by rw [hB]; exact hBw_lt1
        have h10_0 : isBv10Written st B_w = false := by
          simp only [isBv10Written_eq]; rw [decide_eq_false_iff_not]
          rintro ⟨_, h1, _, h2, h3, h4⟩; exact hw0.2.2.2.1 _ h1 h2 h3 h4
        have h10_2 : isBv10Written st2 B_w = false := by
          simp only [isBv10Written_eq]; dsimp only [st2]; rw [decide_eq_false_iff_not]
          rintro ⟨_, h1, _, h2, h3, h4⟩
          rw [hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega), hd.hptr] at h4
          rw [hd.ht] at h1; rw [hd.hbe] at h2; rw [hd.hbb, hd.hbv10] at h3
          exact hw0.2.2.2.1 _ h1 h2 h3 h4
        have hlw0 : lookupSgWritten st B_w = some (sgId, s, e, B_u) :=
          (sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩
        have hlw2 : lookupSgWritten st2 B_w = none :=
          (sgStore_lookupSgWritten_none_iff hinv2 B_w).mpr hBw_nsg1
        rw [chainRead_lt_plain st2 hfull2 hlt2 (by rw [hB]; exact h10_2) (by rw [hB]; exact hlw2),
          chainRead_lt_sg st h.hfull (by rw [hB]; exact hw0.1) (by rw [hB]; exact h10_0)
            (by rw [hB]; exact hlw0)]
        dsimp only [st2]; simp only [initBlockMem_apply]; simp [hB, hinit1]
      · have hnot_live_hit : isChainLive st e.ver B_u = false ∨ i / dynBlockLayout.b ≠ B_u := by
          by_cases hU : i / dynBlockLayout.b = B_u
          · left
            cases hl : isChainLive st e.ver B_u with
            | false => rfl
            | true =>
              obtain ⟨hge0, _, _, _, _, _⟩ := hw0.2.2.2.2.2 hl
              exact absurd ⟨hlive_eq.trans hl, by rw [hd.ht]; exact hge0,
                by rw [← hU]; exact hB_ltN,
                by rw [hd.hbb, hbb]; exact hge0, by rw [hd.hbe, hbe, ← hU]; exact hB_ltN⟩ hcond
          · exact Or.inr hU
        rw [← deleteFromSg_read_eq h (fun Bu h1 h2 h3 =>
          (hbv10_wf.1 Bu h1 (by rw [← hbe]; exact h2) (by rw [← hbb]; exact h3)).2.1)
          hd hB hnot_live_hit]
        have hlw2_eq : ∀ B', B' ≠ B_w → lookupSgWritten st2 B' = lookupSgWritten st1 B' :=
          fun B' hne => by
            cases hm : lookupSgWritten st1 B' with
            | none =>
              exact (sgStore_lookupSgWritten_none_iff hinv2 B').mpr
                ((sgStore_lookupSgWritten_none_iff hd.hinv B').mp hm)
            | some val =>
              rcases val with ⟨id', s', e', bu'⟩
              obtain ⟨hsg', hv', hp'⟩ :=
                (sgStore_lookupSgWritten_some_iff hd.hinv B' id' s' e' bu').mp hm
              exact (sgStore_lookupSgWritten_some_iff hinv2 B' id' s' e' bu').mpr ⟨hsg', hv', hp'⟩
        have hlu2_eq : ∀ B', lookupSgUnwritten st2 B' = lookupSgUnwritten st1 B' := fun B' => by
          by_cases hB' : B' < st1.numBlocks
          · cases hm : lookupSgUnwritten st1 B' with
            | none =>
              exact (sgStore_lookupSgUnwritten_none_iff hinv2 hB').mpr
                ((sgStore_lookupSgUnwritten_none_iff hd.hinv hB').mp hm)
            | some val =>
              rcases val with ⟨id', s', e', bw'⟩
              obtain ⟨hN', hsg', hv', hp', hlv'⟩ :=
                (sgStore_lookupSgUnwritten_some_iff hd.hinv B' id' s' e' bw').mp hm
              exact (sgStore_lookupSgUnwritten_some_iff hinv2 B' id' s' e' bw').mpr
                ⟨hN', hsg', hv', hp', hlv'⟩
          · simp only [lookupSgUnwritten_eq]; simp [st2, hB']
        by_cases hBt : i / dynBlockLayout.b < st1.threshold
        · have h10_eq : isBv10Written st2 (i / dynBlockLayout.b) =
              isBv10Written st1 (i / dynBlockLayout.b) := by
            simp only [isBv10Written_eq]; dsimp only [st2]; rw [decide_eq_decide]
            have hp_eq := hmem2_other (dynBlockLayout.ptrAddr (i / dynBlockLayout.b))
              (by rw [ptrAddr_div]; exact hB)
            rw [hp_eq]
            constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩
            · rw [hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega)] at h6
              exact ⟨h1, h2, h3, h4, h5, h6⟩
            · exact ⟨h1, h2, h3, h4, h5,
                (hmem2_other _ (by rw [ptrAddr_div]; have := hd.ht; omega)).trans h6⟩
          cases h10 : isBv10Written st1 (i / dynBlockLayout.b) with
          | true =>
            rw [chainRead_lt_bv10 st2 hfull2 hBt (h10_eq.trans h10),
              chainRead_lt_bv10 st1 hfull1 hBt h10]
          | false =>
            cases hlw1 : lookupSgWritten st1 (i / dynBlockLayout.b) with
            | some val =>
              rcases val with ⟨id', s', e', bu'⟩
              rw [chainRead_lt_sg st2 hfull2 hBt (h10_eq.trans h10) ((hlw2_eq _ hB).trans hlw1),
                chainRead_lt_sg st1 hfull1 hBt h10 hlw1]
            | none =>
              rw [chainRead_lt_plain st2 hfull2 hBt (h10_eq.trans h10) ((hlw2_eq _ hB).trans hlw1),
                chainRead_lt_plain st1 hfull1 hBt h10 hlw1]
              exact hmem2_other i hB
        · have hge1 : st1.threshold ≤ i / dynBlockLayout.b := by omega
          by_cases h01 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
              st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = true
          · rw [chainRead_ge_bv01 st2 hfull2 hge1 h01.1 h01.2.1 h01.2.2,
              chainRead_ge_bv01 st1 hfull1 hge1 h01.1 h01.2.1 h01.2.2]
            exact hmem2_other i (by omega)
          · by_cases h10 : st1.bvBase ≤ i / dynBlockLayout.b ∧ i / dynBlockLayout.b < st1.bvEnd ∧
                st1.bv10.testBit (i / dynBlockLayout.b - st1.bvBase) = true
            · have h01f : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) = false := by
                cases hb : st1.bv01.testBit (i / dynBlockLayout.b - st1.bvBase) with
                | false => rfl
                | true => exact absurd ⟨h10.1, h10.2.1, hb⟩ h01
              rw [chainRead_ge_bv10 st2 hfull2 hge1 h10.1 h10.2.1 h01f h10.2.2,
                chainRead_ge_bv10 st1 hfull1 hge1 h10.1 h10.2.1 h01f h10.2.2]
              have hptrU : st2.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) =
                  st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) :=
                hmem2_other _ (by rw [ptrAddr_div]; omega)
              rw [hptrU]
              have hbw'_neW : st1.mem (dynBlockLayout.ptrAddr (i / dynBlockLayout.b)) ≠ B_w := by
                rw [hd.hptr]
                exact hBw_nbv10 _ (by rw [← hd.ht]; exact hge1) hB_ltN
                  (by rw [← hbb, ← hd.hbb, ← hd.hbv10]; exact h10.2.2)
              refine hmem2_other _ ?_
              by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
              · rw [chainedDataAddr_div_lt _ _ _ hr]; exact hbw'_neW
              · rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide))]; omega
            · cases hlu1 : lookupSgUnwritten st1 (i / dynBlockLayout.b) with
              | none =>
                rw [chainRead_ge_00 st2 hfull2 hge1 h01 h10 ((hlu2_eq _).trans hlu1),
                  chainRead_ge_00 st1 hfull1 hge1 h01 h10 hlu1]
              | some val =>
                rcases val with ⟨id', s', e', bw'⟩
                obtain ⟨_, hsg', hv', hp', _⟩ :=
                  (sgStore_lookupSgUnwritten_some_iff hd.hinv _ id' s' e' bw').mp hlu1
                have hbw'_neW : bw' ≠ B_w := hp' ▸ hBw_nsg1 id' e' s' _ hsg' hv'
                rw [chainRead_ge_sg st2 hfull2 hge1 h01 h10 ((hlu2_eq _).trans hlu1),
                  chainRead_ge_sg st1 hfull1 hge1 h01 h10 hlu1]
                refine hmem2_other _ ?_
                by_cases hr : i % dynBlockLayout.b < dynBlockLayout.userInWritten
                · rw [chainedDataAddr_div_lt _ _ _ hr]; exact hbw'_neW
                · rw [chainedDataAddr_div_ge _ _ _ (by omega) (Nat.mod_lt _ (by decide))]; omega
    have hpot2 : dynBlockPot w st2 + 40 ≤ dynBlockPot w st := by
      have : dynBlockPot w st2 = dynBlockPot w st1 := rfl
      omega
    refine ⟨st2, fun fuel => by rw [hstep_eq fuel]; simp only [hcond, ↓reduceIte],
      hinv2, hd.hN.trans hN, hd.ht, hd.hinit, by rw [hd.hbb, hd.ht, hbb], hd.hbe.trans hbe,
      hd.hbv01, fun k hk => by rw [hd.hbv01, hd.hbv10]; exact hbvz k (by rw [← hd.ht]; exact hk),
      hbv10_wf2, hread2, hd.htot, hpot2⟩

/-- Full specification of `drainAllSg N_new true fuel st` (Shrink Case 5B: Mode `chain` → Mode
`bitvec` on an aligned window `[threshold, N_new)`). -/
theorem drainAllSg_toBv10_spec {w maxBu : ℕ} {mb : DynBlockModel} {N_new fuel : ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu none 0)
    (hinit_bd : st.initVal < 2 ^ w) (hN : st.numBlocks = N_new)
    (hbb : st.bvBase = st.threshold) (hbe : st.bvEnd = N_new)
    (hbvz : ∀ k, N_new - st.threshold ≤ k → st.bv01.testBit k = false ∧ st.bv10.testBit k = false)
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < N_new → st.bv10.testBit (B_u - st.threshold) = true →
        st.bv01.testBit (B_u - st.threshold) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < N_new → st.bv10.testBit (B₁ - st.threshold) = true →
        st.threshold ≤ B₂ → B₂ < N_new → st.bv10.testBit (B₂ - st.threshold) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (hread : ∀ i < N_new * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i)
    (hfuel : sgTotalChains st ≤ fuel) :
    let r := drainAllSg N_new true fuel st
    (∀ a, r.1.mem a < 2 ^ w) ∧ r.1.fullInit = false ∧ r.1.numBlocks = N_new ∧
    r.1.threshold = st.threshold ∧ r.1.initVal = st.initVal ∧
    r.1.bvBase = r.1.threshold ∧ r.1.bvEnd = N_new ∧ r.1.bv01 = st.bv01 ∧
    (∀ k, N_new - r.1.threshold ≤ k → r.1.bv01.testBit k = false ∧ r.1.bv10.testBit k = false) ∧
    ((∀ B_u, r.1.threshold ≤ B_u → B_u < N_new → r.1.bv10.testBit (B_u - r.1.threshold) = true →
        r.1.bv01.testBit (B_u - r.1.threshold) = false ∧
        let B_w := r.1.mem (dynBlockLayout.ptrAddr B_u)
        B_w < r.1.threshold ∧ r.1.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, r.1.threshold ≤ B₁ → B₁ < N_new → r.1.bv10.testBit (B₁ - r.1.threshold) = true →
        r.1.threshold ≤ B₂ → B₂ < N_new → r.1.bv10.testBit (B₂ - r.1.threshold) = true →
        r.1.mem (dynBlockLayout.ptrAddr B₁) = r.1.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)) ∧
    (∀ id, r.1.sgMap id = none) ∧
    (∀ i < N_new * dynBlockLayout.b, (dynBlockRead r.1 i).1 = mb.val i) ∧
    40 * r.2 + 40 * activeBv10Count r.1 ≤ dynBlockPot w st := by
  induction fuel generalizing st with
  | zero =>
    have hz : sgTotalChains st = 0 := by omega
    obtain ⟨hsg0, _, _, _⟩ := sgStore_empty_of_chains_zero h hz
    rw [drainAllSg_zero]
    refine ⟨h.hmem_bd, h.hfull, hN, rfl, rfl, hbb, hbe, rfl, hbvz, hbv10_wf, hsg0, hread, ?_⟩
    dsimp only; simp only [dynBlockPot_eq]; omega
  | succ fuel ih =>
    by_cases hz : sgTotalChains st = 0
    · obtain ⟨hsg0, hvs0, hcf0, hlat0⟩ := sgStore_empty_of_chains_zero h hz
      have hfv : firstNonEmptyVer st.verSgs 0 st.vCur = none := by
        cases hf : firstNonEmptyVer st.verSgs 0 st.vCur with
        | none => rfl
        | some v =>
          exact absurd (hvs0 v) (firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hf).2.2.1
      have hbody : drainAllSg N_new true (fuel + 1) st = (st, 0) := by
        rw [drainAllSg_succ]
        simp [hfv, hcf0, hlat0]
      rw [hbody]
      refine ⟨h.hmem_bd, h.hfull, hN, rfl, rfl, hbb, hbe, rfl, hbvz, hbv10_wf, hsg0, hread, ?_⟩
      dsimp only; simp only [dynBlockPot_eq]; omega
    · obtain ⟨st2, hstep, hinv2, hN2, ht2, hi2, hbb2, hbe2, h01_2, hbvz2, hwf2, hread2, htot2,
        hpot2⟩ := drainAllSg_toBv10_step h hinit_bd hN hbb hbe hbvz hbv10_wf hread (by omega)
      rw [hstep fuel]
      have hrec := ih hinv2 (by rw [hi2]; exact hinit_bd) hN2 hbb2 hbe2 hbvz2 hwf2 hread2 (by omega)
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1.trans ht2, hrec.2.2.2.2.1.trans hi2,
        hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1.trans h01_2,
        hrec.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.2.2.2.2.2.1, by dsimp only; omega⟩

end Papers.arxiv_1803_09675
