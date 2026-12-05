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

public import Papers.arxiv_1803_09675.DynamicBlockSgOps
import Mathlib.Tactic.Linarith

/-!
# Current-Version Subgroup Deletion (`latestSg` and `curFull`)

This module defines `DeleteFromSgPost`, proves the shared bijection, `hwf`, and potential helpers
for `deleteFromSg`, and proves the current-version branches (`latestSg`, `curFull` promote, and
`curFull` borrow from `latestSg`).

## Main definitions

* `DeleteFromSgPost`: bundled post-condition of `deleteFromSg st sgId s`.

## Main results

* `deleteFromSg_mk_lookup_facts`: lookup preservation from forward/backward chain bijection.
* `deleteFromSg_mk_hwf`: `SgStoreInv.hwf` preservation after deletion / single-chain relocation.
* `deleteFromSg_pot_le`: `dynBlockPot` drop bound (`120` for current version, `80` for old).
* `deleteFromSg_branch_latest`: specification when `st.latestSg = some sgId`.
* `deleteFromSg_branch_curFull`: specification when `sgId ∈ st.curFull`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: `DeleteFromSgPost` and Shared Bijection Helpers -/

/-- Bundled post-condition of `deleteFromSg st sgId s`. -/
structure DeleteFromSgPost (w maxBu : ℕ) (extra : Option ℕ) (extraVer : ℕ)
    (st : DynBlockState w) (sgId : ℕ) (e : SubgroupEntry w) (s : Fin w) (B_u : ℕ)
    (st' : DynBlockState w) : Prop where
  hinv : SgStoreInv w st' maxBu extra extraVer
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
  hptr : ∀ B', st'.mem (dynBlockLayout.ptrAddr B') = st.mem (dynBlockLayout.ptrAddr B')
  hch : ∀ B₁ B₂ r, B₁ ≠ B₂ → r < dynBlockLayout.b →
    st'.mem (dynBlockLayout.chainedDataAddr B₁ B₂ r) =
      st.mem (dynBlockLayout.chainedDataAddr B₁ B₂ r)
  hmem_diff : ∀ a, st'.mem a ≠ st.mem a →
    ∃ lBw < st.threshold, lBw ≠ e.partner s ∧ (lookupSgWritten st lBw).isSome ∧
      (lookupSgWritten st' lBw).isSome ∧ a / dynBlockLayout.b = lBw
  hlw_Bw : lookupSgWritten st' (e.partner s) = none
  hlw_other : ∀ B', B' ≠ e.partner s →
    ((lookupSgWritten st' B').isSome ↔ (lookupSgWritten st B').isSome) ∧
    (∀ id1 s1 e1 bu1, lookupSgWritten st B' = some (id1, s1, e1, bu1) →
      ∃ id2 s2 e2, lookupSgWritten st' B' = some (id2, s2, e2, bu1) ∧ e2.ver = e1.ver)
  hlu_other : ∀ Bu', Bu' ≠ B_u →
    (∀ id1 s1 e1 bw1, lookupSgUnwritten st Bu' = some (id1, s1, e1, bw1) →
      ∃ id2 s2 e2, lookupSgUnwritten st' Bu' = some (id2, s2, e2, bw1) ∧ e2.ver = e1.ver) ∧
    (lookupSgUnwritten st Bu' = none → lookupSgUnwritten st' Bu' = none)
  hlu_Bu_live : isChainLive st e.ver B_u = true → lookupSgUnwritten st' B_u = none
  hlu_Bu_dead : isChainLive st e.ver B_u = false →
    (∀ id1 s1 e1 bw1, lookupSgUnwritten st B_u = some (id1, s1, e1, bw1) →
      ∃ id2 s2 e2, lookupSgUnwritten st' B_u = some (id2, s2, e2, bw1) ∧ e2.ver = e1.ver) ∧
    (lookupSgUnwritten st B_u = none → lookupSgUnwritten st' B_u = none)
  htot : sgTotalChains st' + 1 = sgTotalChains st
  hmiss : sgMissingSlots st' ≤ sgMissingSlots st + (if e.ver < st.vCur then 1 else 0)
  hgold : sgGoldNum st' + e.ver = sgGoldNum st
  hod_le : oldDrainQ st' ≤ oldDrainQ st
  hod_dec : e.ver < st.vCur → firstNonEmptyVer st.verSgs 0 st.vCur = some e.ver →
    (st.verSgs e.ver).head? = some sgId → oldDrainQ st' + 1 ≤ oldDrainQ st
  hcur_branch : e.ver = st.vCur →
    curChains st' + 1 = curChains st ∧ oldChains st' = oldChains st ∧ oldDrainQ st' = oldDrainQ st
  hold_branch : e.ver < st.vCur →
    oldChains st' + 1 = oldChains st ∧ curChains st' = curChains st ∧
    st'.latestSg = st.latestSg ∧ st'.curFull = st.curFull ∧
    (∀ id, id ≠ sgId → st'.sgMap id = st.sgMap id) ∧
    (∀ u, u ≠ e.ver → st'.verSgs u = st.verSgs u) ∧
    (if e.idx.size = 1 then
        st'.sgMap sgId = none ∧ st'.verSgs e.ver = listEraseOne sgId (st.verSgs e.ver)
      else
        st'.sgMap sgId = some (e.deleteChain s) ∧ st'.verSgs e.ver = st.verSgs e.ver)
  hbv01_cnt : activeBv01Count st' = activeBv01Count st
  hbv10_cnt : activeBv10Count st' = activeBv10Count st
  hfree : dynFreeBlocks st' = dynFreeBlocks st
  hpot : dynBlockPot w st' + (if e.ver = st.vCur then 120 else 80) ≤ dynBlockPot w st

/-- Shared derivation of all five lookup fields from a forward/backward chain correspondence
between `st` (minus `(sgId, s)`) and `st'`. -/
theorem deleteFromSg_mk_lookup_facts {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st st' : DynBlockState w} {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (h : SgStoreInv w st maxBu extra extraVer) (h' : SgStoreInv w st' maxBu extra extraVer)
    (hsg : st.sgMap sgId = some e) (hval : e.idx.vals s = some B_u)
    (hN : st'.numBlocks = st.numBlocks) (hvd : st'.verDict = st.verDict) (hvc : st'.vCur = st.vCur)
    (hfwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
      ¬(id0 = sgId ∧ s0 = s) →
      ∃ id1 e1 s1, st'.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
        e1.ver = e0.ver ∧ e1.partner s1 = e0.partner s0)
    (hbwd : ∀ id1 e1 (s1 : Fin w) bu1, st'.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
      ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
        ¬(id0 = sgId ∧ s0 = s) ∧ e1.ver = e0.ver ∧ e1.partner s1 = e0.partner s0) :
    lookupSgWritten st' (e.partner s) = none ∧
    (∀ B', B' ≠ e.partner s →
      ((lookupSgWritten st' B').isSome ↔ (lookupSgWritten st B').isSome) ∧
      (∀ id1 s1 e1 bu1, lookupSgWritten st B' = some (id1, s1, e1, bu1) →
        ∃ id2 s2 e2, lookupSgWritten st' B' = some (id2, s2, e2, bu1) ∧ e2.ver = e1.ver)) ∧
    (∀ Bu', Bu' ≠ B_u →
      (∀ id1 s1 e1 bw1, lookupSgUnwritten st Bu' = some (id1, s1, e1, bw1) →
        ∃ id2 s2 e2, lookupSgUnwritten st' Bu' = some (id2, s2, e2, bw1) ∧ e2.ver = e1.ver) ∧
      (lookupSgUnwritten st Bu' = none → lookupSgUnwritten st' Bu' = none)) ∧
    (isChainLive st e.ver B_u = true → lookupSgUnwritten st' B_u = none) ∧
    (isChainLive st e.ver B_u = false →
      (∀ id1 s1 e1 bw1, lookupSgUnwritten st B_u = some (id1, s1, e1, bw1) →
        ∃ id2 s2 e2, lookupSgUnwritten st' B_u = some (id2, s2, e2, bw1) ∧ e2.ver = e1.ver) ∧
      (lookupSgUnwritten st B_u = none → lookupSgUnwritten st' B_u = none)) := by
  have hlive_eq : ∀ ver blk, isChainLive st' ver blk = isChainLive st ver blk := fun ver blk => by
    simp only [isChainLive_eq]; rw [hvc, hvd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (sgStore_lookupSgWritten_none_iff h' (e.partner s)).mpr
      fun id1 e1 s1 bu1 hsg1 hv1 hp1 => ?_
    obtain ⟨id0, e0, s0, hsg0, hv0, hne0, _, hp0⟩ := hbwd id1 e1 s1 bu1 hsg1 hv1
    rw [hp0] at hp1
    exact hne0 ((h.hwf sgId e s B_u hsg hval).2.2.2.2.1 id0 e0 s0 bu1 hsg0 hv0 hp1)
  · intro B' hB'
    have hmap : ∀ id1 s1 e1 bu1, lookupSgWritten st B' = some (id1, s1, e1, bu1) →
        ∃ id2 s2 e2, lookupSgWritten st' B' = some (id2, s2, e2, bu1) ∧ e2.ver = e1.ver := by
      intro id1 s1 e1 bu1 hlw
      obtain ⟨hsg1, hv1, hp1⟩ := (sgStore_lookupSgWritten_some_iff h B' id1 s1 e1 bu1).mp hlw
      have hne : ¬(id1 = sgId ∧ s1 = s) := by
        rintro ⟨rfl, rfl⟩; rw [hsg] at hsg1; cases hsg1; exact hB' hp1.symm
      obtain ⟨id2, e2, s2, hsg2, hv2, hev2, hp2⟩ := hfwd id1 e1 s1 bu1 hsg1 hv1 hne
      exact ⟨id2, s2, e2, (sgStore_lookupSgWritten_some_iff h' B' id2 s2 e2 bu1).mpr
        ⟨hsg2, hv2, hp2.trans hp1⟩, hev2⟩
    refine ⟨⟨fun hs' => ?_, fun hs => ?_⟩, hmap⟩
    · cases hlw' : lookupSgWritten st' B' with
      | none => rw [hlw'] at hs'; simp at hs'
      | some val =>
        rcases val with ⟨id1, s1, e1, bu1⟩
        obtain ⟨hsg1, hv1, hp1⟩ := (sgStore_lookupSgWritten_some_iff h' B' id1 s1 e1 bu1).mp hlw'
        obtain ⟨id0, e0, s0, hsg0, hv0, _, _, hp0⟩ := hbwd id1 e1 s1 bu1 hsg1 hv1
        rw [(sgStore_lookupSgWritten_some_iff h B' id0 s0 e0 bu1).mpr
          ⟨hsg0, hv0, hp0.symm.trans hp1⟩]
        rfl
    · cases hlw : lookupSgWritten st B' with
      | none => rw [hlw] at hs; simp at hs
      | some val =>
        rcases val with ⟨id1, s1, e1, bu1⟩
        obtain ⟨id2, s2, e2, hlw', _⟩ := hmap id1 s1 e1 bu1 hlw
        rw [hlw']; rfl
  · intro Bu' hBu'
    constructor
    · intro id1 s1 e1 bw1 hlu
      obtain ⟨hBuN, hsg1, hv1, hp1, hl1⟩ :=
        (sgStore_lookupSgUnwritten_some_iff h Bu' id1 s1 e1 bw1).mp hlu
      have hne : ¬(id1 = sgId ∧ s1 = s) := by
        rintro ⟨rfl, rfl⟩; rw [hsg] at hsg1; cases hsg1; rw [hval] at hv1; cases hv1; exact hBu' rfl
      obtain ⟨id2, e2, s2, hsg2, hv2, hev2, hp2⟩ := hfwd id1 e1 s1 Bu' hsg1 hv1 hne
      exact ⟨id2, s2, e2, (sgStore_lookupSgUnwritten_some_iff h' Bu' id2 s2 e2 bw1).mpr
        ⟨by rw [hN]; exact hBuN, hsg2, hv2, hp2.trans hp1, by rw [hlive_eq, hev2]; exact hl1⟩,
        hev2⟩
    · intro hnone
      cases hlu' : lookupSgUnwritten st' Bu' with
      | none => rfl
      | some val =>
        rcases val with ⟨id1, s1, e1, bw1⟩
        obtain ⟨hBuN, hsg1, hv1, hp1, hl1⟩ :=
          (sgStore_lookupSgUnwritten_some_iff h' Bu' id1 s1 e1 bw1).mp hlu'
        obtain ⟨id0, e0, s0, hsg0, hv0, _, hev0, hp0⟩ := hbwd id1 e1 s1 Bu' hsg1 hv1
        rw [hlive_eq, hev0] at hl1
        have hsome := (sgStore_lookupSgUnwritten_some_iff h Bu' id0 s0 e0 bw1).mpr
          ⟨by rw [← hN]; exact hBuN, hsg0, hv0, hp0.symm.trans hp1, hl1⟩
        rw [hnone] at hsome; simp at hsome
  · intro hlive
    cases hlu' : lookupSgUnwritten st' B_u with
    | none => rfl
    | some val =>
      rcases val with ⟨id1, s1, e1, bw1⟩
      obtain ⟨_, hsg1, hv1, _, hl1⟩ :=
        (sgStore_lookupSgUnwritten_some_iff h' B_u id1 s1 e1 bw1).mp hlu'
      obtain ⟨id0, e0, s0, hsg0, hv0, hne0, hev0, _⟩ := hbwd id1 e1 s1 B_u hsg1 hv1
      rw [hlive_eq, hev0] at hl1
      exact absurd ((h.hwf sgId e s B_u hsg hval).2.2.2.2.2 hlive |>.2.2.2.2.2
        id0 e0 s0 hsg0 hv0 hl1) hne0
  · intro hdead
    constructor
    · intro id1 s1 e1 bw1 hlu
      obtain ⟨hBuN, hsg1, hv1, hp1, hl1⟩ :=
        (sgStore_lookupSgUnwritten_some_iff h B_u id1 s1 e1 bw1).mp hlu
      have hne : ¬(id1 = sgId ∧ s1 = s) := by
        rintro ⟨rfl, rfl⟩; rw [hsg] at hsg1; cases hsg1; rw [hdead] at hl1; simp at hl1
      obtain ⟨id2, e2, s2, hsg2, hv2, hev2, hp2⟩ := hfwd id1 e1 s1 B_u hsg1 hv1 hne
      exact ⟨id2, s2, e2, (sgStore_lookupSgUnwritten_some_iff h' B_u id2 s2 e2 bw1).mpr
        ⟨by rw [hN]; exact hBuN, hsg2, hv2, hp2.trans hp1, by rw [hlive_eq, hev2]; exact hl1⟩,
        hev2⟩
    · intro hnone
      cases hlu' : lookupSgUnwritten st' B_u with
      | none => rfl
      | some val =>
        rcases val with ⟨id1, s1, e1, bw1⟩
        obtain ⟨hBuN, hsg1, hv1, hp1, hl1⟩ :=
          (sgStore_lookupSgUnwritten_some_iff h' B_u id1 s1 e1 bw1).mp hlu'
        obtain ⟨id0, e0, s0, hsg0, hv0, _, hev0, hp0⟩ := hbwd id1 e1 s1 B_u hsg1 hv1
        rw [hlive_eq, hev0] at hl1
        have hsome := (sgStore_lookupSgUnwritten_some_iff h B_u id0 s0 e0 bw1).mpr
          ⟨by rw [← hN]; exact hBuN, hsg0, hv0, hp0.symm.trans hp1, hl1⟩
        rw [hnone] at hsome; simp at hsome

/-- Shared proof of `SgStoreInv.hwf` after a deletion (with optional single-chain relocation). -/
theorem deleteFromSg_mk_hwf {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st st' : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer)
    (ht : st'.threshold = st.threshold) (hbb : st'.bvBase = st.bvBase) (hbe : st'.bvEnd = st.bvEnd)
    (hbv01 : st'.bv01 = st.bv01) (hbv10 : st'.bv10 = st.bv10)
    (hvd : st'.verDict = st.verDict) (hvc : st'.vCur = st.vCur)
    (hptr : ∀ B', st'.mem (dynBlockLayout.ptrAddr B') = st.mem (dynBlockLayout.ptrAddr B'))
    (hmap : ∀ id1 e1 (s1 : Fin w) bu1, st'.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
      st'.mem (dynSgIdAddr (e1.partner s1)) = id1 ∧
      st'.mem (dynSlotAddr (e1.partner s1)) = s1.val ∧
      ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
        e1.ver = e0.ver ∧ e1.partner s1 = e0.partner s0) :
    ∀ sgId' e' (s' : Fin w) B_u', st'.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
      let B_w := e'.partner s'
      B_w < st'.threshold ∧
      st'.mem (dynSgIdAddr B_w) = sgId' ∧
      st'.mem (dynSlotAddr B_w) = s'.val ∧
      (∀ B_u2, st'.threshold ≤ B_u2 → B_u2 < st'.bvEnd →
        st'.bv10.testBit (B_u2 - st'.bvBase) = true →
        st'.mem (dynBlockLayout.ptrAddr B_u2) ≠ B_w) ∧
      (∀ sgId2 e2 (s2 : Fin w) B_u2, st'.sgMap sgId2 = some e2 → e2.idx.vals s2 = some B_u2 →
        e2.partner s2 = B_w → sgId2 = sgId' ∧ s2 = s') ∧
      (isChainLive st' e'.ver B_u' = true →
        st'.threshold ≤ B_u' ∧ B_u' < maxBu ∧
        st'.mem (dynBlockLayout.ptrAddr B_w) = B_u' ∧
        st'.mem (dynBlockLayout.ptrAddr B_u') = B_w ∧
        (st'.bvBase ≤ B_u' → B_u' < st'.bvEnd →
          st'.bv01.testBit (B_u' - st'.bvBase) = false ∧
          st'.bv10.testBit (B_u' - st'.bvBase) = false) ∧
        (∀ sgId2 e2 (s2 : Fin w), st'.sgMap sgId2 = some e2 → e2.idx.vals s2 = some B_u' →
          isChainLive st' e2.ver B_u' = true → sgId2 = sgId' ∧ s2 = s')) := by
  intro sgId' e' s' B_u' hsg' hv'
  obtain ⟨hsgAddr, hslAddr, id0, e0, s0, hsg0, hv0, hev0, hp0⟩ := hmap sgId' e' s' B_u' hsg' hv'
  have hw0 := h.hwf id0 e0 s0 B_u' hsg0 hv0
  have hlive_eq : ∀ ver blk, isChainLive st' ver blk = isChainLive st ver blk := fun ver blk => by
    simp only [isChainLive_eq]; rw [hvc, hvd]
  have huniq_part : ∀ sgId2 e2 (s2 : Fin w) B_u2, st'.sgMap sgId2 = some e2 →
      e2.idx.vals s2 = some B_u2 → e2.partner s2 = e'.partner s' → sgId2 = sgId' ∧ s2 = s' := by
    intro sgId2 e2 s2 B_u2 hsg2 hv2 hp2
    obtain ⟨hsgA2, hslA2, _⟩ := hmap sgId2 e2 s2 B_u2 hsg2 hv2
    rw [hp2] at hsgA2 hslA2
    exact ⟨hsgA2.symm.trans hsgAddr, Fin.ext (hslA2.symm.trans hslAddr)⟩
  rw [ht, hbb, hbe, hbv01, hbv10, hlive_eq]
  refine ⟨by rw [hp0]; exact hw0.1, hsgAddr, hslAddr, fun B_u2 h1 h2 h3 => ?_, huniq_part,
    fun hlive => ?_⟩
  · rw [hptr, hp0]; exact hw0.2.2.2.1 B_u2 h1 h2 h3
  · rw [hev0] at hlive
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hlive
    refine ⟨h1, h2, by rw [hptr, hp0]; exact h3, by rw [hptr, hp0]; exact h4, h5,
      fun sgId2 e2 s2 hsg2 hv2 hl2 => ?_⟩
    rw [hlive_eq] at hl2
    obtain ⟨_, _, id02, e02, s02, hsg02, hv02, hev02, hp02⟩ := hmap sgId2 e2 s2 B_u' hsg2 hv2
    rw [hev02] at hl2
    obtain ⟨rfl, rfl⟩ := h6 id02 e02 s02 hsg02 hv02 hl2
    rw [hsg0] at hsg02; cases hsg02
    exact huniq_part sgId2 e2 s2 B_u' hsg2 hv2 (hp02.trans hp0.symm)

/-- Potential drop lemma for a single deletion from `S`. -/
theorem deleteFromSg_pot_le {w : ℕ} {st st' : DynBlockState w} {k : ℕ}
    (htot : sgTotalChains st' + 1 = sgTotalChains st)
    (hbv10 : activeBv10Count st' = activeBv10Count st)
    (hmiss : sgMissingSlots st' ≤ sgMissingSlots st + k)
    (hvc : st'.vCur = st.vCur)
    (hgold : sgGoldNum st' ≤ sgGoldNum st)
    (hvd : st'.verDict = st.verDict) (hk : k ≤ 1) :
    dynBlockPot w st' + (if k = 0 then 120 else 80) ≤ dynBlockPot w st := by
  simp only [dynBlockPot_eq]
  rw [hbv10, hvc, hvd]
  have hgdiv : (6 * sgGoldNum st') / w ≤ (6 * sgGoldNum st) / w :=
    Nat.div_le_div_right (by omega)
  split_ifs <;> omega

/-! ## Section 2: Branch 1 (`st.latestSg = some sgId`) -/

/-- Specification of `deleteFromSg` when `sgId` is `st.latestSg`. -/
theorem deleteFromSg_branch_latest {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (hmem_act : sgId ∈ allActiveSgIds st) (hsg : st.sgMap sgId = some e)
    (hval : e.idx.vals s = some B_u) (hlat : st.latestSg = some sgId) :
    DeleteFromSgPost w maxBu extra extraVer st sgId e s B_u (deleteFromSg st sgId s) := by
  obtain ⟨he_inv, he_pos, _, _⟩ := sgStore_entry_info h hsg
  have hs_some : (e.idx.vals s).isSome = true := by simp [hval]
  obtain ⟨he1_inv, he1_ver, he1_sz, he1_vals, he1_part⟩ :=
    SubgroupEntry.deleteChain_spec he_inv hs_some
  obtain ⟨e', he', _, hev, _, he_lt_w⟩ := h.hlatest sgId hlat
  rw [hsg] at he'; cases he'
  have hsg_not_extra : sgId ∉ extra.toList := fun hex =>
    (List.nodup_append.mp h.hnd_all).2.2 sgId hmem_act sgId hex rfl
  have hex_ne_sg : ∀ did, extra = some did → did ≠ sgId := fun did heq hds => by
    subst hds; exact hsg_not_extra (by rw [heq]; simp)
  have hact_nd : (allActiveSgIds st).Nodup := (List.nodup_append.mp h.hnd_all).1
  have hsg_lt_next : sgId < st.nextSgId :=
    h.hact_lt sgId (List.mem_append.mpr (Or.inl hmem_act))
  have hsg_not_free : sgId ∉ st.freeSgIds := fun hf =>
    (h.hfree_disj sgId hf).1 (List.mem_append.mpr (Or.inl hmem_act))
  have hnot_flat : sgId ∉ (List.range st.vCur).flatMap st.verSgs ++ st.curFull := by
    intro hmf
    have hnd := hact_nd; simp only [allActiveSgIds_eq] at hnd; rw [hlat] at hnd
    exact (List.nodup_append.mp hnd).2.2 sgId hmf sgId (by simp) rfl
  have hnot_old : ∀ v < st.vCur, sgId ∉ st.verSgs v := fun v hv hvs =>
    hnot_flat (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hvs⟩)))
  have hnot_cf : sgId ∉ st.curFull := fun hcf => hnot_flat (List.mem_append.mpr (Or.inr hcf))
  set e1 := e.deleteChain s
  set verCnt1 := Function.update st.verChainCnt e.ver (st.verChainCnt e.ver - 1)
  set st' : DynBlockState w :=
    if e1.idx.size = 0 then
      { st with
          sgMap := Function.update st.sgMap sgId none,
          freeSgIds := sgId :: st.freeSgIds,
          latestSg := none, verChainCnt := verCnt1 }
    else
      { st with
          sgMap := Function.update st.sgMap sgId (some e1),
          verChainCnt := verCnt1 }
  have hst_eq : deleteFromSg st sgId s = st' := by
    simp only [deleteFromSg_eq]; rw [hsg]; dsimp only
    rw [ite_eq_right_iff.mpr (fun hf => by simp [hs_some] at hf),
      ite_eq_left_iff.mpr (fun hn => absurd hlat hn)]
  rw [hst_eq]
  have hproj :
      st'.mem = st.mem ∧ st'.fullInit = st.fullInit ∧ st'.numBlocks = st.numBlocks ∧
      st'.threshold = st.threshold ∧ st'.initVal = st.initVal ∧ st'.useChain = st.useChain ∧
      st'.bvBase = st.bvBase ∧ st'.bvEnd = st.bvEnd ∧ st'.bv01 = st.bv01 ∧
      st'.bv10 = st.bv10 ∧ st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧
      st'.nextSgId = st.nextSgId ∧ st'.curFull = st.curFull ∧ st'.verSgs = st.verSgs ∧
      st'.verChainCnt = verCnt1 := by
    dsimp only [st']; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsg_other : ∀ id, id ≠ sgId → st'.sgMap id = st.sgMap id := fun id hne => by
    dsimp only [st']; split_ifs <;> exact Function.update_of_ne hne _ _
  have hsg_self : st'.sgMap sgId = if e1.idx.size = 0 then none else some e1 := by
    dsimp only [st']; split_ifs <;> simp
  have hold_list : ∀ v < st.vCur,
      sgListChains st'.sgMap (st.verSgs v) = sgListChains st.sgMap (st.verSgs v) ∧
      sgListMissing st'.sgMap (st.verSgs v) = sgListMissing st.sgMap (st.verSgs v) := fun v hv =>
    have hc : ∀ id ∈ st.verSgs v, st'.sgMap id = st.sgMap id :=
      fun id hid => hsg_other id (fun heq => hnot_old v hv (by rw [← heq]; exact hid))
    ⟨sgListChains_congr hc, sgListMissing_congr hc⟩
  have hcf_list : sgListChains st'.sgMap st.curFull = sgListChains st.sgMap st.curFull ∧
      sgListMissing st'.sgMap st.curFull = sgListMissing st.sgMap st.curFull :=
    have hc : ∀ id ∈ st.curFull, st'.sgMap id = st.sgMap id :=
      fun id hid => hsg_other id (fun heq => hnot_cf (by rw [← heq]; exact hid))
    ⟨sgListChains_congr hc, sgListMissing_congr hc⟩
  have hold_ch : oldChains st' = oldChains st := by
    simp only [oldChains_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact Finset.sum_congr rfl fun v hv => (hold_list v (Finset.mem_range.mp hv)).1
  have hcur_ch : curChains st' + 1 = curChains st := by
    simp only [curChains_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcf_list.1]
    by_cases hz : e1.idx.size = 0
    · simp only [st', hz, ↓reduceIte, hlat, hsg]; omega
    · simp only [st', hz, ↓reduceIte, hlat, hsg, Function.update_self]; omega
  have hmiss : sgMissingSlots st' = sgMissingSlots st := by
    simp only [sgMissingSlots_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcf_list.2]
    congr 1
    exact Finset.sum_congr rfl fun v hv => (hold_list v (Finset.mem_range.mp hv)).2
  have hgold : sgGoldNum st' + e.ver = sgGoldNum st := by
    simp only [sgGoldNum_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hev]
    have hs : (Finset.range st.vCur).sum (fun v => v * sgListChains st'.sgMap (st.verSgs v)) =
        (Finset.range st.vCur).sum (fun v => v * sgListChains st.sgMap (st.verSgs v)) :=
      Finset.sum_congr rfl fun v hv => by rw [(hold_list v (Finset.mem_range.mp hv)).1]
    rw [hs]
    have hmul : st.vCur * curChains st = st.vCur * curChains st' + st.vCur := by
      rw [← hcur_ch, Nat.mul_add, Nat.mul_one]
    omega
  have hod : oldDrainQ st' = oldDrainQ st := by
    have hsub : oldSubgroups st' = oldSubgroups st :=
      oldSubgroups_congr hproj.2.2.2.2.2.2.2.2.2.2.2.1
        (fun v _ => congrFun hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v)
    simp only [oldDrainQ_eq, hsub, headOldSize_eq]
    rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
    | none => rfl
    | some v =>
      dsimp only
      obtain ⟨_, hv, _, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
      cases hvl : st.verSgs v with
      | nil => rfl
      | cons hd _ =>
        dsimp only
        rw [hsg_other hd (fun heq => hnot_old v (by omega) (by rw [hvl, heq]; simp))]
  have hex_ch : extraSgChains st'.sgMap extra = extraSgChains st.sgMap extra := by
    simp only [extraSgChains_eq]
    cases hxo : extra with
    | none => rfl
    | some did => dsimp only; rw [hsg_other did (hex_ne_sg did hxo)]
  have hmap_bwd : ∀ id1 e1' (s1 : Fin w) bu1, st'.sgMap id1 = some e1' →
      e1'.idx.vals s1 = some bu1 →
      st'.mem (dynSgIdAddr (e1'.partner s1)) = id1 ∧
      st'.mem (dynSlotAddr (e1'.partner s1)) = s1.val ∧
      ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
        ¬(id0 = sgId ∧ s0 = s) ∧ e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
    intro id1 e1' s1 bu1 hsg1 hv1
    rw [hproj.1]
    by_cases hid : id1 = sgId
    · subst hid
      rw [hsg_self] at hsg1
      by_cases hz : e1.idx.size = 0
      · simp only [hz, ↓reduceIte] at hsg1; simp at hsg1
      · simp only [hz, ↓reduceIte] at hsg1; cases hsg1
        rw [he1_vals] at hv1
        have hns : s1 ≠ s := fun heq => by subst heq; simp at hv1
        rw [Function.update_of_ne hns] at hv1
        have hw0 := h.hwf id1 e s1 bu1 hsg hv1
        rw [he1_part]
        exact ⟨hw0.2.1, hw0.2.2.1, id1, e, s1, hsg, hv1, fun p => hns p.2, he1_ver, rfl⟩
    · rw [hsg_other id1 hid] at hsg1
      have hw0 := h.hwf id1 e1' s1 bu1 hsg1 hv1
      exact ⟨hw0.2.1, hw0.2.2.1, id1, e1', s1, hsg1, hv1, fun p => hid p.1, rfl, rfl⟩
  have hmap_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
      ¬(id0 = sgId ∧ s0 = s) →
      ∃ id1 e1' s1, st'.sgMap id1 = some e1' ∧ e1'.idx.vals s1 = some bu0 ∧
        e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
    intro id0 e0 s0 bu0 hsg0 hv0 hne
    by_cases hid : id0 = sgId
    · subst hid; rw [hsg] at hsg0; cases hsg0
      have hns : s0 ≠ s := fun hss => hne ⟨rfl, hss⟩
      have hv1 : e1.idx.vals s0 = some bu0 := by rw [he1_vals, Function.update_of_ne hns]; exact hv0
      have hpos1 : 0 < e1.idx.size := by
        rw [DynamicSubgroup.size_eq_card he1_inv.1]
        exact Finset.card_pos.mpr ⟨s0, by simp [hv1]⟩
      exact ⟨id0, e1, s0, by rw [hsg_self]; simp [show e1.idx.size ≠ 0 by omega],
        hv1, he1_ver, by rw [he1_part]⟩
    · exact ⟨id0, e0, s0, by rw [hsg_other id0 hid]; exact hsg0, hv0, rfl, rfl⟩
  have hinv' : SgStoreInv w st' maxBu extra extraVer :=
    { huc := hproj.2.2.2.2.2.1.trans h.huc, hfull := hproj.2.1.trans h.hfull,
      ht_le := by rw [hproj.2.2.2.1]; exact h.ht_le, hw13 := h.hw13, hmax_bd := h.hmax_bd,
      hmem_bd := by rw [hproj.1]; exact h.hmem_bd,
      hbv_base := by rw [hproj.2.2.2.2.2.2.1, hproj.2.2.2.1]; exact h.hbv_base,
      hbv_end := by rw [hproj.2.2.2.2.2.2.2.1, hproj.2.2.1]; exact h.hbv_end,
      hvd := by rw [hproj.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.hvd,
      hnd_all := by
        have hnd0 := h.hnd_all; simp only [allActiveSgIds_eq] at hnd0 ⊢
        by_cases hz : e1.idx.size = 0
        · simp only [st', hz, ↓reduceIte, Option.toList_none, List.append_nil]
          rw [hlat, Option.toList_some, List.append_assoc] at hnd0
          have h1 := List.nodup_append.mp hnd0
          have h2 := List.nodup_append.mp h1.2.1
          exact List.nodup_append.mpr ⟨h1.1, h2.2.1,
            fun a ha b hb => h1.2.2 a ha b (List.mem_append.mpr (Or.inr hb))⟩
        · simp only [st', hz, ↓reduceIte]; exact hnd0,
      hdom := fun id => by
        by_cases hid : id = sgId
        · subst hid
          rw [hsg_self]; by_cases hz : e1.idx.size = 0
          · simp only [st', hz, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, iff_false,
              List.mem_append, mem_allActiveSgIds_iff, not_or]
            refine ⟨?_, hsg_not_extra⟩
            simp only [not_exists, not_and]
            exact ⟨hnot_old, hnot_cf, by simp⟩
          · simp only [st', hz, ↓reduceIte, Option.isSome_some, iff_true, List.mem_append,
              mem_allActiveSgIds_iff]
            exact Or.inl (Or.inr (Or.inr hlat))
        · rw [hsg_other id hid, ← h.hdom id]
          by_cases hz : e1.idx.size = 0
          · simp only [st', hz, ↓reduceIte, List.mem_append, mem_allActiveSgIds_iff, hlat,
              Option.some.injEq, reduceCtorEq, or_false]
            refine ⟨fun hm => ?_, fun hm => ?_⟩
            · rcases hm with (h1 | h2) | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr (Or.inl h2))
              · exact Or.inr h4
            · rcases hm with (h1 | h2 | h3) | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact absurd h3.symm hid
              · exact Or.inr h4
          · simp only [st', hz, ↓reduceIte]; simp only [allActiveSgIds_eq],
      hfree_nd := by
        by_cases hz : e1.idx.size = 0
        · simp only [st', hz, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hsg_not_free, h.hfree_nd⟩
        · simp only [st', hz, ↓reduceIte]; exact h.hfree_nd,
      hfree_disj := fun id hid => by
        by_cases hz : e1.idx.size = 0
        · simp only [st', hz, ↓reduceIte, List.mem_cons] at hid ⊢
          rcases hid with rfl | hold
          · refine ⟨?_, hsg_lt_next⟩
            simp only [List.mem_append, mem_allActiveSgIds_iff, not_or, not_exists, not_and]
            exact ⟨⟨hnot_old, hnot_cf, by simp⟩, hsg_not_extra⟩
          · obtain ⟨hnact, hlt⟩ := h.hfree_disj id hold
            refine ⟨fun hm => hnact ?_, hlt⟩
            simp only [List.mem_append, mem_allActiveSgIds_iff] at hm ⊢
            rcases hm with (h1 | h2 | h3) | h4
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl h2))
            · simp at h3
            · exact Or.inr h4
        · simp only [st', hz, ↓reduceIte] at hid ⊢; exact h.hfree_disj id hid,
      hact_lt := fun id hid => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]
        refine h.hact_lt id ?_
        by_cases hz : e1.idx.size = 0
        · simp only [st', hz, ↓reduceIte, List.mem_append, mem_allActiveSgIds_iff] at hid ⊢
          rcases hid with (h1 | h2 | h3) | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inl h2))
          · simp at h3
          · exact Or.inr h4
        · simp only [st', hz, ↓reduceIte] at hid; exact hid,
      hnext_eq := by
        have hnx := h.hnext_eq; simp only [sgTotalCount_eq] at hnx ⊢
        by_cases hz : e1.idx.size = 0
        · simp only [st', hz, ↓reduceIte, hlat, Option.isSome_some, Option.isSome_none,
            Bool.false_eq_true, List.length_cons] at hnx ⊢; omega
        · simp only [st', hz, ↓reduceIte]; exact hnx,
      hnext_bd := by rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.hnext_bd,
      hver_hi := by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.hver_hi,
      hcnt_hi := fun v hv => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        dsimp only [verCnt1]; rw [hev, Function.update_of_ne (ne_of_gt hv)]; exact h.hcnt_hi v hv,
      hver_sgs := fun v hv => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          (hold_list v hv).1, hex_ch]
        dsimp only [verCnt1]; rw [hev, Function.update_of_ne (ne_of_lt hv)]
        obtain ⟨hc, hm⟩ := h.hver_sgs v hv
        refine ⟨hc, fun id hid => ?_⟩
        rw [hsg_other id (fun heq => hnot_old v hv (by rw [← heq]; exact hid))]
        exact hm id hid,
      hcur_cnt := by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        dsimp only [verCnt1]; rw [hev, Function.update_self, h.hcur_cnt]; omega,
      hcur_full := fun id hid => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1,
          hsg_other id (fun heq => hnot_cf (by rw [← heq]; exact hid))]
        exact h.hcur_full id hid,
      hlatest := fun lid hls' => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1]
        by_cases hz : e1.idx.size = 0
        · simp [st', hz] at hls'
        · simp only [st', hz, ↓reduceIte, hlat, Option.some.injEq] at hls'; subst hls'
          exact ⟨e1, by rw [hsg_self]; simp [hz], he1_inv, he1_ver.trans hev, by omega, by omega⟩,
      hextra := fun did hxo => by
        rw [hproj.2.2.2.2.2.2.2.2.2.2.2.1, hsg_other did (hex_ne_sg did hxo)]
        exact h.hextra did hxo,
      hwf := deleteFromSg_mk_hwf h hproj.2.2.2.1 hproj.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.1
        hproj.2.2.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.2.2.1 hproj.2.2.2.2.2.2.2.2.2.2.1
        hproj.2.2.2.2.2.2.2.2.2.2.2.1 (fun B' => by rw [hproj.1])
        (fun id1 e1' s1 bu1 hsg1 hv1 =>
          let ⟨ha, hb, id0, e0, s0, hsg0, hv0, _, hev0, hp0⟩ := hmap_bwd id1 e1' s1 bu1 hsg1 hv1
          ⟨ha, hb, id0, e0, s0, hsg0, hv0, hev0, hp0⟩) }
  obtain ⟨hlw_Bw, hlw_other, hlu_other, hlu_live, hlu_dead⟩ :=
    deleteFromSg_mk_lookup_facts h hinv' hsg hval hproj.2.2.1 hproj.2.2.2.2.2.2.2.2.2.2.1
      hproj.2.2.2.2.2.2.2.2.2.2.2.1 hmap_fwd
      (fun id1 e1' s1 bu1 hsg1 hv1 => (hmap_bwd id1 e1' s1 bu1 hsg1 hv1).2.2)
  have hbv01_c : activeBv01Count st' = activeBv01Count st := by
    simp only [activeBv01Count_eq]
    rw [hproj.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.1]
  have hbv10_c : activeBv10Count st' = activeBv10Count st := by
    simp only [activeBv10Count_eq]
    rw [hproj.2.2.2.1, hproj.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.1, hproj.2.2.2.2.2.2.2.2.2.1]
  have hfree_c : dynFreeBlocks st' = dynFreeBlocks st := by
    simp only [dynFreeBlocks_eq]; rw [hproj.2.2.1, hproj.2.2.2.1, hbv01_c]
  have htot : sgTotalChains st' + 1 = sgTotalChains st := by
    simp only [sgTotalChains_eq]; rw [hold_ch]; omega
  exact
    { hinv := hinv', hfull := hproj.2.1, hN := hproj.2.2.1, ht := hproj.2.2.2.1,
      hinit := hproj.2.2.2.2.1, huc := hproj.2.2.2.2.2.1, hbb := hproj.2.2.2.2.2.2.1,
      hbe := hproj.2.2.2.2.2.2.2.1, hbv01 := hproj.2.2.2.2.2.2.2.2.1,
      hbv10 := hproj.2.2.2.2.2.2.2.2.2.1, hvd := hproj.2.2.2.2.2.2.2.2.2.2.1,
      hvc := hproj.2.2.2.2.2.2.2.2.2.2.2.1,
      hptr := fun B' => by rw [hproj.1], hch := fun _ _ _ _ _ => by rw [hproj.1],
      hmem_diff := fun a ha => absurd (by rw [hproj.1]) ha,
      hlw_Bw := hlw_Bw, hlw_other := hlw_other, hlu_other := hlu_other,
      hlu_Bu_live := hlu_live, hlu_Bu_dead := hlu_dead,
      htot := htot, hmiss := by rw [hmiss]; omega, hgold := hgold,
      hod_le := le_of_eq hod, hod_dec := fun hlt => by omega,
      hcur_branch := fun _ => ⟨hcur_ch, hold_ch, hod⟩,
      hold_branch := fun hlt => by omega,
      hbv01_cnt := hbv01_c, hbv10_cnt := hbv10_c, hfree := hfree_c,
      hpot := by
        have hp := deleteFromSg_pot_le (k := 0) htot hbv10_c (by omega)
          hproj.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hproj.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        simpa [hev] using hp }

/-! ## Section 3: Branch 2 (`sgId ∈ st.curFull`: Promote or Borrow) -/

/-- Specification of `deleteFromSg` when `sgId ∈ st.curFull` (`st.latestSg ≠ some sgId`,
`e.ver = st.vCur`). -/
theorem deleteFromSg_branch_curFull {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (hmem_act : sgId ∈ allActiveSgIds st) (hsg : st.sgMap sgId = some e)
    (hval : e.idx.vals s = some B_u) (hlat : st.latestSg ≠ some sgId) (hcur : e.ver = st.vCur) :
    DeleteFromSgPost w maxBu extra extraVer st sgId e s B_u (deleteFromSg st sgId s) := by
  obtain ⟨he_inv, _, _, hloc⟩ := sgStore_entry_info h hsg
  have hs_some : (e.idx.vals s).isSome = true := by simp [hval]
  obtain ⟨he1_inv, he1_ver, he1_sz, he1_vals, he1_part⟩ :=
    SubgroupEntry.deleteChain_spec he_inv hs_some
  have hsg_not_extra : sgId ∉ extra.toList := fun hex =>
    (List.nodup_append.mp h.hnd_all).2.2 sgId hmem_act sgId hex rfl
  have hex_ne_sg : ∀ did, extra = some did → did ≠ sgId := fun did heq hds => by
    subst hds; exact hsg_not_extra (by rw [heq]; simp)
  have hact_nd : (allActiveSgIds st).Nodup := (List.nodup_append.mp h.hnd_all).1
  have hflat_nd : ((List.range st.vCur).flatMap st.verSgs ++ st.curFull).Nodup := by
    have hnd := hact_nd; simp only [allActiveSgIds_eq] at hnd
    exact (List.nodup_append.mp hnd).1
  have hsg_lt_next : sgId < st.nextSgId :=
    h.hact_lt sgId (List.mem_append.mpr (Or.inl hmem_act))
  have hmem_cf : sgId ∈ st.curFull := by
    rcases hloc with ⟨hlt, _⟩ | ⟨_, hcf | hl⟩
    · omega
    · exact hcf
    · exact absurd hl hlat
  obtain ⟨e', he', _, _, he_sz_w⟩ := h.hcur_full sgId hmem_cf
  rw [hsg] at he'; cases he'
  have hcf_nd : st.curFull.Nodup := (List.nodup_append.mp hflat_nd).2.1
  have hnot_old : ∀ v < st.vCur, sgId ∉ st.verSgs v := fun v hv hvs =>
    (List.nodup_append.mp hflat_nd).2.2 sgId
      (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hvs⟩) sgId hmem_cf rfl
  set e1 := e.deleteChain s
  set verCnt1 := Function.update st.verChainCnt e.ver (st.verChainCnt e.ver - 1)
  have he1_pos : 0 < e1.idx.size := by have := h.hw13; omega
  have he1_ne0 : e1.idx.size ≠ 0 := ne_of_gt he1_pos
  cases hls : st.latestSg with
  | none =>
    -- Sub-branch 2a: `latestSg = none` ⇒ promote `sgId` from `curFull` to `latestSg`.
    set st' : DynBlockState w :=
      { st with
          sgMap := Function.update st.sgMap sgId (some e1),
          latestSg := some sgId,
          curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
    have hst_eq : deleteFromSg st sgId s = st' := by
      simp only [deleteFromSg_eq]; rw [hsg]; dsimp only
      rw [ite_eq_right_iff.mpr (fun hf => by simp [hs_some] at hf),
        ite_eq_right_iff.mpr (fun h1 => absurd h1 hlat),
        ite_eq_left_iff.mpr (fun hn => absurd hcur hn), hls]
      dsimp only
      exact ite_eq_right_iff.mpr (fun hz => absurd hz he1_ne0)
    rw [hst_eq]
    have hold_list : ∀ v < st.vCur,
        sgListChains st'.sgMap (st.verSgs v) = sgListChains st.sgMap (st.verSgs v) ∧
        sgListMissing st'.sgMap (st.verSgs v) = sgListMissing st.sgMap (st.verSgs v) :=
      fun v hv =>
        have hc : ∀ id ∈ st.verSgs v, st'.sgMap id = st.sgMap id :=
          fun id hid =>
            Function.update_of_ne (fun heq => hnot_old v hv (by rw [← heq]; exact hid)) _ _
        ⟨sgListChains_congr hc, sgListMissing_congr hc⟩
    have hcf_er_congr : ∀ id ∈ listEraseOne sgId st.curFull, st'.sgMap id = st.sgMap id :=
      fun id hid => Function.update_of_ne ((listEraseOne_mem_iff hcf_nd).mp hid).2 _ _
    have hcf_ch : sgListChains st'.sgMap (listEraseOne sgId st.curFull) + w =
        sgListChains st.sgMap st.curFull := by
      rw [sgListChains_congr hcf_er_congr]
      have := sgListChains_erase_mem hcf_nd hmem_cf hsg
      rw [he_sz_w] at this; exact this
    have hcf_ms : sgListMissing st'.sgMap (listEraseOne sgId st.curFull) =
        sgListMissing st.sgMap st.curFull := by
      rw [sgListMissing_congr hcf_er_congr]
      have := sgListMissing_erase_mem hcf_nd hmem_cf hsg
      rw [he_sz_w, Nat.sub_self, Nat.add_zero] at this; exact this
    have hold_ch : oldChains st' = oldChains st :=
      Finset.sum_congr rfl fun v hv => (hold_list v (Finset.mem_range.mp hv)).1
    have hcur_ch : curChains st' + 1 = curChains st := by
      simp only [curChains_eq]
      change sgListChains st'.sgMap (listEraseOne sgId st.curFull) +
        (match st'.sgMap sgId with | none => 0 | some e => e.idx.size) + 1 =
        sgListChains st.sgMap st.curFull +
        (match st.latestSg with
         | none => 0 | some id => match st.sgMap id with | none => 0 | some e => e.idx.size)
      rw [hls]; dsimp only [st']; rw [Function.update_self]; dsimp only
      change sgListChains st'.sgMap (listEraseOne sgId st.curFull) + e1.idx.size + 1 =
        sgListChains st.sgMap st.curFull + 0
      omega
    have hmiss : sgMissingSlots st' = sgMissingSlots st := by
      simp only [sgMissingSlots_eq]; dsimp only [st']; rw [hcf_ms]
      congr 1; exact Finset.sum_congr rfl fun v hv => (hold_list v (Finset.mem_range.mp hv)).2
    have hgold : sgGoldNum st' + e.ver = sgGoldNum st := by
      simp only [sgGoldNum_eq]; dsimp only [st']; rw [hcur]
      have hs : (Finset.range st.vCur).sum (fun v => v * sgListChains st'.sgMap (st.verSgs v)) =
          (Finset.range st.vCur).sum (fun v => v * sgListChains st.sgMap (st.verSgs v)) :=
        Finset.sum_congr rfl fun v hv => by rw [(hold_list v (Finset.mem_range.mp hv)).1]
      change (Finset.range st.vCur).sum (fun v => v * sgListChains st'.sgMap (st.verSgs v)) +
        st.vCur * curChains st' + st.vCur = _
      rw [hs]
      have hmul : st.vCur * curChains st = st.vCur * curChains st' + st.vCur := by
        rw [← hcur_ch, Nat.mul_add, Nat.mul_one]
      omega
    have hod : oldDrainQ st' = oldDrainQ st := by
      have hsub : oldSubgroups st' = oldSubgroups st := rfl
      simp only [oldDrainQ_eq, hsub, headOldSize_eq]; dsimp only [st']
      cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
      | none => rfl
      | some v =>
        dsimp only
        obtain ⟨_, hv, _, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
        cases hvl : st.verSgs v with
        | nil => rfl
        | cons hd _ =>
          dsimp only
          rw [Function.update_of_ne (fun heq => hnot_old v (by omega) (by rw [hvl, heq]; simp))]
    have hex_ch : extraSgChains st'.sgMap extra = extraSgChains st.sgMap extra := by
      simp only [extraSgChains_eq]
      cases hxo : extra with
      | none => rfl
      | some did => dsimp only [st']; rw [Function.update_of_ne (hex_ne_sg did hxo)]
    have hact_mem : ∀ id, id ∈ allActiveSgIds st' ↔ id ∈ allActiveSgIds st := by
      intro id; rw [mem_allActiveSgIds_iff, mem_allActiveSgIds_iff]; dsimp only [st']
      rw [listEraseOne_mem_iff hcf_nd, hls]
      simp only [Option.some.injEq, reduceCtorEq, or_false]
      constructor
      · rintro (h1 | ⟨h2, _⟩ | rfl)
        · exact Or.inl h1
        · exact Or.inr h2
        · exact Or.inr hmem_cf
      · rintro (h1 | h2)
        · exact Or.inl h1
        · by_cases hid : id = sgId
          · subst hid; exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl ⟨h2, hid⟩)
    have hnd_act' : (allActiveSgIds st').Nodup := by
      simp only [allActiveSgIds_eq]; dsimp only [st']; rw [Option.toList_some]
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton sgId, fun a ha b hb heq => ?_⟩
      · rw [List.nodup_append]
        refine ⟨(List.nodup_append.mp hflat_nd).1, listEraseOne_nodup hcf_nd,
          fun a ha b hb => (List.nodup_append.mp hflat_nd).2.2 a ha b
            ((listEraseOne_mem_iff hcf_nd).mp hb).1⟩
      · simp only [List.mem_singleton] at hb; subst hb; subst heq
        simp only [List.mem_append, List.mem_flatMap, List.mem_range,
          listEraseOne_mem_iff hcf_nd] at ha
        rcases ha with ⟨v, hv, hvs⟩ | ⟨_, hne⟩
        · exact hnot_old v hv hvs
        · exact hne rfl
    have hmap_bwd : ∀ id1 e1' (s1 : Fin w) bu1, st'.sgMap id1 = some e1' →
        e1'.idx.vals s1 = some bu1 →
        st'.mem (dynSgIdAddr (e1'.partner s1)) = id1 ∧
        st'.mem (dynSlotAddr (e1'.partner s1)) = s1.val ∧
        ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
          ¬(id0 = sgId ∧ s0 = s) ∧ e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
      intro id1 e1' s1 bu1 hsg1 hv1
      dsimp only [st'] at hsg1 ⊢
      by_cases hid : id1 = sgId
      · subst hid; rw [Function.update_self] at hsg1; cases hsg1
        rw [he1_vals] at hv1
        have hns : s1 ≠ s := fun heq => by subst heq; simp at hv1
        rw [Function.update_of_ne hns] at hv1
        have hw0 := h.hwf id1 e s1 bu1 hsg hv1
        rw [he1_part]
        exact ⟨hw0.2.1, hw0.2.2.1, id1, e, s1, hsg, hv1, fun p => hns p.2, he1_ver, rfl⟩
      · rw [Function.update_of_ne hid] at hsg1
        have hw0 := h.hwf id1 e1' s1 bu1 hsg1 hv1
        exact ⟨hw0.2.1, hw0.2.2.1, id1, e1', s1, hsg1, hv1, fun p => hid p.1, rfl, rfl⟩
    have hmap_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 →
        e0.idx.vals s0 = some bu0 → ¬(id0 = sgId ∧ s0 = s) →
        ∃ id1 e1' s1, st'.sgMap id1 = some e1' ∧ e1'.idx.vals s1 = some bu0 ∧
          e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
      intro id0 e0 s0 bu0 hsg0 hv0 hne
      by_cases hid : id0 = sgId
      · subst hid; rw [hsg] at hsg0; cases hsg0
        have hns : s0 ≠ s := fun hss => hne ⟨rfl, hss⟩
        exact ⟨id0, e1, s0, by simp [st'], by rw [he1_vals, Function.update_of_ne hns]; exact hv0,
          he1_ver, by rw [he1_part]⟩
      · exact ⟨id0, e0, s0, by dsimp only [st']; rw [Function.update_of_ne hid]; exact hsg0,
          hv0, rfl, rfl⟩
    have hinv' : SgStoreInv w st' maxBu extra extraVer :=
      { huc := h.huc, hfull := h.hfull, ht_le := h.ht_le, hw13 := h.hw13,
        hmax_bd := h.hmax_bd, hmem_bd := h.hmem_bd, hbv_base := h.hbv_base,
        hbv_end := h.hbv_end, hvd := h.hvd,
        hnd_all := List.nodup_append.mpr ⟨hnd_act', (List.nodup_append.mp h.hnd_all).2.1,
          fun a ha b hb => (List.nodup_append.mp h.hnd_all).2.2 a ((hact_mem a).mp ha) b hb⟩,
        hdom := fun id => by
          rw [List.mem_append, hact_mem id, ← List.mem_append, h.hdom id]
          dsimp only [st']
          by_cases hid : id = sgId
          · subst hid; simp [hsg]
          · rw [Function.update_of_ne hid],
        hfree_nd := h.hfree_nd,
        hfree_disj := fun id hid => by
          have hd := h.hfree_disj id hid
          rw [List.mem_append, hact_mem id, ← List.mem_append]; exact hd,
        hact_lt := fun id hid => by
          rw [List.mem_append, hact_mem id, ← List.mem_append] at hid
          exact h.hact_lt id hid,
        hnext_eq := by
          have hnx := h.hnext_eq; simp only [sgTotalCount_eq] at hnx ⊢; dsimp only [st']
          have hlen := listEraseOne_length_mem hmem_cf
          rw [hls] at hnx; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hnx
          simp only [Option.isSome_some, ↓reduceIte]; omega,
        hnext_bd := h.hnext_bd, hver_hi := h.hver_hi,
        hcnt_hi := fun v hv => by
          dsimp only [st', verCnt1]; rw [hcur, Function.update_of_ne (ne_of_gt hv)]
          exact h.hcnt_hi v hv,
        hver_sgs := fun v hv => by
          dsimp only [st', verCnt1]
          rw [hcur, Function.update_of_ne (ne_of_lt hv), (hold_list v hv).1, hex_ch]
          obtain ⟨hc, hm⟩ := h.hver_sgs v hv
          refine ⟨hc, fun id hid => ?_⟩
          rw [Function.update_of_ne (fun heq => hnot_old v hv (by rw [← heq]; exact hid))]
          exact hm id hid,
        hcur_cnt := by
          change verCnt1 st.vCur = curChains st'
          dsimp only [verCnt1]; rw [hcur, Function.update_self, h.hcur_cnt]; omega,
        hcur_full := fun id hid => by
          dsimp only [st'] at hid ⊢
          obtain ⟨hmem, hne⟩ := (listEraseOne_mem_iff hcf_nd).mp hid
          rw [Function.update_of_ne hne]; exact h.hcur_full id hmem,
        hlatest := fun lid hls' => by
          dsimp only [st'] at hls' ⊢; simp only [Option.some.injEq] at hls'; subst hls'
          exact ⟨e1, by simp, he1_inv, he1_ver.trans hcur, he1_pos, by omega⟩,
        hextra := fun did hxo => by
          dsimp only [st']; rw [Function.update_of_ne (hex_ne_sg did hxo)]
          exact h.hextra did hxo,
        hwf := deleteFromSg_mk_hwf h rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
          (fun id1 e1' s1 bu1 hsg1 hv1 =>
            let ⟨ha, hb, id0, e0, s0, hsg0, hv0, _, hev0, hp0⟩ :=
              hmap_bwd id1 e1' s1 bu1 hsg1 hv1
            ⟨ha, hb, id0, e0, s0, hsg0, hv0, hev0, hp0⟩) }
    obtain ⟨hlw_Bw, hlw_other, hlu_other, hlu_live, hlu_dead⟩ :=
      deleteFromSg_mk_lookup_facts h hinv' hsg hval rfl rfl rfl hmap_fwd
        (fun id1 e1' s1 bu1 hsg1 hv1 => (hmap_bwd id1 e1' s1 bu1 hsg1 hv1).2.2)
    have htot : sgTotalChains st' + 1 = sgTotalChains st := by
      simp only [sgTotalChains_eq]; rw [hold_ch]; omega
    exact
      { hinv := hinv', hfull := rfl, hN := rfl, ht := rfl, hinit := rfl, huc := rfl,
        hbb := rfl, hbe := rfl, hbv01 := rfl, hbv10 := rfl, hvd := rfl, hvc := rfl,
        hptr := fun _ => rfl, hch := fun _ _ _ _ _ => rfl,
        hmem_diff := fun _ ha => absurd rfl ha,
        hlw_Bw := hlw_Bw, hlw_other := hlw_other, hlu_other := hlu_other,
        hlu_Bu_live := hlu_live, hlu_Bu_dead := hlu_dead,
        htot := htot, hmiss := by rw [hmiss]; omega, hgold := hgold,
        hod_le := le_of_eq hod, hod_dec := fun hlt => by omega,
        hcur_branch := fun _ => ⟨hcur_ch, hold_ch, hod⟩,
        hold_branch := fun hlt => by omega,
        hbv01_cnt := rfl, hbv10_cnt := rfl, hfree := rfl,
        hpot := by
          have hp := deleteFromSg_pot_le (k := 0) htot rfl (by omega) rfl (by omega) rfl (by omega)
          simpa [hcur] using hp }
  | some lid =>
    -- Sub-branch 2b: `latestSg = some lid` ⇒ borrow 1 chain from `lid` into `sgId`.
    obtain ⟨le, hle, hle_inv, hle_ver, hle_pos, hle_lt_w⟩ := h.hlatest lid hls
    have hlid_ne_sg : lid ≠ sgId := fun heq => hlat (heq ▸ hls)
    have hnot_flat_l : lid ∉ (List.range st.vCur).flatMap st.verSgs ++ st.curFull := by
      intro hmf
      have hnd := hact_nd; simp only [allActiveSgIds_eq] at hnd; rw [hls] at hnd
      exact (List.nodup_append.mp hnd).2.2 lid hmf lid (by simp) rfl
    have hnot_old_l : ∀ v < st.vCur, lid ∉ st.verSgs v := fun v hv hvs =>
      hnot_flat_l (List.mem_append.mpr
        (Or.inl (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hvs⟩)))
    have hnot_cf_l : lid ∉ st.curFull := fun hcf =>
      hnot_flat_l (List.mem_append.mpr (Or.inr hcf))
    have hmem_l_act : lid ∈ allActiveSgIds st :=
      (mem_allActiveSgIds_iff st lid).mpr (Or.inr (Or.inr hls))
    have hlid_not_extra : lid ∉ extra.toList := fun hex =>
      (List.nodup_append.mp h.hnd_all).2.2 lid hmem_l_act lid hex rfl
    have hex_ne_l : ∀ did, extra = some did → did ≠ lid := fun did heq hdl => by
      subst hdl; exact hlid_not_extra (by rw [heq]; simp)
    have hlid_lt_next : lid < st.nextSgId :=
      h.hact_lt lid (List.mem_append.mpr (Or.inl hmem_l_act))
    have hlid_not_free : lid ∉ st.freeSgIds := fun hf =>
      (h.hfree_disj lid hf).1 (List.mem_append.mpr (Or.inl hmem_l_act))
    have hfm_ne : le.idx.findMax ≠ none := fun hn => by
      have := (DynamicSubgroup.findMax_none_iff_size_zero hle_inv.1).mp hn; omega
    cases hfm : le.idx.findMax with
    | none => exact absurd hfm hfm_ne
    | some p =>
      rcases p with ⟨ls, lBu⟩
      have hls_val : le.idx.vals ls = some lBu :=
        (DynamicSubgroup.findMax_spec hle_inv.1).2 ls lBu hfm |>.1
      set lBw := le.partner ls
      have hlBu_live : isChainLive st le.ver lBu = true := by
        simp only [isChainLive_eq]; simp [hle_ver]
      have hlBu_bd : lBu < 2 ^ w := by
        have hlt := (h.hwf lid le ls lBu hle hls_val).2.2.2.2.2 hlBu_live |>.2.1
        have hmb : maxBu * 4096 < 2 ^ w := h.hmax_bd
        omega
      obtain ⟨hle1_inv, hle1_ver, hle1_sz, hle1_vals, hle1_part⟩ :=
        SubgroupEntry.deleteChain_spec hle_inv (by rw [hls_val]; rfl)
      set le1 := le.deleteChain ls
      obtain ⟨ns, e2, hins2, he2_inv, he2_ver, hns_none, he2_sz, he2_vals, he2_part⟩ :=
        SubgroupEntry.insertChain_spec he1_inv (by omega) hlBu_bd
      have hlBw_lt : lBw < st.threshold := (h.hwf lid le ls lBu hle hls_val).1
      have hlBw_ne_Bw : lBw ≠ e.partner s := fun heq =>
        hlid_ne_sg ((h.hwf sgId e s B_u hsg hval).2.2.2.2.1 lid le ls lBu hle hls_val heq).1
      set mem2 := Function.update (Function.update st.mem (dynSgIdAddr lBw) sgId)
        (dynSlotAddr lBw) ns.val
      set sgMap2 := Function.update (Function.update st.sgMap sgId (some e2))
        lid (if le1.idx.size = 0 then none else some le1)
      set free2 := if le1.idx.size = 0 then lid :: st.freeSgIds else st.freeSgIds
      set latest2 := if le1.idx.size = 0 then none else some lid
      set st' : DynBlockState w :=
        { st with
            mem := mem2, sgMap := sgMap2, freeSgIds := free2, latestSg := latest2,
            verChainCnt := verCnt1 }
      have hst_eq : deleteFromSg st sgId s = st' := by
        simp only [deleteFromSg_eq]; rw [hsg]; dsimp only
        rw [ite_eq_right_iff.mpr (fun hf => by simp [hs_some] at hf),
          ite_eq_right_iff.mpr (fun h1 => absurd h1 hlat),
          ite_eq_left_iff.mpr (fun hn => absurd hcur hn), hls]
        dsimp only; rw [hle]; dsimp only; rw [hfm]; dsimp only; rw [hins2]
      rw [hst_eq]
      have hmem_sp := mem_update_sgSlot_spec st.mem lBw sgId ns.val
      have hmem2_bd : ∀ a, mem2 a < 2 ^ w := fun a => by
        dsimp only [mem2]
        by_cases ha1 : a = dynSlotAddr lBw
        · rw [ha1, Function.update_self]; exact lt_trans ns.isLt Nat.lt_two_pow_self
        · rw [Function.update_of_ne ha1]
          by_cases ha2 : a = dynSgIdAddr lBw
          · rw [ha2, Function.update_self]; exact lt_trans hsg_lt_next h.hnext_bd
          · rw [Function.update_of_ne ha2]; exact h.hmem_bd a
      have hsg2_other : ∀ id, id ≠ sgId → id ≠ lid → sgMap2 id = st.sgMap id :=
        fun id h1 h2 => by
          dsimp only [sgMap2]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hsg2_sg : sgMap2 sgId = some e2 := by
        dsimp only [sgMap2]; rw [Function.update_of_ne hlid_ne_sg.symm, Function.update_self]
      have hsg2_lid : sgMap2 lid = if le1.idx.size = 0 then none else some le1 := by
        dsimp only [sgMap2]; rw [Function.update_self]
      have hold_list : ∀ v < st.vCur,
          sgListChains sgMap2 (st.verSgs v) = sgListChains st.sgMap (st.verSgs v) ∧
          sgListMissing sgMap2 (st.verSgs v) = sgListMissing st.sgMap (st.verSgs v) :=
        fun v hv =>
          have hc : ∀ id ∈ st.verSgs v, sgMap2 id = st.sgMap id := fun id hid =>
            hsg2_other id (fun heq => hnot_old v hv (by rw [← heq]; exact hid))
              (fun heq => hnot_old_l v hv (by rw [← heq]; exact hid))
          ⟨sgListChains_congr hc, sgListMissing_congr hc⟩
      have hcf_ch : sgListChains sgMap2 st.curFull = sgListChains st.sgMap st.curFull := by
        have hc1 : sgListChains sgMap2 st.curFull =
            sgListChains (Function.update st.sgMap sgId (some e2)) st.curFull :=
          sgListChains_congr fun id hid =>
            Function.update_of_ne (fun heq => hnot_cf_l (by rw [← heq]; exact hid)) _ _
        rw [hc1]
        have hup := sgListChains_update_mem hcf_nd hmem_cf hsg (e₂ := e2)
        omega
      have hcf_ms : sgListMissing sgMap2 st.curFull = sgListMissing st.sgMap st.curFull := by
        have hc1 : sgListMissing sgMap2 st.curFull =
            sgListMissing (Function.update st.sgMap sgId (some e2)) st.curFull :=
          sgListMissing_congr fun id hid =>
            Function.update_of_ne (fun heq => hnot_cf_l (by rw [← heq]; exact hid)) _ _
        rw [hc1]
        have hup := sgListMissing_update_mem hcf_nd hmem_cf hsg (e₂ := e2)
        omega
      have hold_ch : oldChains st' = oldChains st :=
        Finset.sum_congr rfl fun v hv => (hold_list v (Finset.mem_range.mp hv)).1
      have hcur_ch : curChains st' + 1 = curChains st := by
        simp only [curChains_eq]; dsimp only [st', latest2]; rw [hcf_ch, hls]; dsimp only; rw [hle]
        by_cases hz : le1.idx.size = 0
        · simp only [hz, ↓reduceIte]; omega
        · simp only [hz, ↓reduceIte, hsg2_lid]; omega
      have hmiss : sgMissingSlots st' = sgMissingSlots st := by
        simp only [sgMissingSlots_eq]; dsimp only [st']; rw [hcf_ms]
        congr 1; exact Finset.sum_congr rfl fun v hv => (hold_list v (Finset.mem_range.mp hv)).2
      have hgold : sgGoldNum st' + e.ver = sgGoldNum st := by
        simp only [sgGoldNum_eq]; dsimp only [st']; rw [hcur]
        have hs : (Finset.range st.vCur).sum (fun v => v * sgListChains sgMap2 (st.verSgs v)) =
            (Finset.range st.vCur).sum (fun v => v * sgListChains st.sgMap (st.verSgs v)) :=
          Finset.sum_congr rfl fun v hv => by rw [(hold_list v (Finset.mem_range.mp hv)).1]
        change (Finset.range st.vCur).sum (fun v => v * sgListChains sgMap2 (st.verSgs v)) +
          st.vCur * curChains st' + st.vCur = _
        rw [hs]
        have hmul : st.vCur * curChains st = st.vCur * curChains st' + st.vCur := by
          rw [← hcur_ch, Nat.mul_add, Nat.mul_one]
        omega
      have hod : oldDrainQ st' = oldDrainQ st := by
        have hsub : oldSubgroups st' = oldSubgroups st := rfl
        simp only [oldDrainQ_eq, hsub, headOldSize_eq]; dsimp only [st']
        cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
        | none => rfl
        | some v =>
          dsimp only
          obtain ⟨_, hv, _, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
          cases hvl : st.verSgs v with
          | nil => rfl
          | cons hd _ =>
            dsimp only
            rw [hsg2_other hd (fun heq => hnot_old v (by omega) (by rw [hvl, heq]; simp))
              (fun heq => hnot_old_l v (by omega) (by rw [hvl, heq]; simp))]
      have hex_ch : extraSgChains sgMap2 extra = extraSgChains st.sgMap extra := by
        simp only [extraSgChains_eq]
        cases hxo : extra with
        | none => rfl
        | some did => dsimp only; rw [hsg2_other did (hex_ne_sg did hxo) (hex_ne_l did hxo)]
      have hmap_bwd : ∀ id1 e1' (s1 : Fin w) bu1, st'.sgMap id1 = some e1' →
          e1'.idx.vals s1 = some bu1 →
          st'.mem (dynSgIdAddr (e1'.partner s1)) = id1 ∧
          st'.mem (dynSlotAddr (e1'.partner s1)) = s1.val ∧
          ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
            ¬(id0 = sgId ∧ s0 = s) ∧ e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
        intro id1 e1' s1 bu1 hsg1 hv1
        dsimp only [st'] at hsg1 ⊢
        by_cases hid_l : id1 = lid
        · subst hid_l
          rw [hsg2_lid] at hsg1
          by_cases hz : le1.idx.size = 0
          · simp only [hz, ↓reduceIte] at hsg1; simp at hsg1
          · simp only [hz, ↓reduceIte] at hsg1; cases hsg1
            rw [hle1_vals] at hv1
            have hns1 : s1 ≠ ls := fun heq => by subst heq; simp at hv1
            rw [Function.update_of_ne hns1] at hv1
            have hw0 := h.hwf id1 le s1 bu1 hle hv1
            have hne_lBw : le.partner s1 ≠ lBw := fun heq =>
              hns1 ((h.hwf id1 le ls lBu hle hls_val).2.2.2.2.1 id1 le s1 bu1 hle hv1 heq).2
            rw [hle1_part]
            exact ⟨(hmem_sp.2.2.2.2.1 _ hne_lBw).1.trans hw0.2.1,
              (hmem_sp.2.2.2.2.1 _ hne_lBw).2.trans hw0.2.2.1,
              id1, le, s1, hle, hv1, fun p => hlid_ne_sg p.1, hle1_ver, rfl⟩
        · by_cases hid_s : id1 = sgId
          · subst hid_s
            rw [hsg2_sg] at hsg1; cases hsg1
            rw [he2_vals] at hv1
            by_cases hsn : s1 = ns
            · subst hsn
              rw [Function.update_self] at hv1; cases hv1
              rw [he2_part, Function.update_self]
              exact ⟨hmem_sp.1, hmem_sp.2.1, lid, le, ls, hle, hls_val,
                fun p => hlid_ne_sg p.1, by rw [he2_ver, he1_ver, hcur, hle_ver], rfl⟩
            · rw [Function.update_of_ne hsn, he1_vals] at hv1
              have hns1 : s1 ≠ s := fun heq => by subst heq; simp at hv1
              rw [Function.update_of_ne hns1] at hv1
              have hw0 := h.hwf id1 e s1 bu1 hsg hv1
              have hne_lBw : e.partner s1 ≠ lBw := fun heq =>
                hlid_ne_sg.symm
                  ((h.hwf lid le ls lBu hle hls_val).2.2.2.2.1 id1 e s1 bu1 hsg hv1 heq).1
              rw [he2_part, Function.update_of_ne hsn, he1_part]
              exact ⟨(hmem_sp.2.2.2.2.1 _ hne_lBw).1.trans hw0.2.1,
                (hmem_sp.2.2.2.2.1 _ hne_lBw).2.trans hw0.2.2.1,
                id1, e, s1, hsg, hv1, fun p => hns1 p.2, he2_ver.trans he1_ver, rfl⟩
          · rw [hsg2_other id1 hid_s hid_l] at hsg1
            have hw0 := h.hwf id1 e1' s1 bu1 hsg1 hv1
            have hne_lBw : e1'.partner s1 ≠ lBw := fun heq =>
              hid_l ((h.hwf lid le ls lBu hle hls_val).2.2.2.2.1 id1 e1' s1 bu1 hsg1 hv1 heq).1
            exact ⟨(hmem_sp.2.2.2.2.1 _ hne_lBw).1.trans hw0.2.1,
              (hmem_sp.2.2.2.2.1 _ hne_lBw).2.trans hw0.2.2.1,
              id1, e1', s1, hsg1, hv1, fun p => hid_s p.1, rfl, rfl⟩
      have hmap_fwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 →
          e0.idx.vals s0 = some bu0 → ¬(id0 = sgId ∧ s0 = s) →
          ∃ id1 e1' s1, st'.sgMap id1 = some e1' ∧ e1'.idx.vals s1 = some bu0 ∧
            e1'.ver = e0.ver ∧ e1'.partner s1 = e0.partner s0 := by
        intro id0 e0 s0 bu0 hsg0 hv0 hne
        by_cases hid_l : id0 = lid
        · subst hid_l; rw [hle] at hsg0; cases hsg0
          by_cases hs0l : s0 = ls
          · subst hs0l; rw [hls_val] at hv0; cases hv0
            exact ⟨sgId, e2, ns, hsg2_sg, by rw [he2_vals, Function.update_self],
              by rw [he2_ver, he1_ver, hcur, hle_ver], by rw [he2_part, Function.update_self]⟩
          · have hv1 : le1.idx.vals s0 = some bu0 := by
              rw [hle1_vals, Function.update_of_ne hs0l]; exact hv0
            have hpos1 : 0 < le1.idx.size := by
              rw [DynamicSubgroup.size_eq_card hle1_inv.1]
              exact Finset.card_pos.mpr ⟨s0, by simp [hv1]⟩
            exact ⟨id0, le1, s0,
              by dsimp only [st']; rw [hsg2_lid]; simp [show le1.idx.size ≠ 0 by omega],
              hv1, hle1_ver, by rw [hle1_part]⟩
        · by_cases hid_s : id0 = sgId
          · subst hid_s; rw [hsg] at hsg0; cases hsg0
            have hns0 : s0 ≠ s := fun hss => hne ⟨rfl, hss⟩
            have hne_ns : s0 ≠ ns := fun hsn => by
              subst hsn; rw [he1_vals, Function.update_of_ne hns0, hv0] at hns_none
              simp at hns_none
            exact ⟨id0, e2, s0, hsg2_sg,
              by rw [he2_vals, Function.update_of_ne hne_ns, he1_vals,
                  Function.update_of_ne hns0]; exact hv0,
              he2_ver.trans he1_ver,
              by rw [he2_part, Function.update_of_ne hne_ns, he1_part]⟩
          · exact ⟨id0, e0, s0, by dsimp only [st']; rw [hsg2_other id0 hid_s hid_l]; exact hsg0,
              hv0, rfl, rfl⟩
      have hinv' : SgStoreInv w st' maxBu extra extraVer :=
        { huc := h.huc, hfull := h.hfull, ht_le := h.ht_le, hw13 := h.hw13,
          hmax_bd := h.hmax_bd, hmem_bd := hmem2_bd, hbv_base := h.hbv_base,
          hbv_end := h.hbv_end, hvd := h.hvd,
          hnd_all := by
            have hnd0 := h.hnd_all; simp only [allActiveSgIds_eq] at hnd0 ⊢
            dsimp only [st', latest2]
            by_cases hz : le1.idx.size = 0
            · simp only [hz, ↓reduceIte, Option.toList_none, List.append_nil]
              rw [hls, Option.toList_some, List.append_assoc] at hnd0
              have h1 := List.nodup_append.mp hnd0
              have h2 := List.nodup_append.mp h1.2.1
              exact List.nodup_append.mpr ⟨h1.1, h2.2.1,
                fun a ha b hb => h1.2.2 a ha b (List.mem_append.mpr (Or.inr hb))⟩
            · simp only [hz, ↓reduceIte]; rw [← hls]; exact hnd0,
          hdom := fun id => by
            dsimp only [st', latest2]
            by_cases hid_l : id = lid
            · subst hid_l; rw [hsg2_lid]
              by_cases hz : le1.idx.size = 0
              · simp only [hz, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, iff_false,
                  List.mem_append, mem_allActiveSgIds_iff, not_or, not_exists, not_and]
                exact ⟨⟨hnot_old_l, hnot_cf_l, by simp⟩, hlid_not_extra⟩
              · simp only [hz, ↓reduceIte, Option.isSome_some, iff_true, List.mem_append,
                  mem_allActiveSgIds_iff]
                exact Or.inl (Or.inr (Or.inr trivial))
            · by_cases hid_s : id = sgId
              · subst hid_s; rw [hsg2_sg]
                simp only [Option.isSome_some, iff_true, List.mem_append, mem_allActiveSgIds_iff]
                exact Or.inl (Or.inr (Or.inl hmem_cf))
              · rw [hsg2_other id hid_s hid_l, ← h.hdom id]
                by_cases hz : le1.idx.size = 0
                · simp only [hz, ↓reduceIte, List.mem_append, mem_allActiveSgIds_iff, hls,
                    Option.some.injEq, reduceCtorEq, or_false]
                  refine ⟨fun hm => ?_, fun hm => ?_⟩
                  · rcases hm with (h1 | h2) | h4
                    · exact Or.inl (Or.inl h1)
                    · exact Or.inl (Or.inr (Or.inl h2))
                    · exact Or.inr h4
                  · rcases hm with (h1 | h2 | h3) | h4
                    · exact Or.inl (Or.inl h1)
                    · exact Or.inl (Or.inr h2)
                    · exact absurd h3.symm hid_l
                    · exact Or.inr h4
                · simp only [hz, ↓reduceIte, List.mem_append, mem_allActiveSgIds_iff, hls],
          hfree_nd := by
            dsimp only [st', free2]; split_ifs
            · exact List.nodup_cons.mpr ⟨hlid_not_free, h.hfree_nd⟩
            · exact h.hfree_nd,
          hfree_disj := fun id hid => by
            dsimp only [st', free2, latest2] at hid ⊢
            by_cases hz : le1.idx.size = 0
            · simp only [hz, ↓reduceIte, List.mem_cons] at hid ⊢
              rcases hid with rfl | hold
              · refine ⟨?_, hlid_lt_next⟩
                simp only [List.mem_append, mem_allActiveSgIds_iff, not_or, not_exists, not_and]
                exact ⟨⟨hnot_old_l, hnot_cf_l, by simp⟩, hlid_not_extra⟩
              · obtain ⟨hnact, hlt⟩ := h.hfree_disj id hold
                refine ⟨fun hm => hnact ?_, hlt⟩
                simp only [List.mem_append, mem_allActiveSgIds_iff] at hm ⊢
                rcases hm with (h1 | h2 | h3) | h4
                · exact Or.inl (Or.inl h1)
                · exact Or.inl (Or.inr (Or.inl h2))
                · simp at h3
                · exact Or.inr h4
            · simp only [hz, ↓reduceIte] at hid ⊢
              have hd := h.hfree_disj id hid
              rw [List.mem_append, mem_allActiveSgIds_iff] at hd ⊢
              rw [hls] at hd; exact hd,
          hact_lt := fun id hid => by
            refine h.hact_lt id ?_
            dsimp only [st', latest2] at hid
            by_cases hz : le1.idx.size = 0
            · simp only [hz, ↓reduceIte, List.mem_append, mem_allActiveSgIds_iff] at hid ⊢
              rcases hid with (h1 | h2 | h3) | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr (Or.inl h2))
              · simp at h3
              · exact Or.inr h4
            · simp only [hz, ↓reduceIte, List.mem_append, mem_allActiveSgIds_iff] at hid ⊢
              rw [hls]; exact hid,
          hnext_eq := by
            have hnx := h.hnext_eq; simp only [sgTotalCount_eq] at hnx ⊢
            dsimp only [st', free2, latest2]
            rw [hls] at hnx
            by_cases hz : le1.idx.size = 0
            · simp only [hz, ↓reduceIte, Option.isSome_none, Option.isSome_some,
                Bool.false_eq_true, List.length_cons] at hnx ⊢; omega
            · simp only [hz, ↓reduceIte, Option.isSome_some] at hnx ⊢; exact hnx,
          hnext_bd := h.hnext_bd, hver_hi := h.hver_hi,
          hcnt_hi := fun v hv => by
            dsimp only [st', verCnt1]; rw [hcur, Function.update_of_ne (ne_of_gt hv)]
            exact h.hcnt_hi v hv,
          hver_sgs := fun v hv => by
            dsimp only [st', verCnt1]
            rw [hcur, Function.update_of_ne (ne_of_lt hv), (hold_list v hv).1, hex_ch]
            obtain ⟨hc, hm⟩ := h.hver_sgs v hv
            refine ⟨hc, fun id hid => ?_⟩
            rw [hsg2_other id (fun heq => hnot_old v hv (by rw [← heq]; exact hid))
              (fun heq => hnot_old_l v hv (by rw [← heq]; exact hid))]
            exact hm id hid,
          hcur_cnt := by
            change verCnt1 st.vCur = curChains st'
            dsimp only [verCnt1]; rw [hcur, Function.update_self, h.hcur_cnt]; omega,
          hcur_full := fun id hid => by
            dsimp only [st'] at hid ⊢
            by_cases hid_s : id = sgId
            · subst hid_s
              exact ⟨e2, hsg2_sg, he2_inv, he2_ver.trans (he1_ver.trans hcur), by omega⟩
            · rw [hsg2_other id hid_s (fun heq => hnot_cf_l (by rw [← heq]; exact hid))]
              exact h.hcur_full id hid,
          hlatest := fun lid' hls' => by
            dsimp only [st', latest2] at hls' ⊢
            by_cases hz : le1.idx.size = 0
            · simp [hz] at hls'
            · simp only [hz, ↓reduceIte, Option.some.injEq] at hls'; subst hls'
              exact ⟨le1, by rw [hsg2_lid]; simp [hz], hle1_inv, hle1_ver.trans hle_ver,
                by omega, by omega⟩,
          hextra := fun did hxo => by
            dsimp only [st']; rw [hsg2_other did (hex_ne_sg did hxo) (hex_ne_l did hxo)]
            exact h.hextra did hxo,
          hwf := deleteFromSg_mk_hwf h rfl rfl rfl rfl rfl rfl rfl (fun B' => hmem_sp.2.2.1 B')
            (fun id1 e1' s1 bu1 hsg1 hv1 =>
              let ⟨ha, hb, id0, e0, s0, hsg0, hv0, _, hev0, hp0⟩ :=
                hmap_bwd id1 e1' s1 bu1 hsg1 hv1
              ⟨ha, hb, id0, e0, s0, hsg0, hv0, hev0, hp0⟩) }
      obtain ⟨hlw_Bw, hlw_other, hlu_other, hlu_live, hlu_dead⟩ :=
        deleteFromSg_mk_lookup_facts h hinv' hsg hval rfl rfl rfl hmap_fwd
          (fun id1 e1' s1 bu1 hsg1 hv1 => (hmap_bwd id1 e1' s1 bu1 hsg1 hv1).2.2)
      have htot : sgTotalChains st' + 1 = sgTotalChains st := by
        simp only [sgTotalChains_eq]; rw [hold_ch]; omega
      exact
        { hinv := hinv', hfull := rfl, hN := rfl, ht := rfl, hinit := rfl, huc := rfl,
          hbb := rfl, hbe := rfl, hbv01 := rfl, hbv10 := rfl, hvd := rfl, hvc := rfl,
          hptr := fun B' => hmem_sp.2.2.1 B',
          hch := fun B₁ B₂ r hne hr => hmem_sp.2.2.2.1 B₁ B₂ r hne hr,
          hmem_diff := fun a ha => by
            have ha_div : a / dynBlockLayout.b = lBw := by
              by_contra hne
              exact ha (hmem_sp.2.2.2.2.2 a hne)
            have hlw_old : lookupSgWritten st lBw = some (lid, ls, le, lBu) :=
              (sgStore_lookupSgWritten_some_iff h lBw lid ls le lBu).mpr ⟨hle, hls_val, rfl⟩
            have hlw_new : lookupSgWritten st' lBw = some (sgId, ns, e2, lBu) :=
              (sgStore_lookupSgWritten_some_iff hinv' lBw sgId ns e2 lBu).mpr
                ⟨hsg2_sg, by rw [he2_vals, Function.update_self],
                  by rw [he2_part, Function.update_self]⟩
            exact ⟨lBw, hlBw_lt, hlBw_ne_Bw, by simp [hlw_old], by simp [hlw_new], ha_div⟩,
          hlw_Bw := hlw_Bw, hlw_other := hlw_other, hlu_other := hlu_other,
          hlu_Bu_live := hlu_live, hlu_Bu_dead := hlu_dead,
          htot := htot, hmiss := by rw [hmiss]; omega, hgold := hgold,
          hod_le := le_of_eq hod, hod_dec := fun hlt => by omega,
          hcur_branch := fun _ => ⟨hcur_ch, hold_ch, hod⟩,
          hold_branch := fun hlt => by omega,
          hbv01_cnt := rfl, hbv10_cnt := rfl, hfree := rfl,
          hpot := by
            have hp := deleteFromSg_pot_le (k := 0) htot rfl (by omega) rfl (by omega) rfl
              (by omega)
            simpa [hcur] using hp }

end Papers.arxiv_1803_09675
