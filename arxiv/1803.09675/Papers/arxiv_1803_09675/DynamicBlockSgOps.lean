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

public import Papers.arxiv_1803_09675.DynamicBlockBvWin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Mode `chain` Subgroup Store Invariant, Allocator, and `insertIntoLatest`

This module introduces the reusable Mode-`chain` subgroup-store invariant `SgStoreInv` (supporting
both standard states and intermediate purification states with one floating buffer subgroup
`extra : Option ℕ`) and proves complete specifications for:

* `allocSgId`: `O(1)` recycled subgroup-ID allocation staying `< 2 ^ w`.
* `mem_update_sgSlot_spec`: exact memory-isolation properties when updating `(sgId, slot)` words.
* `insertIntoLatest`: `O(1)` insertion into `latestSg` (sealing into `curFull` at size `w`).
* `oldDrainQ` monotonicity and head-pop decrease helpers for `deleteFromSg`.

## Main definitions

* `extraSgChains`, `SgStoreInv`: Mode-`chain` subgroup-store well-formedness invariant.

## Main results

* `sgStoreInv_of_chainCoreRep`, `chainCoreRep_of_sgStoreInv`.
* `allocSgId_spec`, `insertIntoLatest_raw_spec`, `insertIntoLatest_spec`.
* `oldDrainQ_after_verSgs_erase`, `oldDrainQ_after_verSgs_dec`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Subgroup-Store Invariant `SgStoreInv` & Inventory Bounds -/

/-- Helper: number of chains inside an optional floating purification buffer subgroup. -/
@[expose] def extraSgChains {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w))
    (extra : Option ℕ) : ℕ :=
  match extra with
  | none => 0
  | some did => match sgMap did with | none => 0 | some de => de.idx.size

/-- Formula for `extraSgChains`. -/
theorem extraSgChains_eq {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) (extra : Option ℕ) :
    extraSgChains sgMap extra =
      match extra with
      | none => 0
      | some did => match sgMap did with | none => 0 | some de => de.idx.size := rfl

/-- With no floating buffer, `extraSgChains = 0`. -/
@[simp] theorem extraSgChains_none {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) :
    extraSgChains sgMap none = 0 := rfl

/-- Formula for `extraSgChains` on `some did`. -/
theorem extraSgChains_some {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) (did : ℕ) :
    extraSgChains sgMap (some did) =
      match sgMap did with | none => 0 | some de => de.idx.size := rfl

/-- Evaluation of `extraSgChains` when `sgMap did = some de`. -/
theorem extraSgChains_some_eq {w : ℕ} {sgMap : ℕ → Option (SubgroupEntry w)} {did : ℕ}
    {de : SubgroupEntry w} (h : sgMap did = some de) :
    extraSgChains sgMap (some did) = de.idx.size := by
  rw [extraSgChains_some, h]

/-- `extraSgChains` depends only on `sgMap` at `extra`. -/
theorem extraSgChains_congr {w : ℕ} {sgMap₁ sgMap₂ : ℕ → Option (SubgroupEntry w)}
    {extra : Option ℕ} (h : ∀ did, extra = some did → sgMap₁ did = sgMap₂ did) :
    extraSgChains sgMap₁ extra = extraSgChains sgMap₂ extra := by
  cases extra with
  | none => rfl
  | some did => rw [extraSgChains_some, extraSgChains_some, h did rfl]

/-- Reusable subgroup-store invariant for Mode `chain`, parameterized by the live unwritten
block upper bound `maxBu` (normally `st.numBlocks`, or pre-shrink `N_old` during `drainAllSg`)
and an optional floating buffer subgroup `extra` of version `extraVer` (normally `none`, or
`dstOpt` during `purifySgList`/`purifyVersions`). -/
structure SgStoreInv (w : ℕ) (st : DynBlockState w) (maxBu : ℕ)
    (extra : Option ℕ) (extraVer : ℕ) : Prop where
  huc : st.useChain = true
  hfull : st.fullInit = false
  ht_le : st.threshold ≤ maxBu
  hw13 : 13 ≤ w
  hmax_bd : maxBu * dynBlockLayout.b < 2 ^ w
  hmem_bd : ∀ a, st.mem a < 2 ^ w
  hbv_base : st.bvBase ≤ st.threshold
  hbv_end : st.bvEnd ≤ st.numBlocks
  hvd : ∃ bounds : List ℕ,
    VerDictRep 3 w bounds st.verDict ∧ bounds.length = st.vCur ∧ st.vCur ≤ 2 * w
  hnd_all : (allActiveSgIds st ++ extra.toList).Nodup
  hdom : ∀ id, id ∈ allActiveSgIds st ++ extra.toList ↔ (st.sgMap id).isSome
  hfree_nd : st.freeSgIds.Nodup
  hfree_disj : ∀ id ∈ st.freeSgIds,
    id ∉ allActiveSgIds st ++ extra.toList ∧ id < st.nextSgId
  hact_lt : ∀ id ∈ allActiveSgIds st ++ extra.toList, id < st.nextSgId
  hnext_eq : st.nextSgId = sgTotalCount st + extra.toList.length + st.freeSgIds.length
  hnext_bd : st.nextSgId < 2 ^ w
  hver_hi : ∀ v, st.vCur ≤ v → st.verSgs v = []
  hcnt_hi : ∀ v, st.vCur < v → st.verChainCnt v = 0
  hver_sgs : ∀ v < st.vCur,
    st.verChainCnt v = sgListChains st.sgMap (st.verSgs v) +
      (if extra.isSome ∧ v = extraVer then extraSgChains st.sgMap extra else 0) ∧
    ∀ id ∈ st.verSgs v, ∃ e, st.sgMap id = some e ∧ e.Inv ∧ e.ver = v ∧ 0 < e.idx.size
  hcur_cnt : st.verChainCnt st.vCur = curChains st
  hcur_full : ∀ id ∈ st.curFull,
    ∃ e, st.sgMap id = some e ∧ e.Inv ∧ e.ver = st.vCur ∧ e.idx.size = w
  hlatest : ∀ lid, st.latestSg = some lid →
    ∃ e, st.sgMap lid = some e ∧ e.Inv ∧ e.ver = st.vCur ∧ 0 < e.idx.size ∧ e.idx.size < w
  hextra : ∀ did, extra = some did →
    extraVer < st.vCur ∧
    ∃ de, st.sgMap did = some de ∧ de.Inv ∧ de.ver = extraVer ∧
      0 < de.idx.size ∧ de.idx.size < w
  hwf :
    ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
      let B_w := e.partner s
      B_w < st.threshold ∧
      st.mem (dynSgIdAddr B_w) = sgId ∧
      st.mem (dynSlotAddr B_w) = s.val ∧
      (∀ B_u', st.threshold ≤ B_u' → B_u' < st.bvEnd →
        st.bv10.testBit (B_u' - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B_u') ≠ B_w) ∧
      (∀ sgId' e' (s' : Fin w) B_u', st.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
        e'.partner s' = B_w → sgId' = sgId ∧ s' = s) ∧
      (isChainLive st e.ver B_u = true →
        st.threshold ≤ B_u ∧ B_u < maxBu ∧
        st.mem (dynBlockLayout.ptrAddr B_w) = B_u ∧
        st.mem (dynBlockLayout.ptrAddr B_u) = B_w ∧
        (st.bvBase ≤ B_u → B_u < st.bvEnd →
          st.bv01.testBit (B_u - st.bvBase) = false ∧
          st.bv10.testBit (B_u - st.bvBase) = false) ∧
        (∀ sgId' e' (s' : Fin w), st.sgMap sgId' = some e' → e'.idx.vals s' = some B_u →
          isChainLive st e'.ver B_u = true → sgId' = sgId ∧ s' = s))

theorem sgStoreInv_of_chainCoreRep {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : ChainCoreRep w mb st) : SgStoreInv w st st.numBlocks none 0 := by
  obtain ⟨bounds, hvd, hblen, hvlt, _, _⟩ := h.hchain_ver
  have hinv := h.hchain_inv
  refine
    { huc := h.huc, hfull := h.hfull, ht_le := le_of_lt h.ht_lt,
      hw13 := chainCore_w_ge h, hmax_bd := h.hN_bd, hmem_bd := h.hmem_bd,
      hbv_base := h.hbv_win.1, hbv_end := h.hbv_win.2.2.1,
      hvd := ⟨bounds, hvd, hblen, le_of_lt hvlt⟩,
      hnd_all := by simpa using hinv.1,
      hdom := by simpa using hinv.2.1,
      hfree_nd := hinv.2.2.1,
      hfree_disj := by simpa using hinv.2.2.2.1,
      hact_lt := by simpa using hinv.2.2.2.2.1,
      hnext_eq := by simpa using hinv.2.2.2.2.2.1,
      hnext_bd := hinv.2.2.2.2.2.2.1,
      hver_hi := hinv.2.2.2.2.2.2.2.1,
      hcnt_hi := hinv.2.2.2.2.2.2.2.2.1,
      hver_sgs := fun v hv => by
        obtain ⟨hc, hm⟩ := hinv.2.2.2.2.2.2.2.2.2.1 v hv
        exact ⟨by simpa using hc, hm⟩,
      hcur_cnt := hinv.2.2.2.2.2.2.2.2.2.2.1,
      hcur_full := hinv.2.2.2.2.2.2.2.2.2.2.2.1,
      hlatest := hinv.2.2.2.2.2.2.2.2.2.2.2.2,
      hextra := fun _ he => by simp at he,
      hwf := h.hchain_wf }

theorem chainCoreRep_of_sgStoreInv {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (h : SgStoreInv w st st.numBlocks none 0)
    (hN : st.numBlocks = mb.numBlocks) (hinit : st.initVal = mb.initVal)
    (hinit_bd : st.initVal < 2 ^ w) (ht_lt : st.threshold < st.numBlocks)
    (hread : ∀ i < st.numBlocks * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i)
    (hbv_win : st.bvBase ≤ st.threshold ∧ st.bvBase ≤ st.bvEnd ∧ st.bvEnd ≤ st.numBlocks ∧
      st.bvEnd - st.bvBase ≤ 64 * w ∧
      (∀ k, st.bvEnd - st.bvBase ≤ k → st.bv01.testBit k = false ∧ st.bv10.testBit k = false))
    (hbv01_birth :
      ∃ birth : ℕ → ℕ,
        (∀ B, st.threshold ≤ B → B < st.bvEnd → st.bv01.testBit (B - st.bvBase) = true →
          birth B + 2 ≤ st.threshold ∧ B < birth B + 64 * w) ∧
        (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv01.testBit (B₁ - st.bvBase) = true →
          st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv01.testBit (B₂ - st.bvBase) = true →
          B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁))
    (hbv10_wf :
      (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd → st.bv10.testBit (B_u - st.bvBase) = true →
        st.bv01.testBit (B_u - st.bvBase) = false ∧
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv10.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv10.testBit (B₂ - st.bvBase) = true →
        st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂))
    (hchain_ver :
      ∃ bounds : List ℕ,
        VerDictRep 3 w bounds st.verDict ∧ bounds.length = st.vCur ∧ st.vCur < 2 * w ∧
        (∀ v (hv : v < bounds.length), bounds[v]'hv ≤ st.numBlocks) ∧
        (∀ v₁ v₂ (h1 : v₁ < v₂) (h2 : v₂ < bounds.length),
          bounds[v₁]'(by omega) ≤ bounds[v₂]'h2)) :
    ChainCoreRep w mb st where
  hN := hN
  hinit := hinit
  hinit_bd := hinit_bd
  hfull := h.hfull
  huc := h.huc
  ht_lt := ht_lt
  hN_bd := h.hmax_bd
  hmem_bd := h.hmem_bd
  hread := hread
  hbv_win := hbv_win
  hbv01_birth := hbv01_birth
  hbv10_wf := hbv10_wf
  hchain_ver := hchain_ver
  hchain_inv :=
    ⟨by simpa using h.hnd_all, by simpa using h.hdom, h.hfree_nd,
      by simpa using h.hfree_disj, by simpa using h.hact_lt, by simpa using h.hnext_eq,
      h.hnext_bd, h.hver_hi, h.hcnt_hi,
      fun v hv => let ⟨hc, hm⟩ := h.hver_sgs v hv; ⟨by simpa using hc, hm⟩,
      h.hcur_cnt, h.hcur_full, h.hlatest⟩
  hchain_wf := h.hwf

theorem sgStore_lookupSgWritten_some_iff {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    (B_w sgId : ℕ) (s : Fin w) (e : SubgroupEntry w) (B_u : ℕ) :
    lookupSgWritten st B_w = some (sgId, s, e, B_u) ↔
      st.sgMap sgId = some e ∧ e.idx.vals s = some B_u ∧ e.partner s = B_w := by
  simp only [lookupSgWritten_eq]
  constructor
  · intro hm
    split_ifs at hm with h1 hs
    cases hsg : st.sgMap (st.mem (dynSgIdAddr B_w)) with
    | none => rw [hsg] at hm; simp at hm
    | some e0 =>
      rw [hsg] at hm; dsimp only at hm
      cases hv : e0.idx.vals ⟨st.mem (dynSlotAddr B_w), hs⟩ with
      | none => rw [hv] at hm; simp at hm
      | some bu0 =>
        rw [hv] at hm; dsimp only at hm
        split_ifs at hm with hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        exact ⟨hsg, hv, hp⟩
  · rintro ⟨hsg, hv, hp⟩
    obtain ⟨hlt, hsgAddr, hslAddr, _⟩ := h.hwf sgId e s B_u hsg hv
    rw [hp] at hlt hsgAddr hslAddr
    have h1 : st.useChain = true ∧ B_w < st.threshold := ⟨h.huc, hlt⟩
    have hs : st.mem (dynSlotAddr B_w) < w := by rw [hslAddr]; exact s.isLt
    simp only [h1, and_self, ↓reduceIte, hs, ↓reduceDIte, hsgAddr, hsg]
    have hfin : (⟨st.mem (dynSlotAddr B_w), hs⟩ : Fin w) = s := Fin.ext hslAddr
    rw [hfin, hv, hp]; simp

theorem sgStore_lookupSgWritten_none_iff {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer) (B_w : ℕ) :
    lookupSgWritten st B_w = none ↔
      ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
        e.partner s ≠ B_w := by
  constructor
  · intro hnone sgId e s B_u hsg hv hp
    have hsome := (sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hv, hp⟩
    rw [hnone] at hsome; simp at hsome
  · intro hall
    cases hm : lookupSgWritten st B_w with
    | none => rfl
    | some val =>
      rcases val with ⟨sgId, s, e, B_u⟩
      obtain ⟨hsg, hv, hp⟩ := (sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mp hm
      exact absurd hp (hall sgId e s B_u hsg hv)

theorem sgStore_lookupSgUnwritten_some_iff {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    (B_u sgId : ℕ) (s : Fin w) (e : SubgroupEntry w) (B_w : ℕ) :
    lookupSgUnwritten st B_u = some (sgId, s, e, B_w) ↔
      B_u < st.numBlocks ∧ st.sgMap sgId = some e ∧ e.idx.vals s = some B_u ∧
      e.partner s = B_w ∧ isChainLive st e.ver B_u = true := by
  simp only [lookupSgUnwritten_eq]
  constructor
  · intro hm
    split_ifs at hm with h1 h2
    cases hlw : lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr B_u)) with
    | none => rw [hlw] at hm; simp at hm
    | some val =>
      rcases val with ⟨sgId0, s0, e0, bu0⟩
      rw [hlw] at hm; dsimp only at hm
      split_ifs at hm with h3
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨hsg, hv, hp⟩ :=
        (sgStore_lookupSgWritten_some_iff h _ sgId0 s0 e0 bu0).mp hlw
      rw [h3.1] at hv
      exact ⟨h1.2.2, hsg, hv, hp, h3.2⟩
  · rintro ⟨hBuN, hsg, hv, hp, hlive⟩
    have hw := h.hwf sgId e s B_u hsg hv
    have hBwlt : B_w < st.threshold := by rw [← hp]; exact hw.1
    obtain ⟨htBu, _, hptrW, hptrU, _, _⟩ := hw.2.2.2.2.2 hlive
    rw [hp] at hptrW hptrU
    have h1 : st.useChain = true ∧ st.threshold ≤ B_u ∧ B_u < st.numBlocks := ⟨h.huc, htBu, hBuN⟩
    simp only [h1, and_self, ↓reduceIte, hptrU]
    have h2 : B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u := ⟨hBwlt, hptrW⟩
    simp only [h2, and_self, ↓reduceIte]
    rw [(sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hv, hp⟩]
    simp [hlive]

theorem sgStore_lookupSgUnwritten_none_iff {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    {B_u : ℕ} (hBuN : B_u < st.numBlocks) :
    lookupSgUnwritten st B_u = none ↔
      ∀ sgId e (s : Fin w), st.sgMap sgId = some e → e.idx.vals s = some B_u →
        isChainLive st e.ver B_u = false := by
  constructor
  · intro hnone sgId e s hsg hv
    cases hl : isChainLive st e.ver B_u with
    | false => rfl
    | true =>
      have hsome := (sgStore_lookupSgUnwritten_some_iff h B_u sgId s e (e.partner s)).mpr
        ⟨hBuN, hsg, hv, rfl, hl⟩
      rw [hnone] at hsome; simp at hsome
  · intro hall
    cases hm : lookupSgUnwritten st B_u with
    | none => rfl
    | some val =>
      rcases val with ⟨sgId, s, e, B_w⟩
      obtain ⟨_, hsg, hv, _, hl⟩ :=
        (sgStore_lookupSgUnwritten_some_iff h B_u sgId s e B_w).mp hm
      exact absurd hl (by rw [hall sgId e s hsg hv]; decide)

theorem sgStore_entry_info {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer)
    {id : ℕ} {e : SubgroupEntry w} (hsg : st.sgMap id = some e) :
    e.Inv ∧ 0 < e.idx.size ∧ e.idx.size ≤ w ∧
    ((e.ver < st.vCur ∧ (id ∈ st.verSgs e.ver ∨ (extra = some id ∧ e.ver = extraVer))) ∨
      (e.ver = st.vCur ∧ (id ∈ st.curFull ∨ st.latestSg = some id))) := by
  have hmem := (h.hdom id).mpr (by simp [hsg])
  rw [List.mem_append, mem_allActiveSgIds_iff] at hmem
  rcases hmem with (⟨v, hv, hvs⟩ | hcf | hlat) | hex
  · obtain ⟨e', he', hi, hev, hpos⟩ := (h.hver_sgs v hv).2 id hvs
    rw [hsg] at he'; cases he'
    exact ⟨hi, hpos, SubgroupEntry.size_le_w hi, Or.inl ⟨by omega, Or.inl (by rw [hev]; exact hvs)⟩⟩
  · obtain ⟨e', he', hi, hev, hsz⟩ := h.hcur_full id hcf
    rw [hsg] at he'; cases he'
    have hw := h.hw13
    exact ⟨hi, by omega, by omega, Or.inr ⟨hev, Or.inl hcf⟩⟩
  · obtain ⟨e', he', hi, hev, hpos, hlt⟩ := h.hlatest id hlat
    rw [hsg] at he'; cases he'
    exact ⟨hi, hpos, le_of_lt hlt, Or.inr ⟨hev, Or.inr hlat⟩⟩
  · cases hxo : extra with
    | none => rw [hxo] at hex; simp at hex
    | some did =>
      rw [hxo] at hex; simp only [Option.toList_some, List.mem_singleton] at hex
      subst hex
      obtain ⟨hvlt, de, hde, hi, hev, hpos, hlt⟩ := h.hextra id hxo
      rw [hsg] at hde; cases hde
      exact ⟨hi, hpos, le_of_lt hlt, Or.inl ⟨by omega, Or.inr ⟨rfl, hev⟩⟩⟩

private theorem sgListChains_append {w : ℕ} (m : ℕ → Option (SubgroupEntry w)) (l₁ l₂ : List ℕ) :
    sgListChains m (l₁ ++ l₂) = sgListChains m l₁ + sgListChains m l₂ := by
  induction l₁ with
  | nil => simp
  | cons a r ih => simp [ih, Nat.add_assoc]

private theorem sgListChains_flatMap_range {w : ℕ} (m : ℕ → Option (SubgroupEntry w))
    (f : ℕ → List ℕ) (n : ℕ) :
    sgListChains m ((List.range n).flatMap f) =
      (Finset.range n).sum fun v => sgListChains m (f v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, sgListChains_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Finset.sum_range_succ, ih]

theorem sgStore_total_chains_le_threshold {w maxBu extraVer : ℕ} {extra : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu extra extraVer) :
    sgTotalCount st + extra.toList.length ≤ sgTotalChains st + extraSgChains st.sgMap extra ∧
    sgTotalChains st + extraSgChains st.sgMap extra ≤ st.threshold := by
  set ids := allActiveSgIds st ++ extra.toList
  have hlen : ids.length = sgTotalCount st + extra.toList.length := by
    simp only [ids, List.length_append, allActiveSgIds_length]
  have hch_eq : sgListChains st.sgMap ids = sgTotalChains st + extraSgChains st.sgMap extra := by
    unfold ids; simp only [allActiveSgIds_eq, sgTotalChains_eq, oldChains_eq, curChains_eq]
    rw [sgListChains_append, sgListChains_append, sgListChains_append, sgListChains_flatMap_range]
    have hex : sgListChains st.sgMap extra.toList = extraSgChains st.sgMap extra := by
      unfold extraSgChains
      cases extra with
      | none => rfl
      | some did => simp only [Option.toList_some, sgListChains_cons, sgListChains_nil,
          Nat.add_zero]; rfl
    rw [hex]
    cases st.latestSg with
    | none => simp only [Option.toList_none, sgListChains_nil]; omega
    | some id => simp only [Option.toList_some, sgListChains_cons, sgListChains_nil,
        Nat.add_zero]; omega
  have hle1 : ids.length ≤ sgListChains st.sgMap ids := by
    have haux : ∀ l : List ℕ, (∀ id ∈ l, ∃ e, st.sgMap id = some e ∧ 0 < e.idx.size) →
        l.length ≤ sgListChains st.sgMap l := by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨e, he, hpos⟩ := hl a (by simp)
        have hrest := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.length_cons, sgListChains_cons, he]; omega
    refine haux ids fun id hid => ?_
    have hsome := (h.hdom id).mp hid
    cases hsg : st.sgMap id with
    | none => rw [hsg] at hsome; simp at hsome
    | some e => exact ⟨e, rfl, (sgStore_entry_info h hsg).2.1⟩
  have hle2 : sgListChains st.sgMap ids ≤ st.threshold := by
    set Ppred : ℕ × Fin w → Bool := fun p =>
      match st.sgMap p.1 with | none => false | some e => (e.idx.vals p.2).isSome
    set Pset := (ids.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true
    have hPcard : Pset.card = sgListChains st.sgMap ids := by
      have hsum : ∀ (l : List ℕ), l.Nodup → (∀ id ∈ l, ∃ e, st.sgMap id = some e ∧ e.Inv) →
          ((l.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true).card =
            sgListChains st.sgMap l := by
        intro l hnd hl
        induction l with
        | nil => simp
        | cons a rest ih =>
          obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
          obtain ⟨e, he, hi⟩ := hl a (by simp)
          have hrest := ih hnd' (fun id hid => hl id (by simp [hid]))
          set A := ((Finset.univ : Finset (Fin w)).filter fun s => (e.idx.vals s).isSome).image
            (Prod.mk a)
          set B := (rest.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter
            fun p => Ppred p = true
          have hunion : (((a :: rest).toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter
              fun p => Ppred p = true) = A ∪ B := by
            ext ⟨x, s⟩
            simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
              List.mem_toFinset, List.mem_cons, Finset.mem_univ, and_true, Finset.mem_image,
              Prod.mk.injEq, Ppred]
            constructor
            · rintro ⟨rfl | hx, hp⟩
              · left; rw [he] at hp; exact ⟨s, ⟨trivial, hp⟩, rfl, rfl⟩
              · right; exact ⟨hx, hp⟩
            · rintro (⟨s', hs', rfl, rfl⟩ | ⟨hx, hp⟩)
              · exact ⟨Or.inl rfl, by rw [he]; exact hs'.2⟩
              · exact ⟨Or.inr hx, hp⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro ⟨x, s⟩ hxA hxB
            simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
              List.mem_toFinset, Prod.mk.injEq] at hxA hxB
            obtain ⟨_, _, rfl, _⟩ := hxA
            exact han hxB.1.1
          rw [hunion, Finset.card_union_of_disjoint hdisj, hrest]
          simp only [sgListChains_cons, he]
          congr 1
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          exact (DynamicSubgroup.size_eq_card hi.1).symm
      refine hsum ids h.hnd_all fun id hid => ?_
      have hsome := (h.hdom id).mp hid
      cases hsg : st.sgMap id with
      | none => rw [hsg] at hsome; simp at hsome
      | some e => exact ⟨e, rfl, (sgStore_entry_info h hsg).1⟩
    let g : ℕ × Fin w → ℕ := fun p =>
      match st.sgMap p.1 with | none => 0 | some e => e.partner p.2
    have hmaps : Set.MapsTo g ↑Pset ↑(Finset.range st.threshold) := by
      intro ⟨id, s⟩ hp
      simp only [Finset.mem_coe, Pset, Ppred, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at hp
      cases hsg : st.sgMap id with
      | none => rw [hsg] at hp; simp at hp
      | some e =>
        rw [hsg] at hp; dsimp only at hp
        cases hval : e.idx.vals s with
        | none => rw [hval] at hp; simp at hp
        | some B_u =>
          simp only [Finset.mem_coe, Finset.mem_range, g, hsg]
          exact (h.hwf id e s B_u hsg hval).1
    have hinj : Set.InjOn g ↑Pset := by
      intro ⟨id₁, s₁⟩ hp₁ ⟨id₂, s₂⟩ hp₂ hgeq
      simp only [Finset.mem_coe, Pset, Ppred, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true] at hp₁ hp₂
      cases hsg₁ : st.sgMap id₁ with
      | none => rw [hsg₁] at hp₁; simp at hp₁
      | some e₁ =>
        cases hsg₂ : st.sgMap id₂ with
        | none => rw [hsg₂] at hp₂; simp at hp₂
        | some e₂ =>
          rw [hsg₁] at hp₁; rw [hsg₂] at hp₂; dsimp only at hp₁ hp₂
          cases hv₁ : e₁.idx.vals s₁ with
          | none => rw [hv₁] at hp₁; simp at hp₁
          | some B₁ =>
            cases hv₂ : e₂.idx.vals s₂ with
            | none => rw [hv₂] at hp₂; simp at hp₂
            | some B₂ =>
              dsimp only [g] at hgeq
              rw [hsg₁, hsg₂] at hgeq
              have huniq := (h.hwf id₁ e₁ s₁ B₁ hsg₁ hv₁).2.2.2.2.1 id₂ e₂ s₂ B₂ hsg₂ hv₂ hgeq.symm
              exact Prod.ext huniq.1.symm huniq.2.symm
    have hcard := Finset.card_le_card_of_injOn g hmaps hinj
    simpa [hPcard] using hcard
  rw [hlen, hch_eq] at hle1
  rw [hch_eq] at hle2
  exact ⟨hle1, hle2⟩

theorem allocSgId_spec {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) :
    let r := allocSgId st
    r.1 ∉ allActiveSgIds st ++ extra.toList ∧
    st.sgMap r.1 = none ∧
    r.2.2.Nodup ∧
    r.1 ∉ r.2.2 ∧
    (∀ x ∈ r.2.2, x ∈ st.freeSgIds ∧ x ≠ r.1) ∧
    r.1 < r.2.1 ∧ st.nextSgId ≤ r.2.1 ∧ r.2.1 < 2 ^ w ∧
    r.2.1 = (sgTotalCount st + 1) + extra.toList.length + r.2.2.length := by
  simp only [allocSgId_eq]
  cases hfr : st.freeSgIds with
  | cons id rest =>
    dsimp only
    have hnd := h.hfree_nd; rw [hfr] at hnd
    obtain ⟨hnot_rest, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hdisj := h.hfree_disj id (by rw [hfr]; simp)
    have hnone : st.sgMap id = none := by
      cases hsg : st.sgMap id with
      | none => rfl
      | some _ => exact absurd ((h.hdom id).mpr (by simp [hsg])) hdisj.1
    have hnx := h.hnext_eq; rw [hfr, List.length_cons] at hnx
    refine ⟨hdisj.1, hnone, hrest_nd, hnot_rest, fun x hx =>
      ⟨by simp [hx], fun heq => hnot_rest (heq ▸ hx)⟩,
      hdisj.2, le_rfl, h.hnext_bd, by omega⟩
  | nil =>
    dsimp only
    have hnot : st.nextSgId ∉ allActiveSgIds st ++ extra.toList :=
      fun hm => lt_irrefl _ (h.hact_lt st.nextSgId hm)
    have hnone : st.sgMap st.nextSgId = none := by
      cases hsg : st.sgMap st.nextSgId with
      | none => rfl
      | some _ => exact absurd ((h.hdom st.nextSgId).mpr (by simp [hsg])) hnot
    have hnx := h.hnext_eq; rw [hfr, List.length_nil, Nat.add_zero] at hnx
    obtain ⟨hc1, hc2⟩ := sgStore_total_chains_le_threshold h
    have hpow : 4096 < 2 ^ w := by
      have h1 : 2 ^ 13 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.hw13
      have h2 : 2 ^ 13 = 8192 := by decide
      omega
    have hmbd := h.hmax_bd
    rw [dynBlockLayout_b] at hmbd
    have ht_le := h.ht_le
    refine ⟨hnot, hnone, List.nodup_nil, by simp, fun _ hx => by simp at hx,
      by omega, by omega, by omega, by simp [List.length_nil]; omega⟩

/-! ## Section 2: `insertIntoLatest` Specification -/

theorem mem_update_sgSlot_spec (mem : ℕ → ℕ) (B_w sgId slotVal : ℕ) :
    let m' := Function.update (Function.update mem (dynSgIdAddr B_w) sgId) (dynSlotAddr B_w) slotVal
    m' (dynSgIdAddr B_w) = sgId ∧
    m' (dynSlotAddr B_w) = slotVal ∧
    (∀ B', m' (dynBlockLayout.ptrAddr B') = mem (dynBlockLayout.ptrAddr B')) ∧
    (∀ B₁ B₂ r, B₁ ≠ B₂ → r < dynBlockLayout.b →
      m' (dynBlockLayout.chainedDataAddr B₁ B₂ r) = mem (dynBlockLayout.chainedDataAddr B₁ B₂ r)) ∧
    (∀ B', B' ≠ B_w → m' (dynSgIdAddr B') = mem (dynSgIdAddr B') ∧
      m' (dynSlotAddr B') = mem (dynSlotAddr B')) ∧
    (∀ a, a / dynBlockLayout.b ≠ B_w → m' a = mem a) := by
  intro m'
  have hne_addr : dynSgIdAddr B_w ≠ dynSlotAddr B_w := dynSgIdAddr_ne_dynSlotAddr B_w
  have h1 : m' (dynSgIdAddr B_w) = sgId := by
    dsimp only [m']; rw [Function.update_of_ne hne_addr, Function.update_self]
  have h2 : m' (dynSlotAddr B_w) = slotVal := by
    dsimp only [m']; rw [Function.update_self]
  have hother : ∀ a, a / dynBlockLayout.b ≠ B_w → m' a = mem a := by
    intro a ha
    have ha1 : a ≠ dynSlotAddr B_w := fun h => ha (by rw [h, dynSlotAddr_div])
    have ha2 : a ≠ dynSgIdAddr B_w := fun h => ha (by rw [h, dynSgIdAddr_div])
    dsimp only [m']; rw [Function.update_of_ne ha1, Function.update_of_ne ha2]
  have hptr : ∀ B', m' (dynBlockLayout.ptrAddr B') = mem (dynBlockLayout.ptrAddr B') := by
    intro B'
    by_cases hB : B' = B_w
    · subst hB
      dsimp only [m']
      rw [Function.update_of_ne (Ne.symm (dynSlotAddr_ne_ptrAddr B')),
        Function.update_of_ne (Ne.symm (dynSgIdAddr_ne_ptrAddr B'))]
    · exact hother _ (by rw [ptrAddr_div]; exact hB)
  have hch : ∀ B₁ B₂ r, B₁ ≠ B₂ → r < dynBlockLayout.b →
      m' (dynBlockLayout.chainedDataAddr B₁ B₂ r) =
        mem (dynBlockLayout.chainedDataAddr B₁ B₂ r) := by
    intro B₁ B₂ r hne hr
    have hdiv := chainedDataAddr_div_mem hne hr
    by_cases h1w : B₁ = B_w
    · subst h1w
      dsimp only [m']
      rw [Function.update_of_ne (dynChainedDataAddr_ne_slot hne r hr),
        Function.update_of_ne (dynChainedDataAddr_ne_sgId hne r hr)]
    · by_cases h2w : B₂ = B_w
      · subst B₂
        -- `chainedDataAddr B₁ B_w r` has offset `≥ 1 + cU = 4093` in `B_w`,
        -- whereas `dynSgIdAddr B_w` and `dynSlotAddr B_w` have offsets `1` and `2`!
        have hnsg : dynBlockLayout.chainedDataAddr B₁ B_w r ≠ dynSgIdAddr B_w := by
          intro heq
          have hmod := congrArg (· % dynBlockLayout.b) heq
          simp only [BlockLayout.chainedDataAddr_eq_ite] at hmod
          split_ifs at hmod with hrw
          · have hdiv1 := congrArg (· / dynBlockLayout.b) heq
            rw [dynSgIdAddr_div] at hdiv1
            simp only [BlockLayout.chainedDataAddr_eq_ite, hrw, ↓reduceIte] at hdiv1
            have hoff : 1 + dynBlockLayout.cW + r < dynBlockLayout.b := by
              rw [dynBlockLayout_userInWritten] at hrw
              rw [dynBlockLayout_cW, dynBlockLayout_b]; omega
            have hd : dynBlockLayout.cell B₁ (1 + dynBlockLayout.cW + r) / dynBlockLayout.b =
                B₁ := by
              simp only [BlockLayout.cell_eq, dynBlockLayout_b, dynBlockLayout_cW] at hoff ⊢
              rw [Nat.mul_comm B₁ 4096, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff,
                Nat.add_zero]
            rw [hd] at hdiv1; exact h1w hdiv1
          · simp only [dynSgIdAddr_eq, BlockLayout.writtenExtraAddr_eq, BlockLayout.cell_eq] at hmod
            simp only [dynBlockLayout_b, dynBlockLayout_cU,
              dynBlockLayout_userInWritten] at hrw hr hmod
            rw [Nat.mul_comm B_w 4096, Nat.mul_add_mod, Nat.mul_add_mod] at hmod
            have hlt1 : 1 + 4092 + (r - 4093) < 4096 := by omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by decide : 1 + 0 < 4096)] at hmod
            omega
        have hnsl : dynBlockLayout.chainedDataAddr B₁ B_w r ≠ dynSlotAddr B_w := by
          intro heq
          have hmod := congrArg (· % dynBlockLayout.b) heq
          simp only [BlockLayout.chainedDataAddr_eq_ite] at hmod
          split_ifs at hmod with hrw
          · have hdiv1 := congrArg (· / dynBlockLayout.b) heq
            rw [dynSlotAddr_div] at hdiv1
            simp only [BlockLayout.chainedDataAddr_eq_ite, hrw, ↓reduceIte] at hdiv1
            have hoff : 1 + dynBlockLayout.cW + r < dynBlockLayout.b := by
              rw [dynBlockLayout_userInWritten] at hrw
              rw [dynBlockLayout_cW, dynBlockLayout_b]; omega
            have hd : dynBlockLayout.cell B₁ (1 + dynBlockLayout.cW + r) / dynBlockLayout.b =
                B₁ := by
              simp only [BlockLayout.cell_eq, dynBlockLayout_b, dynBlockLayout_cW] at hoff ⊢
              rw [Nat.mul_comm B₁ 4096, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff,
                Nat.add_zero]
            rw [hd] at hdiv1; exact h1w hdiv1
          · simp only [dynSlotAddr_eq, BlockLayout.writtenExtraAddr_eq, BlockLayout.cell_eq] at hmod
            simp only [dynBlockLayout_b, dynBlockLayout_cU,
              dynBlockLayout_userInWritten] at hrw hr hmod
            rw [Nat.mul_comm B_w 4096, Nat.mul_add_mod, Nat.mul_add_mod] at hmod
            have hlt1 : 1 + 4092 + (r - 4093) < 4096 := by omega
            rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by decide : 1 + 1 < 4096)] at hmod
            omega
        dsimp only [m']; rw [Function.update_of_ne hnsl, Function.update_of_ne hnsg]
      · refine hother _ ?_
        rcases hdiv with hd | hd <;> rw [hd] <;> assumption
  have hsgsl : ∀ B', B' ≠ B_w → m' (dynSgIdAddr B') = mem (dynSgIdAddr B') ∧
      m' (dynSlotAddr B') = mem (dynSlotAddr B') := fun B' hne =>
    ⟨hother _ (by rw [dynSgIdAddr_div]; exact hne), hother _ (by rw [dynSlotAddr_div]; exact hne)⟩
  exact ⟨h1, h2, hptr, hch, hsgsl, hother⟩

/-- Bundled post-condition of `insertIntoLatest st B_u B_w`. -/
structure InsertIntoLatestPost (w maxBu : ℕ) (st : DynBlockState w) (B_u B_w : ℕ)
    (st' : DynBlockState w) (sgId slotVal : ℕ) : Prop where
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
  hvs : st'.verSgs = st.verSgs
  hmem : st'.mem = Function.update (Function.update st.mem (dynSgIdAddr B_w) sgId)
    (dynSlotAddr B_w) slotVal
  hslot : ∃ s : Fin w, s.val = slotVal ∧
    ∃ e1, st'.sgMap sgId = some e1 ∧ e1.Inv ∧ e1.ver = st.vCur ∧
      e1.idx.vals s = some B_u ∧ e1.partner s = B_w ∧
      (∀ sgId' e' (s' : Fin w) B_u', st'.sgMap sgId' = some e' → e'.idx.vals s' = some B_u' →
        (sgId' = sgId ∧ s' = s ∧ B_u' = B_u ∧ e' = e1) ∨
        (∃ e0, st.sgMap sgId' = some e0 ∧ e0.idx.vals s' = some B_u' ∧
          e'.ver = e0.ver ∧ e'.partner s' = e0.partner s'))
  hold_entries : ∀ sgId' e0 (s' : Fin w) B_u', st.sgMap sgId' = some e0 →
    e0.idx.vals s' = some B_u' →
    ∃ e', st'.sgMap sgId' = some e' ∧ e'.idx.vals s' = some B_u' ∧
      e'.ver = e0.ver ∧ e'.partner s' = e0.partner s'
  hnd_all : (allActiveSgIds st').Nodup
  hdom : ∀ id, id ∈ allActiveSgIds st' ↔ (st'.sgMap id).isSome
  hfree_nd : st'.freeSgIds.Nodup
  hfree_disj : ∀ id ∈ st'.freeSgIds, id ∉ allActiveSgIds st' ∧ id < st'.nextSgId
  hact_lt : ∀ id ∈ allActiveSgIds st', id < st'.nextSgId
  hnext_eq : st'.nextSgId = sgTotalCount st' + st'.freeSgIds.length
  hnext_bd : st'.nextSgId < 2 ^ w
  hver_hi : ∀ v, st'.vCur ≤ v → st'.verSgs v = []
  hcnt_hi : ∀ v, st'.vCur < v → st'.verChainCnt v = 0
  hver_sgs : ∀ v < st'.vCur, st'.verChainCnt v = sgListChains st'.sgMap (st'.verSgs v) ∧
    ∀ id ∈ st'.verSgs v, ∃ e, st'.sgMap id = some e ∧ e.Inv ∧ e.ver = v ∧ 0 < e.idx.size
  hcur_cnt : st'.verChainCnt st'.vCur = curChains st'
  hcur_full : ∀ id ∈ st'.curFull,
    ∃ e, st'.sgMap id = some e ∧ e.Inv ∧ e.ver = st'.vCur ∧ e.idx.size = w
  hlatest : ∀ lid, st'.latestSg = some lid →
    ∃ e, st'.sgMap lid = some e ∧ e.Inv ∧ e.ver = st'.vCur ∧ 0 < e.idx.size ∧ e.idx.size < w
  hmem_bd : ∀ a, st'.mem a < 2 ^ w
  hold_ch : oldChains st' = oldChains st
  hcur_ch : curChains st' = curChains st + 1
  htot_ch : sgTotalChains st' = sgTotalChains st + 1
  hmiss : sgMissingSlots st' = sgMissingSlots st
  hgold : sgGoldNum st' = sgGoldNum st + st.vCur
  hod : oldDrainQ st' = oldDrainQ st
  hbv01_cnt : activeBv01Count st' = activeBv01Count st
  hbv10_cnt : activeBv10Count st' = activeBv10Count st
  hfree : dynFreeBlocks st' = dynFreeBlocks st
  hinv_of_ptrs : st.mem (dynBlockLayout.ptrAddr B_w) = B_u →
    st.mem (dynBlockLayout.ptrAddr B_u) = B_w → SgStoreInv w st' maxBu none 0

/-- Low-level specification of `insertIntoLatest` (without requiring `ptrAddr B_w = B_u` yet, so
`dynBlockWriteChain` can call `createChainMem` right after `insertIntoLatest`!). -/
theorem insertIntoLatest_raw_spec {w maxBu : ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu none 0) {B_u B_w : ℕ}
    (hBw_lt : B_w < st.threshold) (hBu_lt : B_u < maxBu) (hBu_ge : st.threshold ≤ B_u)
    (hBw_nbv10 : ∀ B_u', st.threshold ≤ B_u' → B_u' < st.bvEnd →
      st.bv10.testBit (B_u' - st.bvBase) = true → st.mem (dynBlockLayout.ptrAddr B_u') ≠ B_w)
    (hBw_nsg : ∀ sgId' e' (s' : Fin w) B_u', st.sgMap sgId' = some e' →
      e'.idx.vals s' = some B_u' → e'.partner s' ≠ B_w)
    (hBu_nlive : ∀ sgId' e' (s' : Fin w), st.sgMap sgId' = some e' →
      e'.idx.vals s' = some B_u → isChainLive st e'.ver B_u = false)
    (hBu_nbv : st.bvBase ≤ B_u → B_u < st.bvEnd →
      st.bv01.testBit (B_u - st.bvBase) = false ∧ st.bv10.testBit (B_u - st.bvBase) = false) :
    let res := insertIntoLatest st B_u B_w
    InsertIntoLatestPost w maxBu st B_u B_w res.1 res.2.1 res.2.2 := by
  have hBu_bd : B_u < 2 ^ w := by
    have hmbd := h.hmax_bd; rw [dynBlockLayout_b] at hmbd; omega
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hnd_act : (allActiveSgIds st).Nodup := by simpa using h.hnd_all
  have hdom_act : ∀ id, id ∈ allActiveSgIds st ↔ (st.sgMap id).isSome := by simpa using h.hdom
  have hact_lt : ∀ id ∈ allActiveSgIds st, id < st.nextSgId := by simpa using h.hact_lt
  have hfree_disj : ∀ id ∈ st.freeSgIds, id ∉ allActiveSgIds st ∧ id < st.nextSgId := by
    simpa using h.hfree_disj
  have hnx_eq : st.nextSgId = sgTotalCount st + st.freeSgIds.length := by simpa using h.hnext_eq
  -- Unify `st.latestSg = some lid` vs `none` by extracting `(sgId, e0, nextId', freeIds')`.
  have hpre :
      ∃ sgId e0 nextId' freeIds',
        e0.Inv ∧ e0.ver = st.vCur ∧ e0.idx.size < w ∧
        sgId < nextId' ∧ st.nextSgId ≤ nextId' ∧ nextId' < 2 ^ w ∧
        freeIds'.Nodup ∧ sgId ∉ freeIds' ∧
        (∀ x ∈ freeIds', x ∈ st.freeSgIds ∧ x ≠ sgId) ∧
        (∀ v < st.vCur, sgId ∉ st.verSgs v) ∧ sgId ∉ st.curFull ∧
        ((st.latestSg = some sgId ∧ st.sgMap sgId = some e0 ∧
            nextId' = st.nextSgId ∧ freeIds' = st.freeSgIds ∧
            nextId' = sgTotalCount st + freeIds'.length) ∨
          (st.latestSg = none ∧ st.sgMap sgId = none ∧
            sgId = (allocSgId st).1 ∧ nextId' = (allocSgId st).2.1 ∧
            freeIds' = (allocSgId st).2.2 ∧
            e0 = SubgroupEntry.empty w st.vCur ∧
            nextId' = (sgTotalCount st + 1) + freeIds'.length)) := by
    cases hls : st.latestSg with
    | some lid =>
      obtain ⟨e, he, hi, hv, _, hsz⟩ := h.hlatest lid hls
      have hmem_l : lid ∈ allActiveSgIds st :=
        (mem_allActiveSgIds_iff st lid).mpr (Or.inr (Or.inr hls))
      have hnot_old : ∀ v < st.vCur, lid ∉ st.verSgs v := by
        intro v hv hvs
        have hnd := hnd_act
        simp only [allActiveSgIds_eq] at hnd
        rw [hls] at hnd
        exact (List.nodup_append.mp hnd).2.2 lid
          (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hvs⟩)))
          lid (by simp) rfl
      have hnot_cf : lid ∉ st.curFull := by
        intro hcf
        have hnd := hnd_act
        simp only [allActiveSgIds_eq] at hnd
        rw [hls] at hnd
        exact (List.nodup_append.mp hnd).2.2 lid (List.mem_append.mpr (Or.inr hcf))
          lid (by simp) rfl
      exact ⟨lid, e, st.nextSgId, st.freeSgIds, hi, hv, hsz,
        hact_lt lid hmem_l, le_rfl, h.hnext_bd, h.hfree_nd,
        fun hf => (hfree_disj lid hf).1 hmem_l,
        fun x hx => ⟨hx, fun hxeq => (hfree_disj lid (hxeq ▸ hx)).1 hmem_l⟩,
        hnot_old, hnot_cf, Or.inl ⟨rfl, he, rfl, rfl, hnx_eq⟩⟩
    | none =>
      have hal := allocSgId_spec h
      set r := allocSgId st
      have hnot_act : r.1 ∉ allActiveSgIds st := by simpa using hal.1
      have hnot_old : ∀ v < st.vCur, r.1 ∉ st.verSgs v := fun v hv hvs =>
        hnot_act ((mem_allActiveSgIds_iff st r.1).mpr (Or.inl ⟨v, hv, hvs⟩))
      have hnot_cf : r.1 ∉ st.curFull := fun hcf =>
        hnot_act ((mem_allActiveSgIds_iff st r.1).mpr (Or.inr (Or.inl hcf)))
      exact ⟨r.1, SubgroupEntry.empty w st.vCur, r.2.1, r.2.2,
        SubgroupEntry.inv_empty w st.vCur, rfl,
        by rw [SubgroupEntry.empty_idx, DynamicSubgroup.empty_size]; have := h.hw13; omega,
        hal.2.2.2.2.2.1, hal.2.2.2.2.2.2.1, hal.2.2.2.2.2.2.2.1,
        hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hnot_old, hnot_cf,
        Or.inr ⟨rfl, hal.2.1, rfl, rfl, rfl, rfl, by simpa using hal.2.2.2.2.2.2.2.2⟩⟩
  obtain ⟨sgId, e0, nextId', freeIds', he0_inv, he0_ver, he0_lt,
    hsg_lt, hnx_le, hnx_bd, hfr_nd, hsg_nfr, hfr_sub, hnot_old, hnot_cf, hcase⟩ := hpre
  obtain ⟨s, e1, hins, he1_inv, he1_ver, hs_none, he1_sz, he1_vals, he1_part⟩ :=
    SubgroupEntry.insertChain_spec he0_inv he0_lt hBu_bd
  have he1_ver_cur : e1.ver = st.vCur := he1_ver.trans he0_ver
  have hres_eq : insertIntoLatest st B_u B_w =
      let sgMap1 := Function.update st.sgMap sgId (some e1)
      let mem1 := Function.update (Function.update st.mem (dynSgIdAddr B_w) sgId)
        (dynSlotAddr B_w) s.val
      let verCnt1 := Function.update st.verChainCnt st.vCur (st.verChainCnt st.vCur + 1)
      if e1.idx.size = w then
        ({ st with
            mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
            latestSg := none, curFull := sgId :: st.curFull, verChainCnt := verCnt1 },
          sgId, s.val)
      else
        ({ st with
            mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
            latestSg := some sgId, verChainCnt := verCnt1 },
          sgId, s.val) := by
    simp only [insertIntoLatest_eq]
    rcases hcase with ⟨hls, hmap0, hnx, hfr, _⟩ | ⟨hls, _, h1, h2, h3, he0_emp, _⟩
    · rw [hls]; dsimp only; rw [hmap0]; dsimp only; rw [hins, hnx, hfr]
    · rw [hls]; dsimp only; rw [← h1, ← h2, ← h3, ← he0_emp, hins]
  rw [hres_eq]
  set sgMap1 := Function.update st.sgMap sgId (some e1)
  set mem1 := Function.update (Function.update st.mem (dynSgIdAddr B_w) sgId)
    (dynSlotAddr B_w) s.val
  set verCnt1 := Function.update st.verChainCnt st.vCur (st.verChainCnt st.vCur + 1)
  set st' : DynBlockState w :=
    if e1.idx.size = w then
      { st with
          mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
          latestSg := none, curFull := sgId :: st.curFull, verChainCnt := verCnt1 }
    else
      { st with
          mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
          latestSg := some sgId, verChainCnt := verCnt1 }
  have hst'_proj :
      st'.fullInit = st.fullInit ∧ st'.numBlocks = st.numBlocks ∧ st'.threshold = st.threshold ∧
      st'.initVal = st.initVal ∧ st'.useChain = st.useChain ∧ st'.bvBase = st.bvBase ∧
      st'.bvEnd = st.bvEnd ∧ st'.bv01 = st.bv01 ∧ st'.bv10 = st.bv10 ∧
      st'.verDict = st.verDict ∧ st'.vCur = st.vCur ∧ st'.verSgs = st.verSgs ∧
      st'.mem = mem1 ∧ st'.sgMap = sgMap1 ∧ st'.nextSgId = nextId' ∧
      st'.freeSgIds = freeIds' ∧ st'.verChainCnt = verCnt1 := by
    dsimp only [st']; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmem_sp := mem_update_sgSlot_spec st.mem B_w sgId s.val
  have hmem1_bd : ∀ a, mem1 a < 2 ^ w := fun a => by
    dsimp only [mem1]
    by_cases ha1 : a = dynSlotAddr B_w
    · rw [ha1, Function.update_self]; exact lt_trans s.isLt hw_lt
    · rw [Function.update_of_ne ha1]
      by_cases ha2 : a = dynSgIdAddr B_w
      · rw [ha2, Function.update_self]; exact lt_trans hsg_lt hnx_bd
      · rw [Function.update_of_ne ha2]; exact h.hmem_bd a
  have hchain_disj : ∀ sgId' e' (s' : Fin w) B_u', sgMap1 sgId' = some e' →
      e'.idx.vals s' = some B_u' →
      (sgId' = sgId ∧ s' = s ∧ B_u' = B_u ∧ e' = e1) ∨
      (∃ e0', st.sgMap sgId' = some e0' ∧ e0'.idx.vals s' = some B_u' ∧
        e'.ver = e0'.ver ∧ e'.partner s' = e0'.partner s') := by
    intro sgId' e' s' B_u' hsg' hv'
    dsimp only [sgMap1] at hsg'
    by_cases hid : sgId' = sgId
    · subst hid
      rw [Function.update_self] at hsg'; cases hsg'
      rw [he1_vals] at hv'
      by_cases hss : s' = s
      · subst hss; rw [Function.update_self] at hv'; cases hv'
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · rw [Function.update_of_ne hss] at hv'
        rcases hcase with ⟨_, hmap0, _, _, _⟩ | ⟨_, _, _, _, _, he0_emp, _⟩
        · right; refine ⟨e0, hmap0, hv', he1_ver, ?_⟩
          rw [he1_part, Function.update_of_ne hss]
        · rw [he0_emp] at hv'; simp [DynamicSubgroup.empty_vals] at hv'
    · rw [Function.update_of_ne hid] at hsg'
      exact Or.inr ⟨e', hsg', hv', rfl, rfl⟩
  have hflat_nd : ((List.range st.vCur).flatMap st.verSgs ++ st.curFull).Nodup := by
    have hnd := hnd_act; simp only [allActiveSgIds_eq] at hnd
    exact (List.nodup_append.mp hnd).1
  have hnot_flat : sgId ∉ (List.range st.vCur).flatMap st.verSgs ++ st.curFull := by
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, not_or, not_exists, not_and]
    exact ⟨hnot_old, hnot_cf⟩
  have hnd' : (allActiveSgIds st').Nodup := by
    simp only [allActiveSgIds_eq]
    dsimp only [st']; split_ifs
    · dsimp only; rw [Option.toList_none, List.append_nil]
      rw [List.nodup_append] at hflat_nd ⊢
      refine ⟨hflat_nd.1, List.nodup_cons.mpr ⟨hnot_cf, hflat_nd.2.1⟩, fun a ha b hb => ?_⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · intro hxeq; subst hxeq; exact hnot_flat (List.mem_append.mpr (Or.inl ha))
      · exact hflat_nd.2.2 a ha b hb
    · dsimp only
      rw [Option.toList_some, List.nodup_append]
      exact ⟨hflat_nd, List.nodup_singleton sgId, fun a ha b hb heq => by
        simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hnot_flat ha⟩
  have hmem_iff : ∀ id, id ∈ allActiveSgIds st' ↔ id = sgId ∨ id ∈ allActiveSgIds st := by
    intro id
    rw [mem_allActiveSgIds_iff, mem_allActiveSgIds_iff]
    dsimp only [st']; split_ifs
    · dsimp only; simp only [List.mem_cons, or_false]
      rcases hcase with ⟨hls, _, _, _, _⟩ | ⟨hls, _, _, _, _, _, _⟩
      · rw [hls]; simp only [Option.some.injEq]
        constructor
        · rintro (h1 | rfl | h2)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl h2))
        · rintro (rfl | h1 | h2 | h3)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h3.symm)
      · rw [hls]; simp only [reduceCtorEq, or_false]
        constructor
        · rintro (h1 | rfl | h2)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h2)
        · rintro (rfl | h1 | h2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
    · dsimp only; simp only [Option.some.injEq]
      rcases hcase with ⟨hls, _, _, _, _⟩ | ⟨hls, _, _, _, _, _, _⟩
      · rw [hls]; simp only [Option.some.injEq]
        constructor
        · rintro (h1 | h2 | h3)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inl h3.symm
        · rintro (rfl | h1 | h2 | h3)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
      · rw [hls]; simp only [reduceCtorEq, or_false]
        constructor
        · rintro (h1 | h2 | h3)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h3.symm
        · rintro (rfl | h1 | h2)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
  have hdom' : ∀ id, id ∈ allActiveSgIds st' ↔ (st'.sgMap id).isSome := by
    intro id
    rw [hmem_iff, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    dsimp only [sgMap1]
    by_cases hid : id = sgId
    · subst hid; simp
    · rw [Function.update_of_ne hid, ← hdom_act id]; simp [hid]
  have hact_lt' : ∀ id ∈ allActiveSgIds st', id < st'.nextSgId := by
    intro id hid
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rcases (hmem_iff id).mp hid with rfl | hold
    · exact hsg_lt
    · exact lt_of_lt_of_le (hact_lt id hold) hnx_le
  have hfr_disj' : ∀ id ∈ st'.freeSgIds, id ∉ allActiveSgIds st' ∧ id < st'.nextSgId := by
    intro id hid
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hid
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmem_iff]
    obtain ⟨hmem_old, hne_sg⟩ := hfr_sub id hid
    obtain ⟨hnot_old_act, hlt_old⟩ := hfree_disj id hmem_old
    exact ⟨fun hm => hm.elim hne_sg hnot_old_act, lt_of_lt_of_le hlt_old hnx_le⟩
  have htot_cnt : sgTotalCount st' =
      if st.latestSg.isSome then sgTotalCount st else sgTotalCount st + 1 := by
    simp only [sgTotalCount_eq]
    by_cases hfsz : e1.idx.size = w <;>
      rcases hcase with ⟨hls, _, _, _, _⟩ | ⟨hls, _, _, _, _, _, _⟩ <;>
      simp [st', hfsz, hls] <;> omega
  have hnx_eq' : st'.nextSgId = sgTotalCount st' + st'.freeSgIds.length := by
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htot_cnt]
    rcases hcase with ⟨hls, _, _, _, hnx⟩ | ⟨hls, _, _, _, _, _, hnx⟩ <;> simp [hls, hnx]
  have hold_list_eq : ∀ v < st.vCur,
      sgListChains sgMap1 (st.verSgs v) = sgListChains st.sgMap (st.verSgs v) ∧
      sgListMissing sgMap1 (st.verSgs v) = sgListMissing st.sgMap (st.verSgs v) := by
    intro v hv
    have hcongr : ∀ id ∈ st.verSgs v, sgMap1 id = st.sgMap id := fun id hid =>
      Function.update_of_ne (fun heq => hnot_old v hv (by rw [← heq]; exact hid)) _ _
    exact ⟨sgListChains_congr hcongr, sgListMissing_congr hcongr⟩
  have hcf_eq : sgListChains sgMap1 st.curFull = sgListChains st.sgMap st.curFull ∧
      sgListMissing sgMap1 st.curFull = sgListMissing st.sgMap st.curFull := by
    have hcongr : ∀ id ∈ st.curFull, sgMap1 id = st.sgMap id := fun id hid =>
      Function.update_of_ne (fun heq => hnot_cf (by rw [← heq]; exact hid)) _ _
    exact ⟨sgListChains_congr hcongr, sgListMissing_congr hcongr⟩
  have hold_ch : oldChains st' = oldChains st := by
    simp only [oldChains_eq]
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1,
      hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact Finset.sum_congr rfl fun v hv => (hold_list_eq v (Finset.mem_range.mp hv)).1
  have hcur_ch : curChains st' = curChains st + 1 := by
    simp only [curChains_eq]
    dsimp only [st']; split_ifs
    · rw [sgListChains_cons]
      rw [hcf_eq.1]; dsimp only [sgMap1]; rw [Function.update_self]; dsimp only; rw [he1_sz]
      rcases hcase with ⟨hls, hmap0, _, _, _⟩ | ⟨hls, _, _, _, _, he0_emp, _⟩
      · rw [hls]; dsimp only; rw [hmap0]; dsimp only; omega
      · rw [hls]; dsimp only; rw [he0_emp, SubgroupEntry.empty_idx, DynamicSubgroup.empty_size]
        omega
    · dsimp only
      rw [hcf_eq.1]; dsimp only [sgMap1]; rw [Function.update_self]; dsimp only; rw [he1_sz]
      rcases hcase with ⟨hls, hmap0, _, _, _⟩ | ⟨hls, _, _, _, _, he0_emp, _⟩
      · rw [hls]; dsimp only; rw [hmap0]; dsimp only; omega
      · rw [hls]; dsimp only; rw [he0_emp, SubgroupEntry.empty_idx, DynamicSubgroup.empty_size]
  have hmiss : sgMissingSlots st' = sgMissingSlots st := by
    simp only [sgMissingSlots_eq]
    have hsum : (Finset.range st.vCur).sum (fun v => sgListMissing sgMap1 (st.verSgs v)) =
        (Finset.range st.vCur).sum (fun v => sgListMissing st.sgMap (st.verSgs v)) :=
      Finset.sum_congr rfl fun v hv => (hold_list_eq v (Finset.mem_range.mp hv)).2
    dsimp only [st']; split_ifs with hfull_sz
    · rw [sgListMissing_cons]
      rw [hsum, hcf_eq.2]; dsimp only [sgMap1]
      rw [Function.update_self]; dsimp only; rw [hfull_sz, Nat.sub_self]; omega
    · dsimp only; rw [hsum, hcf_eq.2]
  have hgold : sgGoldNum st' = sgGoldNum st + st.vCur := by
    simp only [sgGoldNum_eq]
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1,
      hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcur_ch]
    have hsum : (Finset.range st.vCur).sum (fun v => v * sgListChains sgMap1 (st.verSgs v)) =
        (Finset.range st.vCur).sum (fun v => v * sgListChains st.sgMap (st.verSgs v)) :=
      Finset.sum_congr rfl fun v hv => by rw [(hold_list_eq v (Finset.mem_range.mp hv)).1]
    rw [hsum, Nat.mul_add, Nat.mul_one]; omega
  have hod : oldDrainQ st' = oldDrainQ st := by
    have hsub : oldSubgroups st' = oldSubgroups st :=
      oldSubgroups_congr hst'_proj.2.2.2.2.2.2.2.2.2.2.1
        (fun v _ => congrFun hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1 v)
    simp only [oldDrainQ_eq, hsub, headOldSize_eq]
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1,
      hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
    | none => rfl
    | some v =>
      dsimp only
      obtain ⟨_, hv, _, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur v hfv
      cases hvl : st.verSgs v with
      | nil => rfl
      | cons hd rest =>
        dsimp only [sgMap1]
        have hne : hd ≠ sgId := fun heq => hnot_old v (by omega) (by rw [hvl, heq]; simp)
        rw [Function.update_of_ne hne]
  have hver_sgs' : ∀ v < st'.vCur,
      st'.verChainCnt v = sgListChains st'.sgMap (st'.verSgs v) ∧
      ∀ id ∈ st'.verSgs v, ∃ e, st'.sgMap id = some e ∧ e.Inv ∧ e.ver = v ∧ 0 < e.idx.size := by
    intro v hv
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1] at hv
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (hold_list_eq v hv).1]
    dsimp only [verCnt1]
    rw [Function.update_of_ne (ne_of_lt hv)]
    obtain ⟨hc, hm⟩ := h.hver_sgs v hv
    refine ⟨by simpa using hc, fun id hid => ?_⟩
    have hne : id ≠ sgId := fun heq => hnot_old v hv (by rw [← heq]; exact hid)
    dsimp only [sgMap1]; rw [Function.update_of_ne hne]
    exact hm id hid
  have hcur_full' : ∀ id ∈ st'.curFull,
      ∃ e, st'.sgMap id = some e ∧ e.Inv ∧ e.ver = st'.vCur ∧ e.idx.size = w := by
    intro id hid
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    dsimp only [st'] at hid
    split_ifs at hid with hfsz
    · simp only [List.mem_cons] at hid
      rcases hid with rfl | hmem
      · exact ⟨e1, by simp [sgMap1], he1_inv, he1_ver_cur, hfsz⟩
      · have hne : id ≠ sgId := fun heq => hnot_cf (by rw [← heq]; exact hmem)
        dsimp only [sgMap1]; rw [Function.update_of_ne hne]
        exact h.hcur_full id hmem
    · have hne : id ≠ sgId := fun heq => hnot_cf (by rw [← heq]; exact hid)
      dsimp only [sgMap1]; rw [Function.update_of_ne hne]
      exact h.hcur_full id hid
  have hlatest' : ∀ lid, st'.latestSg = some lid →
      ∃ e, st'.sgMap lid = some e ∧ e.Inv ∧ e.ver = st'.vCur ∧ 0 < e.idx.size ∧ e.idx.size < w := by
    intro lid hls'
    rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    by_cases hfsz : e1.idx.size = w
    · simp [st', hfsz] at hls'
    · simp only [st', hfsz, ↓reduceIte, Option.some.injEq] at hls'; subst hls'
      exact ⟨e1, by simp [sgMap1], he1_inv, he1_ver_cur, by omega, by omega⟩
  have hwf_if : st.mem (dynBlockLayout.ptrAddr B_w) = B_u →
      st.mem (dynBlockLayout.ptrAddr B_u) = B_w → SgStoreInv w st' maxBu none 0 := by
    intro hptrW hptrU
    refine
      { huc := hst'_proj.2.2.2.2.1.trans h.huc,
        hfull := hst'_proj.1.trans h.hfull,
        ht_le := by rw [hst'_proj.2.2.1]; exact h.ht_le,
        hw13 := h.hw13, hmax_bd := h.hmax_bd,
        hmem_bd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmem1_bd,
        hbv_base := by rw [hst'_proj.2.2.2.2.2.1, hst'_proj.2.2.1]; exact h.hbv_base,
        hbv_end := by rw [hst'_proj.2.2.2.2.2.2.1, hst'_proj.2.1]; exact h.hbv_end,
        hvd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.1]; exact h.hvd,
        hnd_all := by simpa using hnd', hdom := by simpa using hdom',
        hfree_nd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfr_nd,
        hfree_disj := by simpa using hfr_disj', hact_lt := by simpa using hact_lt',
        hnext_eq := by simpa using hnx_eq',
        hnext_bd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnx_bd,
        hver_hi := by
          rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1]
          exact h.hver_hi,
        hcnt_hi := fun v hv => by
          rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1] at hv
          rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          dsimp only [verCnt1]; rw [Function.update_of_ne (ne_of_gt hv)]; exact h.hcnt_hi v hv,
        hver_sgs := fun v hv => let ⟨hc, hm⟩ := hver_sgs' v hv; ⟨by simpa using hc, hm⟩,
        hcur_cnt := by
          rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
          dsimp only [verCnt1]; rw [Function.update_self, h.hcur_cnt, hcur_ch],
        hcur_full := hcur_full', hlatest := hlatest',
        hextra := fun _ he => by simp at he,
        hwf := fun sgId' e' s' B_u' hsg' hv' => by
          rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsg'
          rw [hst'_proj.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hst'_proj.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.1,
            hst'_proj.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.1,
            hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have hlive_eq : ∀ ver blk, isChainLive st' ver blk = isChainLive st ver blk :=
            fun ver blk => by
              simp only [isChainLive_eq]
              rw [hst'_proj.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.1]
          rw [hlive_eq]
          rcases hchain_disj sgId' e' s' B_u' hsg' hv' with
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨e0', hsg0, hv0, hev0, hpart0⟩
          · rw [he1_part, Function.update_self]
            refine ⟨hBw_lt, hmem_sp.1, hmem_sp.2.1, fun B_u2 h1 h2 h3 => ?_,
              fun sgId2 e2 s2 B_u2 hsg2 hv2 hp2 => ?_, fun _ => ?_⟩
            · dsimp only [mem1]; rw [hmem_sp.2.2.1]; exact hBw_nbv10 B_u2 h1 h2 h3
            · rcases hchain_disj sgId2 e2 s2 B_u2 hsg2 hv2 with
                ⟨rfl, rfl, _, _⟩ | ⟨e02, hsg02, hv02, _, hp02⟩
              · exact ⟨rfl, rfl⟩
              · rw [hp02] at hp2; exact absurd hp2 (hBw_nsg sgId2 e02 s2 B_u2 hsg02 hv02)
            · refine ⟨hBu_ge, hBu_lt, by dsimp only [mem1]; rw [hmem_sp.2.2.1]; exact hptrW,
                by dsimp only [mem1]; rw [hmem_sp.2.2.1]; exact hptrU, hBu_nbv,
                fun sgId2 e2 s2 hsg2 hv2 hl2 => ?_⟩
              rw [hlive_eq] at hl2
              rcases hchain_disj sgId2 e2 s2 B_u' hsg2 hv2 with
                ⟨rfl, rfl, _, _⟩ | ⟨e02, hsg02, hv02, hev02, _⟩
              · exact ⟨rfl, rfl⟩
              · rw [hev02] at hl2
                exact absurd hl2 (by rw [hBu_nlive sgId2 e02 s2 hsg02 hv02]; decide)
          · have hw0 := h.hwf sgId' e0' s' B_u' hsg0 hv0
            have hneBw : e0'.partner s' ≠ B_w := hBw_nsg sgId' e0' s' B_u' hsg0 hv0
            rw [hpart0, hev0]
            refine ⟨hw0.1, (hmem_sp.2.2.2.2.1 _ hneBw).1.trans hw0.2.1,
              (hmem_sp.2.2.2.2.1 _ hneBw).2.trans hw0.2.2.1, fun B_u2 h1 h2 h3 => ?_,
              fun sgId2 e2 s2 B_u2 hsg2 hv2 hp2 => ?_, fun hlive => ?_⟩
            · dsimp only [mem1]; rw [hmem_sp.2.2.1]; exact hw0.2.2.2.1 B_u2 h1 h2 h3
            · rcases hchain_disj sgId2 e2 s2 B_u2 hsg2 hv2 with
                ⟨rfl, rfl, _, rfl⟩ | ⟨e02, hsg02, hv02, _, hp02⟩
              · rw [he1_part, Function.update_self] at hp2; exact absurd hp2.symm hneBw
              · rw [hp02] at hp2; exact hw0.2.2.2.2.1 sgId2 e02 s2 B_u2 hsg02 hv02 hp2
            · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0.2.2.2.2.2 hlive
              refine ⟨h1, h2, by dsimp only [mem1]; rw [hmem_sp.2.2.1]; exact h3,
                by dsimp only [mem1]; rw [hmem_sp.2.2.1]; exact h4, h5,
                fun sgId2 e2 s2 hsg2 hv2 hl2 => ?_⟩
              rw [hlive_eq] at hl2
              rcases hchain_disj sgId2 e2 s2 B_u' hsg2 hv2 with
                ⟨rfl, rfl, hBu_eq, _⟩ | ⟨e02, hsg02, hv02, hev02, _⟩
              · subst hBu_eq
                exact absurd hlive (by rw [hBu_nlive sgId' e0' s' hsg0 hv0]; decide)
              · rw [hev02] at hl2
                exact h6 sgId2 e02 s2 hsg02 hv02 hl2 }
  have hst'_res : (if e1.idx.size = w then
      ({ st with
          mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
          latestSg := none, curFull := sgId :: st.curFull, verChainCnt := verCnt1 },
        sgId, s.val)
    else
      ({ st with
          mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
          latestSg := some sgId, verChainCnt := verCnt1 },
        sgId, s.val)) = (st', sgId, s.val) := by
    dsimp only [st']; split_ifs <;> rfl
  rw [hst'_res]
  exact
    { hfull := hst'_proj.1, hN := hst'_proj.2.1, ht := hst'_proj.2.2.1,
      hinit := hst'_proj.2.2.2.1, huc := hst'_proj.2.2.2.2.1,
      hbb := hst'_proj.2.2.2.2.2.1, hbe := hst'_proj.2.2.2.2.2.2.1,
      hbv01 := hst'_proj.2.2.2.2.2.2.2.1, hbv10 := hst'_proj.2.2.2.2.2.2.2.2.1,
      hvd := hst'_proj.2.2.2.2.2.2.2.2.2.1, hvc := hst'_proj.2.2.2.2.2.2.2.2.2.2.1,
      hvs := hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1, hmem := hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hslot := ⟨s, rfl, e1, by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [sgMap1],
        he1_inv, he1_ver_cur, by rw [he1_vals, Function.update_self],
        by rw [he1_part, Function.update_self],
        fun sgId' e' s' B_u' hsg' hv' => by
          rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hsg'
          exact hchain_disj sgId' e' s' B_u' hsg' hv'⟩,
      hold_entries := fun sgId' e0' s' B_u' hsg0 hv0 => by
        rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp only [sgMap1]
        by_cases hid : sgId' = sgId
        · subst hid
          rcases hcase with ⟨_, hmap0, _⟩ | ⟨_, hmap0, _⟩
          · rw [hmap0] at hsg0; cases hsg0
            have hns : s' ≠ s := fun heq => by subst heq; rw [hs_none] at hv0; simp at hv0
            exact ⟨e1, Function.update_self _ _ _,
              by rw [he1_vals, Function.update_of_ne hns]; exact hv0,
              he1_ver, by rw [he1_part, Function.update_of_ne hns]⟩
          · rw [hmap0] at hsg0; simp at hsg0
        · exact ⟨e0', by rw [Function.update_of_ne hid]; exact hsg0, hv0, rfl, rfl⟩,
      hnd_all := hnd', hdom := hdom',
      hfree_nd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hfr_nd,
      hfree_disj := hfr_disj', hact_lt := hact_lt', hnext_eq := hnx_eq',
      hnext_bd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hnx_bd,
      hver_hi := by
        rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.1]
        exact h.hver_hi,
      hcnt_hi := fun v hv => by
        rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1] at hv
        rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        dsimp only [verCnt1]; rw [Function.update_of_ne (ne_of_gt hv)]; exact h.hcnt_hi v hv,
      hver_sgs := hver_sgs',
      hcur_cnt := by
        rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        dsimp only [verCnt1]; rw [Function.update_self, h.hcur_cnt, hcur_ch],
      hcur_full := hcur_full', hlatest := hlatest',
      hmem_bd := by rw [hst'_proj.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmem1_bd,
      hold_ch := hold_ch, hcur_ch := hcur_ch,
      htot_ch := by simp only [sgTotalChains_eq]; rw [hold_ch, hcur_ch]; omega,
      hmiss := hmiss, hgold := hgold, hod := hod,
      hbv01_cnt := by
        simp only [activeBv01Count_eq]; rw [hst'_proj.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.1,
          hst'_proj.2.2.2.2.2.2.2.1, hst'_proj.2.2.1],
      hbv10_cnt := by
        simp only [activeBv10Count_eq]; rw [hst'_proj.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.1,
          hst'_proj.2.2.2.2.2.2.2.2.1, hst'_proj.2.2.1],
      hfree := by
        simp only [dynFreeBlocks_eq, activeBv01Count_eq]; rw [hst'_proj.2.1, hst'_proj.2.2.1,
          hst'_proj.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.1, hst'_proj.2.2.2.2.2.2.2.1],
      hinv_of_ptrs := hwf_if }

/-! ## Section 3: `oldDrainQ` Update Helpers for `deleteFromSg` -/

theorem headOldSize_le_w {w : ℕ} {st : DynBlockState w}
    (hall : ∀ u < st.vCur, ∀ id ∈ st.verSgs u,
      ∀ e, st.sgMap id = some e → e.idx.size ≤ w) :
    headOldSize st ≤ w := by
  simp only [headOldSize_eq]
  cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
  | none => exact Nat.zero_le _
  | some u =>
    dsimp only
    obtain ⟨_, hu, _, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur u hfv
    cases hul : st.verSgs u with
    | nil => exact Nat.zero_le _
    | cons hd _ =>
      dsimp only
      cases hsg : st.sgMap hd with
      | none => exact Nat.zero_le _
      | some e => exact hall u (by omega) hd (by rw [hul]; simp) e hsg

theorem oldDrainQ_after_verSgs_erase {w : ℕ} {st st' : DynBlockState w}
    {v sgId : ℕ} (hvc : st'.vCur = st.vCur) (hv : v < st.vCur)
    (hvs : st'.verSgs = Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)))
    (hsg_other : ∀ id, id ≠ sgId → st'.sgMap id = st.sgMap id)
    (hsg_none : st'.sgMap sgId = none)
    (hmem : sgId ∈ st.verSgs v) (hnd_v : (st.verSgs v).Nodup)
    (hsz_le : ∀ u < st.vCur, ∀ id ∈ st.verSgs u, ∃ e, st.sgMap id = some e ∧ 0 < e.idx.size ∧
      e.idx.size ≤ w) :
    oldDrainQ st' ≤ oldDrainQ st ∧
    (firstNonEmptyVer st.verSgs 0 st.vCur = some v → (st.verSgs v).head? = some sgId →
      oldDrainQ st' + 1 ≤ oldDrainQ st) := by
  have hold_eq : oldSubgroups st' + 1 = oldSubgroups st := by
    simp only [oldSubgroups_eq]
    rw [hvc, hvs]
    have hm := Finset.mem_range.mpr hv
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, Function.update_self]
    have hrest : (Finset.range st.vCur |>.erase v).sum (fun u =>
        (Function.update st.verSgs v (listEraseOne sgId (st.verSgs v)) u).length) =
        (Finset.range st.vCur |>.erase v).sum (fun u => (st.verSgs u).length) :=
      Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
    rw [hrest, ← listEraseOne_length_mem hmem]; omega
  have hhd_le' : headOldSize st' ≤ w := by
    refine headOldSize_le_w fun u hu id hid e he => ?_
    rw [hvc] at hu; rw [hvs] at hid
    by_cases hids : id = sgId
    · subst hids; rw [hsg_none] at he; simp at he
    · rw [hsg_other id hids] at he
      by_cases huv : u = v
      · subst huv; rw [Function.update_self] at hid
        obtain ⟨e0, he0, _, hle⟩ := hsz_le u hu id ((listEraseOne_mem_iff hnd_v).mp hid).1
        rw [he0] at he; cases he; exact hle
      · rw [Function.update_of_ne huv] at hid
        obtain ⟨e0, he0, _, hle⟩ := hsz_le u hu id hid
        rw [he0] at he; cases he; exact hle
  have hhd_pos : 0 < headOldSize st := by
    cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
    | none =>
      have h0 := (oldSubgroups_eq_zero_iff st).mpr hfv
      omega
    | some u =>
      obtain ⟨_, hu, hne, _⟩ := firstNonEmptyVer_some_spec st.verSgs 0 st.vCur u hfv
      cases hul : st.verSgs u with
      | nil => exact absurd hul hne
      | cons hd _ =>
        obtain ⟨e, he, hpos, _⟩ := hsz_le u (by omega) hd (by rw [hul]; simp)
        simp only [headOldSize_eq]; rw [hfv]; dsimp only; rw [hul]; dsimp only; rw [he]; exact hpos
  simp only [oldDrainQ_eq]
  have hne0 : oldSubgroups st ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  split_ifs with h0'
  · exact ⟨Nat.zero_le _, fun _ _ => by omega⟩
  · have hmul : (oldSubgroups st - 1) * w = (oldSubgroups st' - 1) * w + w := by
      have : oldSubgroups st - 1 = (oldSubgroups st' - 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, fun _ _ => by omega⟩

theorem oldDrainQ_after_verSgs_dec {w : ℕ} {st st' : DynBlockState w}
    {v sgId : ℕ} {e e1 : SubgroupEntry w} (hvc : st'.vCur = st.vCur)
    (hvs : st'.verSgs = st.verSgs)
    (hsg_old : st.sgMap sgId = some e) (hsg_new : st'.sgMap sgId = some e1)
    (hsg_other : ∀ id, id ≠ sgId → st'.sgMap id = st.sgMap id)
    (hsz : e1.idx.size + 1 = e.idx.size) :
    oldDrainQ st' ≤ oldDrainQ st ∧
    (firstNonEmptyVer st.verSgs 0 st.vCur = some v → (st.verSgs v).head? = some sgId →
      oldDrainQ st' + 1 ≤ oldDrainQ st) := by
  have hold_eq : oldSubgroups st' = oldSubgroups st := by
    simp only [oldSubgroups_eq]; rw [hvc, hvs]
  have hhd_le : headOldSize st' ≤ headOldSize st := by
    simp only [headOldSize_eq]; rw [hvc, hvs]
    cases hfv : firstNonEmptyVer st.verSgs 0 st.vCur with
    | none => exact le_rfl
    | some u =>
      dsimp only
      cases hul : st.verSgs u with
      | nil => exact le_rfl
      | cons hd _ =>
        dsimp only
        by_cases hhd : hd = sgId
        · subst hhd; rw [hsg_new, hsg_old]; dsimp only; omega
        · rw [hsg_other hd hhd]
  refine ⟨by simp only [oldDrainQ_eq]; rw [hold_eq]; split_ifs <;> omega, fun hfv hhead => ?_⟩
  have hne0 : oldSubgroups st ≠ 0 := by
    intro h0; have := (oldSubgroups_eq_zero_iff st).mp h0; rw [hfv] at this; simp at this
  have hhd_dec : headOldSize st' + 1 = headOldSize st := by
    simp only [headOldSize_eq]; rw [hvc, hvs, hfv]; dsimp only
    cases hul : st.verSgs v with
    | nil => rw [hul] at hhead; simp at hhead
    | cons hd _ =>
      dsimp only
      rw [hul] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead; rw [hsg_new, hsg_old]; exact hsz
  simp only [oldDrainQ_eq]; rw [hold_eq]; simp only [hne0, ↓reduceIte]; omega

end Papers.arxiv_1803_09675
