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

public import Papers.arxiv_1803_09675.DynamicBlockClean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Purification Potential, List Helpers, and Single-Chain Drain Step (`DynamicBlockPurBase`)

This module provides the shared purification potential functions, subgroup-list inventory lemmas,
and the single-chain transfer specification `drainSgIntoVer_one_step` used by both
`DynamicBlockPurDrain` (`drainSgIntoVer_spec`) and `DynamicBlockPurRelink` (`purifyRelinkKeep_spec`,
`purifyRelinkDst_spec`).

## Main definitions

* `extraSgMissing`, `effChains`, `effMissing`, `effGoldNum`, `dstHalfFlag`, `purPotNoGold`.

## Main results

* `purPotNoGold_none_add_gold`, `purPotNoGold_cleanInvalid_le`.
* `sgListChains_update_not_mem`, `sgListMissing_update_not_mem`, `sgListChains_listEraseOne`,
  `sgListMissing_listEraseOne`, `verSgs_nodup`, `verSgs_disj`, `nodup_flatMap_cons_update`.
* `drainSgIntoVer_one_step`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Purification Potential Helpers -/

/-- Effective missing slots across a floating purification buffer `dstOpt`. -/
@[expose] def extraSgMissing {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w))
    (extra : Option ℕ) : ℕ :=
  match extra with
  | none => 0
  | some did => match sgMap did with | none => 0 | some de => w - de.idx.size

/-- Formula for `extraSgMissing`. -/
theorem extraSgMissing_eq {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) (extra : Option ℕ) :
    extraSgMissing sgMap extra =
      match extra with
      | none => 0
      | some did => match sgMap did with | none => 0 | some de => w - de.idx.size := rfl

/-- With no floating buffer, `extraSgMissing = 0`. -/
@[simp] theorem extraSgMissing_none {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) :
    extraSgMissing sgMap none = 0 := rfl

/-- Formula for `extraSgMissing` on `some did`. -/
theorem extraSgMissing_some {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) (did : ℕ) :
    extraSgMissing sgMap (some did) =
      match sgMap did with | none => 0 | some de => w - de.idx.size := rfl

/-- Total chains across `S` plus the optional floating buffer `dstOpt`. -/
@[expose] def effChains {w : ℕ} (st : DynBlockState w) (dstOpt : Option ℕ) : ℕ :=
  sgTotalChains st + extraSgChains st.sgMap dstOpt

/-- Formula for `effChains`. -/
theorem effChains_eq {w : ℕ} (st : DynBlockState w) (dstOpt : Option ℕ) :
    effChains st dstOpt = sgTotalChains st + extraSgChains st.sgMap dstOpt := rfl

/-- Total missing slots across non-latest subgroups of `S` plus `dstOpt`. -/
@[expose] def effMissing {w : ℕ} (st : DynBlockState w) (dstOpt : Option ℕ) : ℕ :=
  sgMissingSlots st + extraSgMissing st.sgMap dstOpt

/-- Formula for `effMissing`. -/
theorem effMissing_eq {w : ℕ} (st : DynBlockState w) (dstOpt : Option ℕ) :
    effMissing st dstOpt = sgMissingSlots st + extraSgMissing st.sgMap dstOpt := rfl

/-- Gold-coin numerator across `S` plus `v' * extraSgChains`. -/
@[expose] def effGoldNum {w : ℕ} (st : DynBlockState w) (v' : ℕ) (dstOpt : Option ℕ) : ℕ :=
  sgGoldNum st + v' * extraSgChains st.sgMap dstOpt

/-- Formula for `effGoldNum`. -/
theorem effGoldNum_eq {w : ℕ} (st : DynBlockState w) (v' : ℕ) (dstOpt : Option ℕ) :
    effGoldNum st v' dstOpt = sgGoldNum st + v' * extraSgChains st.sgMap dstOpt := rfl

/-- 1-bit half-full flag potential on `dstOpt` paying for overflow drains (`k₁ + k₂ > w`). -/
@[expose] def dstHalfFlag {w : ℕ} (st : DynBlockState w) (dstOpt : Option ℕ) : ℕ :=
  match dstOpt with
  | none => 0
  | some did => match st.sgMap did with
    | none => 0
    | some de => if w / 2 < de.idx.size then 20 * w else 0

/-- Formula for `dstHalfFlag`. -/
theorem dstHalfFlag_eq {w : ℕ} (st : DynBlockState w) (dstOpt : Option ℕ) :
    dstHalfFlag st dstOpt =
      match dstOpt with
      | none => 0
      | some did => match st.sgMap did with
        | none => 0
        | some de => if w / 2 < de.idx.size then 20 * w else 0 := rfl

/-- With no floating buffer, `dstHalfFlag = 0`. -/
@[simp] theorem dstHalfFlag_none {w : ℕ} (st : DynBlockState w) :
    dstHalfFlag st none = 0 := rfl

/-- Formula for `dstHalfFlag` on `some did`. -/
theorem dstHalfFlag_some {w : ℕ} (st : DynBlockState w) (did : ℕ) :
    dstHalfFlag st (some did) =
      match st.sgMap did with
      | none => 0
      | some de => if w / 2 < de.idx.size then 20 * w else 0 := rfl

/-- Purification potential excluding the integer-divided gold-coin term (so `purify_gold_pays`
can be applied once on the total gold-coin drop across `v' .. 2 * w - 1`). -/
@[expose] def purPotNoGold (w : ℕ) (st : DynBlockState w) (dstOpt : Option ℕ) : ℕ :=
  40 * activeBv10Count st +
  120 * effChains st dstOpt +
  40 * effMissing st dstOpt +
  40 * st.vCur +
  6 * bitsetPopcount st.verDict.R w +
  dstHalfFlag st dstOpt +
  if dstOpt.isNone then 1 else 0

/-- Formula for `purPotNoGold`. -/
theorem purPotNoGold_eq (w : ℕ) (st : DynBlockState w) (dstOpt : Option ℕ) :
    purPotNoGold w st dstOpt =
      40 * activeBv10Count st + 120 * effChains st dstOpt + 40 * effMissing st dstOpt +
      40 * st.vCur + 6 * bitsetPopcount st.verDict.R w + dstHalfFlag st dstOpt +
      if dstOpt.isNone then 1 else 0 := rfl

theorem purPotNoGold_none_add_gold (w v' : ℕ) (st : DynBlockState w) :
    purPotNoGold w st none + 40 * ((6 * effGoldNum st v' none) / w) = dynBlockPot w st + 1 := by
  simp only [purPotNoGold_eq, effChains_eq, effMissing_eq, effGoldNum_eq, extraSgChains_none,
    extraSgMissing_none, dstHalfFlag_none, dynBlockPot_eq, Option.isNone_none, ↓reduceIte,
    Nat.mul_zero, Nat.add_zero]
  omega

theorem purPotNoGold_cleanInvalid_le {w maxBu v' : ℕ} {dstOpt : Option ℕ}
    {st st' : DynBlockState w} {sgId bound d : ℕ} {e : SubgroupEntry w}
    (h : SgStoreInv w st maxBu dstOpt v') (hact : sgId ∈ allActiveSgIds st)
    (hlt : e.ver < st.vCur)
    (hc : CleanInvalidPost w maxBu dstOpt v' st sgId bound e st' d) :
    purPotNoGold w st' dstOpt + 80 * d ≤ purPotNoGold w st dstOpt ∧
    effGoldNum st' v' dstOpt + d * e.ver = effGoldNum st v' dstOpt := by
  have hdst_eq : ∀ did, dstOpt = some did → st'.sgMap did = st.sgMap did := fun did hd => by
    have hne : did ≠ sgId := by
      intro heq; subst heq
      exact (List.nodup_append.mp h.hnd_all).2.2 did hact did (by simp [hd]) rfl
    exact hc.hsg_other did hne
  have hex_c : extraSgChains st'.sgMap dstOpt = extraSgChains st.sgMap dstOpt := by
    cases hd : dstOpt with
    | none => rfl
    | some did => simp only [extraSgChains_eq, hdst_eq did hd]
  have hex_m : extraSgMissing st'.sgMap dstOpt = extraSgMissing st.sgMap dstOpt := by
    cases hd : dstOpt with
    | none => rfl
    | some did => simp only [extraSgMissing, hdst_eq did hd]
  have hflag : dstHalfFlag st' dstOpt = dstHalfFlag st dstOpt := by
    cases hd : dstOpt with
    | none => rfl
    | some did => simp only [dstHalfFlag, hdst_eq did hd]
  have htot := hc.htot
  have hmiss := hc.hmiss
  simp only [hlt, ↓reduceIte] at hmiss
  have hgold := hc.hgold
  refine ⟨?_, ?_⟩
  · unfold purPotNoGold effChains effMissing
    rw [hc.hbv10_cnt, hex_c, hex_m, hc.hvc, hc.hvd, hflag]
    omega
  · unfold effGoldNum
    rw [hex_c]; omega

/-! ## Section 2: Shared Subgroup-List Inventory Helpers -/

theorem sgListChains_update_not_mem {w : ℕ} {m : ℕ → Option (SubgroupEntry w)}
    {l : List ℕ} {id : ℕ} (hnm : id ∉ l) (val : Option (SubgroupEntry w)) :
    sgListChains (Function.update m id val) l = sgListChains m l :=
  sgListChains_congr fun _ hx => Function.update_of_ne (fun h => by subst h; exact hnm hx) _ _

theorem sgListMissing_update_not_mem {w : ℕ} {m : ℕ → Option (SubgroupEntry w)}
    {l : List ℕ} {id : ℕ} (hnm : id ∉ l) (val : Option (SubgroupEntry w)) :
    sgListMissing (Function.update m id val) l = sgListMissing m l :=
  sgListMissing_congr fun _ hx => Function.update_of_ne (fun h => by subst h; exact hnm hx) _ _

theorem sgListChains_listEraseOne {w : ℕ} {m : ℕ → Option (SubgroupEntry w)}
    {l : List ℕ} (hnd : l.Nodup) {id : ℕ} (hmem : id ∈ l) {e : SubgroupEntry w}
    (hsg : m id = some e) :
    sgListChains m (listEraseOne id l) + e.idx.size = sgListChains m l := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rw [listEraseOne_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · subst ha; simp [hsg, Nat.add_comm]
    · simp only [ha, ↓reduceIte, sgListChains_cons]
      have hrec := ih hnd' (hmem.resolve_left (Ne.symm ha))
      omega

theorem sgListMissing_listEraseOne {w : ℕ} {m : ℕ → Option (SubgroupEntry w)}
    {l : List ℕ} (hnd : l.Nodup) {id : ℕ} (hmem : id ∈ l) {e : SubgroupEntry w}
    (hsg : m id = some e) :
    sgListMissing m (listEraseOne id l) + (w - e.idx.size) = sgListMissing m l := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rw [listEraseOne_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · subst ha; simp [hsg, Nat.add_comm]
    · simp only [ha, ↓reduceIte, sgListMissing_cons]
      have hrec := ih hnd' (hmem.resolve_left (Ne.symm ha))
      omega

theorem verSgs_nodup {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) {v : ℕ} (hv : v < st.vCur) :
    (st.verSgs v).Nodup := by
  have hnd := h.hnd_all
  simp only [allActiveSgIds_eq] at hnd
  have h1 := ((List.nodup_append.mp ((List.nodup_append.mp ((List.nodup_append.mp hnd).1)).1)).1)
  exact (List.nodup_flatMap.mp h1).1 v (List.mem_range.mpr hv)

theorem verSgs_disj {w maxBu extraVer : ℕ} {extra : Option ℕ} {st : DynBlockState w}
    (h : SgStoreInv w st maxBu extra extraVer) {u v id : ℕ}
    (hu : u < st.vCur) (hv : v < st.vCur) (hne : u ≠ v) (hmem : id ∈ st.verSgs v) :
    id ∉ st.verSgs u := by
  intro hmu
  have hnd := h.hnd_all
  simp only [allActiveSgIds_eq] at hnd
  have h1 := ((List.nodup_append.mp ((List.nodup_append.mp ((List.nodup_append.mp hnd).1)).1)).1)
  have hdis := (List.nodup_flatMap.mp h1).2
  have hrel : ∀ i j (hi : i < (List.range st.vCur).length)
      (hj : j < (List.range st.vCur).length), i < j →
      List.Disjoint (st.verSgs (List.range st.vCur)[i])
        (st.verSgs (List.range st.vCur)[j]) :=
    List.pairwise_iff_getElem.mp hdis
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd := hrel u v (by simpa using hu) (by simpa using hv) hlt
    simp only [List.getElem_range] at hd
    exact hd hmu hmem
  · have hd := hrel v u (by simpa using hv) (by simpa using hu) hgt
    simp only [List.getElem_range] at hd
    exact hd hmem hmu

theorem nodup_flatMap_cons_update {f : ℕ → List ℕ} {n v' did : ℕ}
    (hv' : v' < n) (hnd : ((List.range n).flatMap f).Nodup)
    (hnm : did ∉ (List.range n).flatMap f) :
    ((List.range n).flatMap (Function.update f v' (did :: f v'))).Nodup := by
  have hfm := List.nodup_flatMap.mp hnd
  refine List.nodup_flatMap.mpr ⟨fun u hu => ?_, ?_⟩
  · by_cases huv : u = v'
    · subst huv
      rw [Function.update_self]
      refine List.nodup_cons.mpr ⟨fun hmem => hnm (List.mem_flatMap.mpr ⟨u, hu, hmem⟩),
        hfm.1 u hu⟩
    · rw [Function.update_of_ne huv]; exact hfm.1 u hu
  · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have horig := List.pairwise_iff_getElem.mp hfm.2 i j hi hj hij
    simp only [List.getElem_range] at horig ⊢
    intro x hxi hxj
    by_cases hiv : i = v'
    · subst hiv
      have hjv : j ≠ i := by omega
      rw [Function.update_self, List.mem_cons] at hxi
      rw [Function.update_of_ne hjv] at hxj
      rcases hxi with rfl | hxi
      · exact hnm (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by simpa using hj), hxj⟩)
      · exact horig hxi hxj
    · by_cases hjv : j = v'
      · subst hjv
        rw [Function.update_of_ne hiv] at hxi
        rw [Function.update_self, List.mem_cons] at hxj
        rcases hxj with rfl | hxj
        · exact hnm (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by simpa using hi), hxi⟩)
        · exact horig hxi hxj
      · rw [Function.update_of_ne hiv] at hxi
        rw [Function.update_of_ne hjv] at hxj
        exact horig hxi hxj

/-! ## Section 3: Single-Element Transfer Step for `drainSgIntoVer` -/

/-- Helper computing the `(dstId, dstE, nextId', freeIds')` destination tuple inside
`drainSgIntoVer`. -/
@[expose] def drainPickDst {w : ℕ} (v' : ℕ) (st1 : DynBlockState w) (dstOpt : Option ℕ) :
    ℕ × SubgroupEntry w × ℕ × List ℕ :=
  match dstOpt with
  | some id =>
    match st1.sgMap id with
    | some de => (id, de, st1.nextSgId, st1.freeSgIds)
    | none =>
      let r := allocSgId st1
      (r.1, SubgroupEntry.empty w v', r.2.1, r.2.2)
  | none =>
    let r := allocSgId st1
    (r.1, SubgroupEntry.empty w v', r.2.1, r.2.2)

/-- Helper executing one destination insert inside `drainSgIntoVer` after deleting `(sgId, s)`. -/
@[expose] def drainInsertStep {w : ℕ} (v' : ℕ) (st1 : DynBlockState w) (dstOpt : Option ℕ)
    (B_u B_w : ℕ) : DynBlockState w × Option ℕ :=
  let (dstId, dstE, nextId', freeIds') := drainPickDst v' st1 dstOpt
  match dstE.insertChain B_u B_w with
  | none => (st1, dstOpt)
  | some (ns, dstE1) =>
    let sgMap2 := Function.update st1.sgMap dstId (some dstE1)
    let mem2 := Function.update (Function.update st1.mem (dynSgIdAddr B_w) dstId)
      (dynSlotAddr B_w) ns.val
    let verCnt2 := Function.update st1.verChainCnt v' (st1.verChainCnt v' + 1)
    if dstE1.idx.size = w then
      ({ st1 with
          mem := mem2, sgMap := sgMap2, nextSgId := nextId', freeSgIds := freeIds',
          verSgs := Function.update st1.verSgs v' (dstId :: st1.verSgs v'),
          verChainCnt := verCnt2 }, none)
    else
      ({ st1 with
          mem := mem2, sgMap := sgMap2, nextSgId := nextId', freeSgIds := freeIds',
          verChainCnt := verCnt2 }, some dstId)

/-- Formula for `drainPickDst`. -/
theorem drainPickDst_eq {w : ℕ} (v' : ℕ) (st1 : DynBlockState w) (dstOpt : Option ℕ) :
    drainPickDst v' st1 dstOpt =
      match dstOpt with
      | some id =>
        match st1.sgMap id with
        | some de => (id, de, st1.nextSgId, st1.freeSgIds)
        | none =>
          let r := allocSgId st1
          (r.1, SubgroupEntry.empty w v', r.2.1, r.2.2)
      | none =>
        let r := allocSgId st1
        (r.1, SubgroupEntry.empty w v', r.2.1, r.2.2) := rfl

/-- Formula for `drainInsertStep`. -/
theorem drainInsertStep_eq {w : ℕ} (v' : ℕ) (st1 : DynBlockState w) (dstOpt : Option ℕ)
    (B_u B_w : ℕ) :
    drainInsertStep v' st1 dstOpt B_u B_w =
      let (dstId, dstE, nextId', freeIds') := drainPickDst v' st1 dstOpt
      match dstE.insertChain B_u B_w with
      | none => (st1, dstOpt)
      | some (ns, dstE1) =>
        let sgMap2 := Function.update st1.sgMap dstId (some dstE1)
        let mem2 := Function.update (Function.update st1.mem (dynSgIdAddr B_w) dstId)
          (dynSlotAddr B_w) ns.val
        let verCnt2 := Function.update st1.verChainCnt v' (st1.verChainCnt v' + 1)
        if dstE1.idx.size = w then
          ({ st1 with
              mem := mem2, sgMap := sgMap2, nextSgId := nextId', freeSgIds := freeIds',
              verSgs := Function.update st1.verSgs v' (dstId :: st1.verSgs v'),
              verChainCnt := verCnt2 }, none)
        else
          ({ st1 with
              mem := mem2, sgMap := sgMap2, nextSgId := nextId', freeSgIds := freeIds',
              verChainCnt := verCnt2 }, some dstId) := rfl

/-- Bundled post-condition of one chain-transfer step `drainInsertStep` after `deleteFromSg`. -/
structure DrainStepPost (w maxBu v v' : ℕ) (st : DynBlockState w) (dstOpt : Option ℕ)
    (sgId B_u : ℕ) (e : SubgroupEntry w) (s : Fin w)
    (dstId : ℕ) (ns : Fin w) (dstE1 : SubgroupEntry w)
    (st2 : DynBlockState w) (dstOpt' : Option ℕ) : Prop where
  hinv : SgStoreInv w st2 maxBu dstOpt' v'
  hpur : PurMemRel st st2
  hfull : st2.fullInit = st.fullInit
  hN : st2.numBlocks = st.numBlocks
  ht : st2.threshold = st.threshold
  hinit : st2.initVal = st.initVal
  huc : st2.useChain = st.useChain
  hbb : st2.bvBase = st.bvBase
  hbe : st2.bvEnd = st.bvEnd
  hbv01 : st2.bv01 = st.bv01
  hbv10 : st2.bv10 = st.bv10
  hvd : st2.verDict = st.verDict
  hvc : st2.vCur = st.vCur
  hcf : st2.curFull = st.curFull
  hlat : st2.latestSg = st.latestSg
  hsg_dst : st2.sgMap dstId = some dstE1
  hdstOpt'_eq : dstOpt' = if dstE1.idx.size = w then none else some dstId
  hgt1 : e.idx.size > 1 → dstId ≠ sgId ∧ st2.sgMap sgId = some (e.deleteChain s) ∧
    sgId ∈ st2.verSgs v
  hvs_other : ∀ u, u ≠ v → u ≠ v' → st2.verSgs u = st.verSgs u
  hvs_v_ne : v ≠ v' → st2.verSgs v = if e.idx.size = 1 then listEraseOne sgId (st.verSgs v)
    else st.verSgs v
  hvs_v'_eq : st2.verSgs v' =
    let base := if v = v' ∧ e.idx.size = 1 then listEraseOne sgId (st.verSgs v')
      else st.verSgs v'
    if dstE1.idx.size = w then dstId :: base else base
  hsg_other : ∀ id, id ≠ sgId → id ≠ dstId → st2.sgMap id = st.sgMap id
  hdst_not_v' : ∀ id ∈ st.verSgs v', id ≠ sgId → id ≠ dstId
  hdst_ne_other : ∀ id e0, st.sgMap id = some e0 → id ≠ sgId → dstOpt ≠ some id → id ≠ dstId
  hE1_sz : dstE1.idx.size = extraSgChains st.sgMap dstOpt + 1
  hE1_ver : dstE1.ver = v'
  hE1_chains : ∀ s' bu', dstE1.idx.vals s' = some bu' →
    (s' = ns ∧ bu' = B_u ∧ dstE1.partner s' = e.partner s) ∨
    (∃ did de, dstOpt = some did ∧ st.sgMap did = some de ∧
      de.idx.vals s' = some bu' ∧ dstE1.partner s' = de.partner s')
  hpl_wf : PurLiveWf w st maxBu v' → PurLiveWf w st2 maxBu v'
  hfwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
    ∃ id1 e1 s1, st2.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
      e1.partner s1 = e0.partner s0 ∧
      e1.ver = if id0 = sgId ∧ s0 = s then v' else e0.ver
  hbwd : ∀ id1 e1 (s1 : Fin w) bu1, st2.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
    ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
      e1.partner s1 = e0.partner s0 ∧
      e1.ver = if id0 = sgId ∧ s0 = s then v' else e0.ver
  heff_chains : effChains st2 dstOpt' = effChains st dstOpt
  heff_gold : effGoldNum st2 v' dstOpt' + (v - v') = effGoldNum st v' dstOpt
  heff_miss : effMissing st2 dstOpt' +
    (if e.idx.size = 1 ∧ dstOpt.isSome then w else 0) =
    effMissing st dstOpt + (if 1 < e.idx.size ∧ dstOpt.isNone then w else 0)
  hdst'_sz : extraSgChains st2.sgMap dstOpt' = (extraSgChains st.sgMap dstOpt + 1) % w
  hdst'_some : dstOpt'.isSome ↔ (extraSgChains st.sgMap dstOpt + 1) % w ≠ 0
  hold_cnt : oldSubgroups st2 + dstOpt'.toList.length +
    (if e.idx.size = 1 ∧ dstOpt.isSome then 1 else 0) =
    oldSubgroups st + dstOpt.toList.length + (if 1 < e.idx.size ∧ dstOpt.isNone then 1 else 0)
  hbv01_cnt : activeBv01Count st2 = activeBv01Count st
  hbv10_cnt : activeBv10Count st2 = activeBv10Count st
  hfree : dynFreeBlocks st2 = dynFreeBlocks st

/-- Single-element transfer step inside `drainSgIntoVer`: delete `(sgId, s)` from version `v`
and run `drainInsertStep v' st1 dstOpt B_u (e.partner s)`. -/
theorem drainSgIntoVer_one_step {w maxBu v v' : ℕ} {dstOpt : Option ℕ}
    {st : DynBlockState w} (h : SgStoreInv w st maxBu dstOpt v')
    (hv_lt : v < st.vCur) (hv'_le : v' ≤ v)
    {sgId B_u : ℕ} {e : SubgroupEntry w} {s : Fin w}
    (hmem_v : sgId ∈ st.verSgs v) (hsg : st.sgMap sgId = some e)
    (hval : e.idx.vals s = some B_u) (hlive_u : isChainLive st v B_u = true) :
    let st1 := deleteFromSg st sgId s
    let res := drainInsertStep v' st1 dstOpt B_u (e.partner s)
    ∃ dstId ns dstE1,
      DrainStepPost w maxBu v v' st dstOpt sgId B_u e s dstId ns dstE1 res.1 res.2 := by
  obtain ⟨e', he', he_inv, he_ver, he_pos⟩ := (h.hver_sgs v hv_lt).2 sgId hmem_v
  rw [hsg] at he'; cases he'
  have hv'_lt : v' < st.vCur := by omega
  have hact : sgId ∈ allActiveSgIds st :=
    (mem_allActiveSgIds_iff st sgId).mpr (Or.inl ⟨v, hv_lt, hmem_v⟩)
  have hlat_ne : st.latestSg ≠ some sgId := fun hlat => by
    obtain ⟨e2, he2, _, hv2, _, _⟩ := h.hlatest sgId hlat
    rw [hsg] at he2; cases he2; omega
  have hd := deleteFromSg_spec h hact hsg hval
  have hdel_e := SubgroupEntry.deleteChain_spec he_inv (s := s) (by simp [hval])
  have hold := hd.hold_branch (by omega)
  set B_w := e.partner s
  set st1 := deleteFromSg st sgId s
  have hmem_del : st1.mem = st.mem := by
    dsimp only [st1]; simp only [deleteFromSg_eq]
    have hs : (e.idx.vals s).isSome = true := by simp [hval]
    simp only [hsg, hs, Bool.true_eq_false, ↓reduceIte, hlat_ne, show e.ver ≠ st.vCur by omega]
    split_ifs <;> rfl
  have hw0 := h.hwf sgId e s B_u hsg hval
  have hBw_lt : B_w < st.threshold := hw0.1
  have hBu_lt_pow : B_u < 2 ^ w := by
    have hmbd := h.hmax_bd
    have hlt := (hw0.2.2.2.2.2 (by rw [he_ver]; exact hlive_u)).2.1
    rw [dynBlockLayout_b] at hmbd; omega
  have hBw_nsg1 : ∀ id' e' (s' : Fin w) bu', st1.sgMap id' = some e' →
      e'.idx.vals s' = some bu' → e'.partner s' ≠ B_w :=
    (sgStore_lookupSgWritten_none_iff hd.hinv B_w).mp hd.hlw_Bw
  have hdst_info :
      let p := drainPickDst v' st1 dstOpt
      let dstId := p.1
      let dstE := p.2.1
      let nextId' := p.2.2.1
      let freeIds' := p.2.2.2
      dstId ∉ allActiveSgIds st1 ∧
      dstE.Inv ∧ dstE.ver = v' ∧ dstE.idx.size < w ∧
      dstE.idx.size = extraSgChains st.sgMap dstOpt ∧
      (∀ did, dstOpt = some did → dstId = did ∧ st1.sgMap did = some dstE ∧
        st.sgMap did = some dstE ∧ 0 < dstE.idx.size ∧ nextId' = st1.nextSgId ∧
        freeIds' = st1.freeSgIds) ∧
      (dstOpt = none → st1.sgMap dstId = none ∧ dstE = SubgroupEntry.empty w v' ∧
        dstId ∉ freeIds' ∧ freeIds'.Nodup ∧
        (∀ x ∈ freeIds', x ∈ st1.freeSgIds ∧ x ≠ dstId) ∧
        nextId' = sgTotalCount st1 + 1 + freeIds'.length) ∧
      dstId < nextId' ∧ st1.nextSgId ≤ nextId' ∧ nextId' < 2 ^ w ∧
      freeIds'.Nodup ∧
      (∀ x ∈ freeIds', x ∉ allActiveSgIds st1 ∧ x ≠ dstId ∧ x < nextId') ∧
      nextId' = sgTotalCount st1 + 1 + freeIds'.length := by
    cases hdo : dstOpt with
    | some did =>
      have hne_did : did ≠ sgId := fun heq => by
        subst heq
        exact (List.nodup_append.mp h.hnd_all).2.2 did hact did (by simp [hdo]) rfl
      obtain ⟨_, de, hde, hde_inv, hde_ver, hde_pos, hde_lt⟩ := h.hextra did hdo
      have hde1 : st1.sgMap did = some de := (hold.2.2.2.2.1 did hne_did).trans hde
      have hpick : drainPickDst v' st1 (some did) = (did, de, st1.nextSgId, st1.freeSgIds) := by
        unfold drainPickDst; dsimp only; rw [hde1]
      rw [hpick]; dsimp only
      have hdid_nact1 : did ∉ allActiveSgIds st1 := fun hm =>
        (List.nodup_append.mp hd.hinv.hnd_all).2.2 did hm did (by simp [hdo]) rfl
      have hdid_lt : did < st1.nextSgId :=
        hd.hinv.hact_lt did (List.mem_append.mpr (Or.inr (by simp [hdo])))
      have hnext1 := hd.hinv.hnext_eq
      simp only [hdo, Option.toList_some, List.length_singleton] at hnext1
      refine ⟨hdid_nact1, hde_inv, hde_ver, hde_lt, by simp [extraSgChains_eq, hde],
        fun d2 hd2 => by
          simp only [Option.some.injEq] at hd2; subst hd2
          exact ⟨rfl, hde1, hde, hde_pos, rfl, rfl⟩,
        fun h0 => by simp at h0,
        hdid_lt, le_rfl, hd.hinv.hnext_bd, hd.hinv.hfree_nd,
        fun x hx => ?_, hnext1⟩
      obtain ⟨hxn, hxlt⟩ := hd.hinv.hfree_disj x hx
      simp only [List.mem_append, hdo, Option.toList_some, List.mem_singleton, not_or] at hxn
      exact ⟨hxn.1, hxn.2, hxlt⟩
    | none =>
      have hpick : drainPickDst v' st1 none =
          ((allocSgId st1).1, SubgroupEntry.empty w v', (allocSgId st1).2.1,
            (allocSgId st1).2.2) := rfl
      rw [hpick]; dsimp only
      have halloc := allocSgId_spec hd.hinv
      simp only [hdo, Option.toList_none, List.append_nil, List.length_nil, Nat.add_zero] at halloc
      have hw13 := h.hw13
      refine ⟨halloc.1, SubgroupEntry.inv_empty w v', rfl,
        by simp [DynamicSubgroup.empty_size]; omega,
        by simp [extraSgChains_eq, DynamicSubgroup.empty_size],
        fun _ h0 => by simp at h0,
        fun _ => ⟨halloc.2.1, rfl, halloc.2.2.2.1, halloc.2.2.1, halloc.2.2.2.2.1,
          halloc.2.2.2.2.2.2.2.2⟩,
        halloc.2.2.2.2.2.1, halloc.2.2.2.2.2.2.1, halloc.2.2.2.2.2.2.2.1,
        halloc.2.2.1, fun x hx => ?_, halloc.2.2.2.2.2.2.2.2⟩
      obtain ⟨hx_old, hx_ne⟩ := halloc.2.2.2.2.1 x hx
      obtain ⟨hxn, hxlt⟩ := hd.hinv.hfree_disj x hx_old
      simp only [hdo, Option.toList_none, List.append_nil] at hxn
      exact ⟨hxn, hx_ne, lt_of_lt_of_le hxlt halloc.2.2.2.2.2.2.1⟩
  set p := drainPickDst v' st1 dstOpt
  set dstId := p.1
  set dstE := p.2.1
  set nextId' := p.2.2.1
  set freeIds' := p.2.2.2
  obtain ⟨hdst_nact1, hdstE_inv, hdstE_ver, hdstE_lt, hdstE_sz, hdst_some, hdst_none,
    hdst_lt_next, hnext_le, hnext_bd, hfree_nd', hfree_disj', hnext_eq'⟩ := hdst_info
  obtain ⟨ns, dstE1, hins_eq, hE1_inv, hE1_ver, hns_none, hE1_sz, hE1_vals, hE1_part⟩ :=
    SubgroupEntry.insertChain_spec hdstE_inv hdstE_lt hBu_lt_pow
  set sgMap2 := Function.update st1.sgMap dstId (some dstE1)
  set mem2 := Function.update (Function.update st1.mem (dynSgIdAddr B_w) dstId)
    (dynSlotAddr B_w) ns.val
  set verCnt2 := Function.update st1.verChainCnt v' (st1.verChainCnt v' + 1)
  set st2 : DynBlockState w :=
    if dstE1.idx.size = w then
      { st1 with
          mem := mem2, sgMap := sgMap2, nextSgId := nextId', freeSgIds := freeIds',
          verSgs := Function.update st1.verSgs v' (dstId :: st1.verSgs v'),
          verChainCnt := verCnt2 }
    else
      { st1 with
          mem := mem2, sgMap := sgMap2, nextSgId := nextId', freeSgIds := freeIds',
          verChainCnt := verCnt2 }
  set dstOpt' : Option ℕ := if dstE1.idx.size = w then none else some dstId
  have hres_eq : drainInsertStep v' st1 dstOpt B_u B_w = (st2, dstOpt') := by
    unfold drainInsertStep
    change (match dstE.insertChain B_u B_w with
      | none => (st1, dstOpt)
      | some (ns', dstE1') =>
        if dstE1'.idx.size = w then
          ({ st1 with
              mem := Function.update (Function.update st1.mem (dynSgIdAddr B_w) dstId)
                (dynSlotAddr B_w) ns'.val,
              sgMap := Function.update st1.sgMap dstId (some dstE1'),
              nextSgId := nextId', freeSgIds := freeIds',
              verSgs := Function.update st1.verSgs v' (dstId :: st1.verSgs v'),
              verChainCnt := verCnt2 }, none)
        else
          ({ st1 with
              mem := Function.update (Function.update st1.mem (dynSgIdAddr B_w) dstId)
                (dynSlotAddr B_w) ns'.val,
              sgMap := Function.update st1.sgMap dstId (some dstE1'),
              nextSgId := nextId', freeSgIds := freeIds',
              verChainCnt := verCnt2 }, some dstId)) = (st2, dstOpt')
    rw [hins_eq]; dsimp only [st2, dstOpt']; split_ifs <;> rfl
  dsimp only
  rw [hres_eq]; dsimp only
  have hst2_basic :
      st2.mem = mem2 ∧ st2.sgMap = sgMap2 ∧ st2.nextSgId = nextId' ∧ st2.freeSgIds = freeIds' ∧
      st2.verChainCnt = verCnt2 ∧ st2.fullInit = st.fullInit ∧ st2.numBlocks = st.numBlocks ∧
      st2.threshold = st.threshold ∧ st2.initVal = st.initVal ∧ st2.useChain = st.useChain ∧
      st2.bvBase = st.bvBase ∧ st2.bvEnd = st.bvEnd ∧ st2.bv01 = st.bv01 ∧ st2.bv10 = st.bv10 ∧
      st2.verDict = st.verDict ∧ st2.vCur = st.vCur ∧ st2.curFull = st.curFull ∧
      st2.latestSg = st.latestSg := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp only [st2] <;> split_ifs <;>
      first | rfl | exact hd.hfull | exact hd.hN | exact hd.ht | exact hd.hinit | exact hd.huc |
        exact hd.hbb | exact hd.hbe | exact hd.hbv01 | exact hd.hbv10 | exact hd.hvd |
        exact hd.hvc | exact hold.2.2.2.1 | exact hold.2.2.1
  have hmem2_spec := mem_update_sgSlot_spec st1.mem B_w dstId ns.val
  have hmem2_bd : ∀ a, st2.mem a < 2 ^ w := by
    intro a; rw [hst2_basic.1]; dsimp only [mem2]
    have hns_lt : ns.val < 2 ^ w := lt_trans ns.isLt Nat.lt_two_pow_self
    have hdst_lt : dstId < 2 ^ w := lt_trans hdst_lt_next hnext_bd
    by_cases h1 : a = dynSlotAddr B_w
    · subst h1; simpa using hns_lt
    · rw [Function.update_of_ne h1]
      by_cases h2 : a = dynSgIdAddr B_w
      · subst h2; simpa using hdst_lt
      · rw [Function.update_of_ne h2]; exact hd.hinv.hmem_bd a
  have hsg1_dst_ne : ∀ id, id ∈ allActiveSgIds st1 → id ≠ dstId := fun id hid heq => by
    subst heq; exact hdst_nact1 hid
  have hdst_not_v' : dstId ∉ st1.verSgs v' := fun hm =>
    hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr
      (Or.inl ⟨v', by rw [hd.hvc]; exact hv'_lt, hm⟩))
  have hhold_br : if e.idx.size = 1 then
      st1.sgMap sgId = none ∧ st1.verSgs v = listEraseOne sgId (st.verSgs v)
    else st1.sgMap sgId = some (e.deleteChain s) ∧ st1.verSgs v = st.verSgs v := by
    have hbr := hold.2.2.2.2.2.2; rw [he_ver] at hbr; exact hbr
  have hdst_ne_sg_gt1 : e.idx.size > 1 → dstId ≠ sgId ∧
      st2.sgMap sgId = some (e.deleteChain s) ∧ sgId ∈ st2.verSgs v := by
    intro hgt1
    have hne1 : e.idx.size ≠ 1 := by omega
    have h1 := hhold_br; simp only [hne1, ↓reduceIte] at h1
    have hsg_act1 : sgId ∈ allActiveSgIds st1 :=
      (mem_allActiveSgIds_iff st1 sgId).mpr
        (Or.inl ⟨v, by rw [hd.hvc]; exact hv_lt, by rw [h1.2]; exact hmem_v⟩)
    have hne_d : dstId ≠ sgId := (hsg1_dst_ne sgId hsg_act1).symm
    refine ⟨hne_d,
      by rw [hst2_basic.2.1]; dsimp only [sgMap2]; rw [Function.update_of_ne hne_d.symm, h1.1], ?_⟩
    dsimp only [st2]; split_ifs
    · dsimp only
      by_cases hvv : v = v'
      · subst hvv; simp [h1.2, hmem_v]
      · rw [Function.update_of_ne hvv, h1.2]; exact hmem_v
    · dsimp only; rw [h1.2]; exact hmem_v
  have hdst_orig : ∀ s' bu', dstE.idx.vals s' = some bu' →
      ∃ did de, dstOpt = some did ∧ st.sgMap did = some de ∧
        de.idx.vals s' = some bu' ∧ dstE.partner s' = de.partner s' := by
    intro s' bu' hvs'
    rcases Option.eq_none_or_eq_some dstOpt with hdo | ⟨did, hdo⟩
    · have hE0 : dstE = SubgroupEntry.empty w v' := (hdst_none hdo).2.1
      rw [hE0] at hvs'; simp [DynamicSubgroup.empty_vals] at hvs'
    · obtain ⟨_, _, hde0, _, _, _⟩ := hdst_some did hdo
      exact ⟨did, dstE, hdo, hde0, hvs', rfl⟩
  have hE1_chains : ∀ s' bu', dstE1.idx.vals s' = some bu' →
      (s' = ns ∧ bu' = B_u ∧ dstE1.partner s' = B_w) ∨
      (∃ did de, dstOpt = some did ∧ st.sgMap did = some de ∧
        de.idx.vals s' = some bu' ∧ dstE1.partner s' = de.partner s') := by
    intro s' bu' hv'
    rw [hE1_vals] at hv'
    by_cases hs' : s' = ns
    · subst hs'
      simp only [Function.update_self, Option.some.injEq] at hv'
      exact Or.inl ⟨rfl, hv'.symm, by rw [hE1_part, Function.update_self]⟩
    · rw [Function.update_of_ne hs'] at hv'
      obtain ⟨did, de, hdo, hde0, hdv, hdp⟩ := hdst_orig s' bu' hv'
      exact Or.inr ⟨did, de, hdo, hde0, hdv, by rw [hE1_part, Function.update_of_ne hs', hdp]⟩
  have hfwd : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
      ∃ id1 e1 s1, st2.sgMap id1 = some e1 ∧ e1.idx.vals s1 = some bu0 ∧
        e1.partner s1 = e0.partner s0 ∧
        e1.ver = if id0 = sgId ∧ s0 = s then v' else e0.ver := by
    intro id0 e0 s0 bu0 hsg0 hv0
    by_cases hself : id0 = sgId ∧ s0 = s
    · obtain ⟨rfl, rfl⟩ := hself
      rw [hsg] at hsg0; cases hsg0; rw [hval] at hv0; cases hv0
      refine ⟨dstId, dstE1, ns, by rw [hst2_basic.2.1]; simp [sgMap2],
        by rw [hE1_vals]; simp, by rw [hE1_part]; simp [B_w], by simp [hE1_ver, hdstE_ver]⟩
    · by_cases hdo : dstOpt = some id0
      · obtain ⟨hdid_eq, _, hde0, _, _, _⟩ := hdst_some id0 hdo
        rw [hsg0] at hde0; cases hde0
        have hs0_ne : s0 ≠ ns := fun heq => by subst heq; rw [hns_none] at hv0; simp at hv0
        refine ⟨dstId, dstE1, s0, by rw [hst2_basic.2.1]; simp [sgMap2],
          by rw [hE1_vals, Function.update_of_ne hs0_ne]; exact hv0,
          by rw [hE1_part, Function.update_of_ne hs0_ne], by simp [hself, hE1_ver]⟩
      · by_cases hsg_eq : id0 = sgId
        · subst id0; rw [hsg] at hsg0; cases hsg0
          have hs0_ne : s0 ≠ s := fun heq => hself ⟨rfl, heq⟩
          have hge2 : 1 < e.idx.size := by
            rw [DynamicSubgroup.size_eq_card he_inv.1]
            have hsub : ({s, s0} : Finset (Fin w)) ⊆
                Finset.univ.filter fun t => (e.idx.vals t).isSome := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases ht with rfl | rfl <;> simp [hval, hv0]
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hs0_ne.symm] at hc; omega
          obtain ⟨_, hsg2, _⟩ := hdst_ne_sg_gt1 hge2
          refine ⟨sgId, e.deleteChain s, s0, hsg2,
            by rw [hdel_e.2.2.2.1, Function.update_of_ne hs0_ne]; exact hv0,
            by rw [hdel_e.2.2.2.2], by simp [hs0_ne, hdel_e.2.1]⟩
        · have hsg1 : st1.sgMap id0 = some e0 := (hold.2.2.2.2.1 id0 hsg_eq).trans hsg0
          have hid_act1 : id0 ∈ allActiveSgIds st1 := by
            have hm := (hd.hinv.hdom id0).mpr (by simp [hsg1])
            rw [List.mem_append] at hm
            refine hm.resolve_right fun hex => ?_
            cases hdo' : dstOpt with
            | none => rw [hdo'] at hex; simp at hex
            | some did =>
              rw [hdo'] at hex; simp only [Option.toList_some, List.mem_singleton] at hex
              exact hdo (by rw [hdo', hex])
          have hid_ne_dst : id0 ≠ dstId := hsg1_dst_ne id0 hid_act1
          refine ⟨id0, e0, s0,
            by
              rw [hst2_basic.2.1]; dsimp only [sgMap2]
              rw [Function.update_of_ne hid_ne_dst, hsg1],
            hv0, rfl, by simp [hself]⟩
  have hbwd : ∀ id1 e1 (s1 : Fin w) bu1, st2.sgMap id1 = some e1 → e1.idx.vals s1 = some bu1 →
      ∃ id0 e0 s0, st.sgMap id0 = some e0 ∧ e0.idx.vals s0 = some bu1 ∧
        e1.partner s1 = e0.partner s0 ∧
        e1.ver = if id0 = sgId ∧ s0 = s then v' else e0.ver := by
    intro id1 e1 s1 bu1 hsg1 hv1
    rw [hst2_basic.2.1] at hsg1; dsimp only [sgMap2] at hsg1
    by_cases hid1 : id1 = dstId
    · subst hid1; simp only [Function.update_self, Option.some.injEq] at hsg1; subst hsg1
      rcases hE1_chains s1 bu1 hv1 with ⟨rfl, rfl, hp⟩ | ⟨did, de, hdo, hde0, hdv, hp⟩
      · exact ⟨sgId, e, s, hsg, hval, hp, by simp [hE1_ver, hdstE_ver]⟩
      · have hne_sg : did ≠ sgId := fun heq => by
          subst heq
          exact (List.nodup_append.mp h.hnd_all).2.2 did hact did (by simp [hdo]) rfl
        obtain ⟨_, de', hde', _, hde_ver, _, _⟩ := h.hextra did hdo
        rw [hde0] at hde'; cases hde'
        exact ⟨did, de, s1, hde0, hdv, hp, by simp [hne_sg, hE1_ver, hdstE_ver, hde_ver]⟩
    · rw [Function.update_of_ne hid1] at hsg1
      by_cases hsg_eq : id1 = sgId
      · subst id1
        have h1 := hhold_br
        by_cases hsz1 : e.idx.size = 1
        · simp only [hsz1, ↓reduceIte] at h1; rw [h1.1] at hsg1; simp at hsg1
        · simp only [hsz1, ↓reduceIte] at h1
          rw [h1.1] at hsg1; cases hsg1
          rw [hdel_e.2.2.2.1] at hv1
          have hs1_ne : s1 ≠ s := fun heq => by subst heq; simp at hv1
          rw [Function.update_of_ne hs1_ne] at hv1
          exact ⟨sgId, e, s1, hsg, hv1, by rw [hdel_e.2.2.2.2], by simp [hs1_ne, hdel_e.2.1]⟩
      · rw [hold.2.2.2.2.1 id1 hsg_eq] at hsg1
        exact ⟨id1, e1, s1, hsg1, hv1, rfl, by simp [hsg_eq]⟩
  -- Shared slot-identification lemma (eliminates duplication in `hwf`)
  have hslot_id : ∀ id0 e0 (s0 : Fin w) bu0, st.sgMap id0 = some e0 → e0.idx.vals s0 = some bu0 →
      ∀ idA eA (sA : Fin w) buA, st2.sgMap idA = some eA → eA.idx.vals sA = some buA →
      eA.partner sA = e0.partner s0 →
      idA = (if id0 = sgId ∧ s0 = s then dstId else id0) ∧
      sA = (if id0 = sgId ∧ s0 = s then ns else s0) := by
    intro id0 e0 s0 bu0 hsg0 hv0 idA eA sA buA hsgA hvA hpA
    have hw0' := h.hwf id0 e0 s0 bu0 hsg0 hv0
    by_cases hself : id0 = sgId ∧ s0 = s
    · obtain ⟨hid0_eq, hs0_eq⟩ := hself
      subst id0; subst s0
      rw [hsg] at hsg0; cases hsg0
      simp only [and_self, ↓reduceIte]
      rw [hst2_basic.2.1] at hsgA; dsimp only [sgMap2] at hsgA
      by_cases hd_eq : idA = dstId
      · subst hd_eq; simp only [Function.update_self, Option.some.injEq] at hsgA; subst hsgA
        rcases hE1_chains sA buA hvA with ⟨rfl, _, _⟩ | ⟨did, de, hdo, hde0, hdv, hp1⟩
        · exact ⟨rfl, rfl⟩
        · have hu := hw0.2.2.2.2.1 did de sA buA hde0 hdv (hp1.symm.trans hpA)
          have hne_did : did ≠ sgId := fun heq => by
            subst did
            exact (List.nodup_append.mp h.hnd_all).2.2 sgId hact sgId (by simp [hdo]) rfl
          exact absurd hu.1 hne_did
      · rw [Function.update_of_ne hd_eq] at hsgA
        exact absurd hpA (hBw_nsg1 idA eA sA buA hsgA hvA)
    · simp only [hself, ↓reduceIte]
      have hneW : eA.partner sA ≠ B_w := by
        rw [hpA]; intro heq
        exact hself (hw0.2.2.2.2.1 id0 e0 s0 bu0 hsg0 hv0 heq)
      rw [hst2_basic.2.1] at hsgA; dsimp only [sgMap2] at hsgA
      by_cases hd_eq : idA = dstId
      · subst hd_eq; simp only [Function.update_self, Option.some.injEq] at hsgA; subst hsgA
        rcases hE1_chains sA buA hvA with ⟨rfl, rfl, hp1⟩ | ⟨did, de, hdo, hde0, hdv, hp1⟩
        · exact absurd hp1 hneW
        · have hu := hw0'.2.2.2.2.1 did de sA buA hde0 hdv (hp1.symm.trans hpA)
          obtain ⟨hdid_eq, _, _, _, _, _⟩ := hdst_some did hdo
          exact ⟨hdid_eq.trans hu.1, hu.2⟩
      · rw [Function.update_of_ne hd_eq] at hsgA
        by_cases hsg_eq : idA = sgId
        · subst idA
          have h1 := hhold_br
          by_cases hsz1 : e.idx.size = 1
          · simp only [hsz1, ↓reduceIte] at h1; rw [h1.1] at hsgA; simp at hsgA
          · simp only [hsz1, ↓reduceIte] at h1
            rw [h1.1] at hsgA; cases hsgA
            rw [hdel_e.2.2.2.1] at hvA
            have hsA_ne : sA ≠ s := fun heq => by subst heq; simp at hvA
            rw [Function.update_of_ne hsA_ne] at hvA
            exact hw0'.2.2.2.2.1 sgId e sA buA hsg hvA (by rw [← hdel_e.2.2.2.2, hpA])
        · rw [hold.2.2.2.2.1 idA hsg_eq] at hsgA
          exact hw0'.2.2.2.2.1 idA eA sA buA hsgA hvA hpA
  have hmem_all2 : ∀ id, id ∈ allActiveSgIds st2 ++ dstOpt'.toList ↔
      id ∈ allActiveSgIds st1 ∨ id = dstId := by
    intro id
    dsimp only [st2, dstOpt']
    by_cases hfull_w : dstE1.idx.size = w
    · simp only [hfull_w, ↓reduceIte, Option.toList_none, List.append_nil,
        mem_allActiveSgIds_iff]
      constructor
      · rintro (⟨u, hu, hmu⟩ | hcf | hlat)
        · by_cases huv : u = v'
          · subst huv; rw [Function.update_self, List.mem_cons] at hmu
            rcases hmu with rfl | hmu
            · exact Or.inr rfl
            · exact Or.inl (Or.inl ⟨u, hu, hmu⟩)
          · rw [Function.update_of_ne huv] at hmu
            exact Or.inl (Or.inl ⟨u, hu, hmu⟩)
        · exact Or.inl (Or.inr (Or.inl hcf))
        · exact Or.inl (Or.inr (Or.inr hlat))
      · rintro (hm | rfl)
        · rcases hm with ⟨u, hu, hmu⟩ | hcf | hlat
          · left; refine ⟨u, hu, ?_⟩
            by_cases huv : u = v'
            · subst huv; rw [Function.update_self]; exact List.mem_cons_of_mem _ hmu
            · rw [Function.update_of_ne huv]; exact hmu
          · exact Or.inr (Or.inl hcf)
          · exact Or.inr (Or.inr hlat)
        · left; exact ⟨v', by rw [hd.hvc]; exact hv'_lt, by rw [Function.update_self]; simp⟩
    · simp only [hfull_w, ↓reduceIte, List.mem_append, Option.toList_some, List.mem_singleton]
      simp only [allActiveSgIds_eq]
  have hnd2 : (allActiveSgIds st2 ++ dstOpt'.toList).Nodup := by
    have hnd1 : (allActiveSgIds st1).Nodup := (List.nodup_append.mp hd.hinv.hnd_all).1
    dsimp only [st2, dstOpt']
    by_cases hfull_w : dstE1.idx.size = w
    · simp only [hfull_w, ↓reduceIte, Option.toList_none, List.append_nil]
      simp only [allActiveSgIds_eq] at hnd1 ⊢
      have h1 := List.nodup_append.mp hnd1
      have h2 := List.nodup_append.mp h1.1
      have hdst_not_fm : dstId ∉ (List.range st1.vCur).flatMap st1.verSgs := fun hm =>
        hdst_nact1 (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm))))
      have hdst_not_cf : dstId ∉ st1.curFull := fun hm =>
        hdst_nact1 (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm))))
      have hdst_not_lat : dstId ∉ st1.latestSg.toList := fun hm =>
        hdst_nact1 (List.mem_append.mpr (Or.inr hm))
      have hfm_nd := nodup_flatMap_cons_update (by rw [hd.hvc]; exact hv'_lt) h2.1 hdst_not_fm
      have hfm_mem : ∀ x, x ∈ (List.range st1.vCur).flatMap
          (Function.update st1.verSgs v' (dstId :: st1.verSgs v')) →
          x ∈ (List.range st1.vCur).flatMap st1.verSgs ∨ x = dstId := by
        intro x hx; obtain ⟨u, hu, hmu⟩ := List.mem_flatMap.mp hx
        by_cases huv : u = v'
        · subst huv; rw [Function.update_self, List.mem_cons] at hmu
          rcases hmu with rfl | hmu
          · exact Or.inr rfl
          · exact Or.inl (List.mem_flatMap.mpr ⟨u, hu, hmu⟩)
        · rw [Function.update_of_ne huv] at hmu
          exact Or.inl (List.mem_flatMap.mpr ⟨u, hu, hmu⟩)
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hfm_nd, h2.2.1, ?_⟩, h1.2.1, ?_⟩
      · intro a ha b hb heq; subst heq
        rcases hfm_mem a ha with ha0 | rfl
        · exact h2.2.2 a ha0 a hb rfl
        · exact hdst_not_cf hb
      · intro a ha b hb heq; subst heq
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases hfm_mem a ha1 with ha0 | rfl
          · exact h1.2.2 a (List.mem_append.mpr (Or.inl ha0)) a hb rfl
          · exact hdst_not_lat hb
        · exact h1.2.2 a (List.mem_append.mpr (Or.inr ha2)) a hb rfl
    · simp only [hfull_w, ↓reduceIte, Option.toList_some]
      refine List.nodup_append.mpr ⟨by simp only [allActiveSgIds_eq]; exact hnd1,
        List.nodup_singleton dstId, fun a ha b hb heq => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst heq; exact hdst_nact1 ha
  have htot_cnt2 : sgTotalCount st2 + dstOpt'.toList.length = sgTotalCount st1 + 1 := by
    dsimp only [st2, dstOpt']
    by_cases hfull_w : dstE1.idx.size = w
    · simp only [hfull_w, ↓reduceIte, Option.toList_none, List.length_nil, Nat.add_zero]
      simp only [sgTotalCount_eq]
      have hv1 : v' ∈ Finset.range st1.vCur := Finset.mem_range.mpr (by rw [hd.hvc]; exact hv'_lt)
      rw [← Finset.add_sum_erase _ _ hv1, ← Finset.add_sum_erase _ _ hv1,
        Function.update_self, List.length_cons]
      have hrest : ((Finset.range st1.vCur).erase v').sum
          (fun u => (Function.update st1.verSgs v' (dstId :: st1.verSgs v') u).length) =
          ((Finset.range st1.vCur).erase v').sum (fun u => (st1.verSgs u).length) :=
        Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
      rw [hrest]; omega
    · simp only [hfull_w, ↓reduceIte, Option.toList_some, List.length_singleton]
      simp only [sgTotalCount_eq]
  have hinv2 : SgStoreInv w st2 maxBu dstOpt' v' :=
    { huc := hst2_basic.2.2.2.2.2.2.2.2.2.1.trans h.huc,
      hfull := hst2_basic.2.2.2.2.2.1.trans h.hfull,
      ht_le := by rw [hst2_basic.2.2.2.2.2.2.2.1]; exact h.ht_le,
      hw13 := h.hw13, hmax_bd := h.hmax_bd, hmem_bd := hmem2_bd,
      hbv_base := by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.1]; exact h.hbv_base,
      hbv_end := by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.1]; exact h.hbv_end,
      hvd := by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact h.hvd,
      hnd_all := hnd2,
      hdom := fun id => by
        rw [hmem_all2 id, hst2_basic.2.1]; dsimp only [sgMap2]
        by_cases hid : id = dstId
        · subst hid; simp
        · rw [Function.update_of_ne hid]; simp only [hid, or_false]
          have hdom1 := hd.hinv.hdom id; rw [List.mem_append] at hdom1
          constructor
          · intro hm; exact hdom1.mp (Or.inl hm)
          · intro hs
            rcases hdom1.mpr hs with hm | hex
            · exact hm
            · cases hdo : dstOpt with
              | none => rw [hdo] at hex; simp at hex
              | some did =>
                rw [hdo] at hex; simp only [Option.toList_some, List.mem_singleton] at hex
                subst hex
                exact absurd (hdst_some id hdo).1.symm hid,
      hfree_nd := by rw [hst2_basic.2.2.2.1]; exact hfree_nd',
      hfree_disj := fun id hid => by
        rw [hst2_basic.2.2.2.1] at hid
        obtain ⟨hn1, hne, hlt⟩ := hfree_disj' id hid
        rw [hmem_all2 id, hst2_basic.2.2.1]
        exact ⟨fun h0 => h0.elim hn1 hne, hlt⟩,
      hact_lt := fun id hid => by
        rw [hmem_all2 id] at hid; rw [hst2_basic.2.2.1]
        rcases hid with hm | rfl
        · exact lt_of_lt_of_le (hd.hinv.hact_lt id (List.mem_append.mpr (Or.inl hm))) hnext_le
        · exact hdst_lt_next,
      hnext_eq := by rw [hst2_basic.2.2.1, hst2_basic.2.2.2.1, htot_cnt2]; exact hnext_eq',
      hnext_bd := by rw [hst2_basic.2.2.1]; exact hnext_bd,
      hver_hi := fun u hu => by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hu
        have huv : u ≠ v' := by omega
        dsimp only [st2]; split_ifs
        · dsimp only; rw [Function.update_of_ne huv]
          exact hd.hinv.hver_hi u (by rw [hd.hvc]; exact hu)
        · exact hd.hinv.hver_hi u (by rw [hd.hvc]; exact hu),
      hcnt_hi := fun u hu => by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hu
        rw [hst2_basic.2.2.2.2.1]; dsimp only [verCnt2]
        rw [Function.update_of_ne (by omega)]
        exact hd.hinv.hcnt_hi u (by rw [hd.hvc]; exact hu),
      hver_sgs := fun u hu => by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hu
        have hu1 : u < st1.vCur := by rw [hd.hvc]; exact hu
        obtain ⟨hcnt1, hmem1⟩ := hd.hinv.hver_sgs u hu1
        have hdst_nm_u : dstId ∉ st1.verSgs u := fun hm =>
          hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inl ⟨u, hu1, hm⟩))
        have hdst1_ex : (if dstOpt.isSome ∧ u = v' then extraSgChains st1.sgMap dstOpt else 0) =
            if u = v' then dstE.idx.size else 0 := by
          by_cases huv : u = v'
          · subst huv
            rcases Option.eq_none_or_eq_some dstOpt with hdo | ⟨did, hdo⟩
            · have h0 : dstE = SubgroupEntry.empty w u := (hdst_none hdo).2.1
              simp [hdo, h0, DynamicSubgroup.empty_size]
            · have hde1 : st1.sgMap did = some dstE := (hdst_some did hdo).2.1
              simp [hdo, extraSgChains_eq, hde1]
          · simp [huv]
        rw [hdst1_ex] at hcnt1
        constructor
        · rw [hst2_basic.2.2.2.2.1, hst2_basic.2.1]
          dsimp only [verCnt2, st2, dstOpt', sgMap2]
          by_cases huv : u = v'
          · subst huv; rw [Function.update_self, hcnt1]; simp only [↓reduceIte]
            by_cases hfull_w : dstE1.idx.size = w
            · simp only [hfull_w, ↓reduceIte, Function.update_self, sgListChains_cons,
                Option.isSome_none, Bool.false_eq_true, false_and, Nat.add_zero]
              rw [sgListChains_update_not_mem hdst_nm_u]
              have hsz : dstE1.idx.size = dstE.idx.size + 1 := hE1_sz
              omega
            · simp only [hfull_w, ↓reduceIte, Option.isSome_some, true_and, extraSgChains_some,
                Function.update_self]
              rw [sgListChains_update_not_mem hdst_nm_u]
              have hsz : dstE1.idx.size = dstE.idx.size + 1 := hE1_sz
              omega
          · rw [Function.update_of_ne huv, hcnt1]
            simp only [huv, ↓reduceIte, and_false, Nat.add_zero]
            by_cases hfull_w : dstE1.idx.size = w
            · simp only [hfull_w, ↓reduceIte, Function.update_of_ne huv]
              rw [sgListChains_update_not_mem hdst_nm_u]
            · simp only [hfull_w, ↓reduceIte]
              rw [sgListChains_update_not_mem hdst_nm_u]
        · intro id hid
          rw [hst2_basic.2.1]; dsimp only [sgMap2]; dsimp only [st2] at hid
          by_cases hfull_w : dstE1.idx.size = w
          · simp only [hfull_w, ↓reduceIte] at hid
            by_cases huv : u = v'
            · subst huv; rw [Function.update_self, List.mem_cons] at hid
              rcases hid with rfl | hid
              · exact ⟨dstE1, by simp, hE1_inv, hE1_ver.trans hdstE_ver, by omega⟩
              · have hne_d : id ≠ dstId := fun heq => hdst_nm_u (heq ▸ hid)
                rw [Function.update_of_ne hne_d]; exact hmem1 id hid
            · rw [Function.update_of_ne huv] at hid
              have hne_d : id ≠ dstId := fun heq => hdst_nm_u (heq ▸ hid)
              rw [Function.update_of_ne hne_d]; exact hmem1 id hid
          · simp only [hfull_w, ↓reduceIte] at hid
            have hne_d : id ≠ dstId := fun heq => hdst_nm_u (heq ▸ hid)
            rw [Function.update_of_ne hne_d]; exact hmem1 id hid,
      hcur_cnt := by
        rw [hst2_basic.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        dsimp only [verCnt2]; rw [Function.update_of_ne (by omega), ← hd.hvc, hd.hinv.hcur_cnt]
        simp only [curChains_eq]
        rw [hst2_basic.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← hold.2.2.2.1, ← hold.2.2.1]
        have hcf_nm : dstId ∉ st1.curFull := fun hm =>
          hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inl hm)))
        dsimp only [sgMap2]; rw [sgListChains_update_not_mem hcf_nm]
        cases hl1 : st1.latestSg with
        | none => rfl
        | some lid =>
          have hne_l : lid ≠ dstId := fun heq =>
            hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inr (heq ▸ hl1))))
          dsimp only; rw [Function.update_of_ne hne_l],
      hcur_full := fun id hid => by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hold.2.2.2.1] at hid
        have hne_d : id ≠ dstId := fun heq =>
          hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inl (heq ▸ hid))))
        rw [hst2_basic.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hd.hvc]
        dsimp only [sgMap2]; rw [Function.update_of_ne hne_d]; exact hd.hinv.hcur_full id hid,
      hlatest := fun lid hl => by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← hold.2.2.1] at hl
        have hne_d : lid ≠ dstId := fun heq =>
          hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inr (heq ▸ hl))))
        rw [hst2_basic.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hd.hvc]
        dsimp only [sgMap2]; rw [Function.update_of_ne hne_d]; exact hd.hinv.hlatest lid hl,
      hextra := fun did hd' => by
        dsimp only [dstOpt'] at hd'
        by_cases hfull_w : dstE1.idx.size = w
        · simp [hfull_w] at hd'
        · simp only [hfull_w, ↓reduceIte, Option.some.injEq] at hd'; subst hd'
          refine ⟨by rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hv'_lt,
            dstE1, by rw [hst2_basic.2.1]; simp [sgMap2], hE1_inv, hE1_ver.trans hdstE_ver,
            by omega, by omega⟩,
      hwf := fun id1 e1 s1 bu1 hsg1 hv1 => by
        obtain ⟨id0, e0, s0, hsg0, hv0, hp_eq, hver_eq⟩ := hbwd id1 e1 s1 bu1 hsg1 hv1
        have hw0' := h.hwf id0 e0 s0 bu1 hsg0 hv0
        have hA := hslot_id id0 e0 s0 bu1 hsg0 hv0 id1 e1 s1 bu1 hsg1 hv1 hp_eq
        have hptr2 : ∀ B', st2.mem (dynBlockLayout.ptrAddr B') =
            st.mem (dynBlockLayout.ptrAddr B') :=
          fun B' => by rw [hst2_basic.1]; dsimp only [mem2]; rw [hmem2_spec.2.2.1, hmem_del]
        have hsgA : st2.mem (dynSgIdAddr (e1.partner s1)) = id1 := by
          rw [hst2_basic.1]; dsimp only [mem2]
          by_cases hself : id0 = sgId ∧ s0 = s
          · simp only [hself] at hA
            obtain ⟨rfl, rfl⟩ := hself
            rw [hsg] at hsg0; cases hsg0
            rw [hA.1, hp_eq]; exact hmem2_spec.1
          · simp only [hself, ↓reduceIte] at hA
            have hneW : e1.partner s1 ≠ B_w := by
              rw [hp_eq]; intro heq; exact hself (hw0.2.2.2.2.1 id0 e0 s0 bu1 hsg0 hv0 heq)
            rw [(hmem2_spec.2.2.2.2.1 _ hneW).1, hmem_del, hp_eq, hA.1]; exact hw0'.2.1
        have hslA : st2.mem (dynSlotAddr (e1.partner s1)) = s1.val := by
          rw [hst2_basic.1]; dsimp only [mem2]
          by_cases hself : id0 = sgId ∧ s0 = s
          · simp only [hself] at hA
            obtain ⟨rfl, rfl⟩ := hself
            rw [hsg] at hsg0; cases hsg0
            rw [hp_eq, hA.2]; exact hmem2_spec.2.1
          · simp only [hself, ↓reduceIte] at hA
            have hneW : e1.partner s1 ≠ B_w := by
              rw [hp_eq]; intro heq; exact hself (hw0.2.2.2.2.1 id0 e0 s0 bu1 hsg0 hv0 heq)
            rw [(hmem2_spec.2.2.2.2.1 _ hneW).2, hmem_del, hp_eq, hA.2]; exact hw0'.2.2.1
        refine ⟨by rw [hst2_basic.2.2.2.2.2.2.2.1, hp_eq]; exact hw0'.1, hsgA, hslA,
          fun Bu' h1 h2 h3 => by
            rw [hst2_basic.2.2.2.2.2.2.2.1] at h1
            rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1] at h2
            rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h3
            rw [hptr2, hp_eq]; exact hw0'.2.2.2.1 Bu' h1 h2 h3,
          fun id2 e2 s2 bu2 hsg2 hv2 hp2 => by
            have hB := hslot_id id0 e0 s0 bu1 hsg0 hv0 id2 e2 s2 bu2 hsg2 hv2 (hp2.trans hp_eq)
            exact ⟨hB.1.trans hA.1.symm, hB.2.trans hA.2.symm⟩,
          fun hlive2 => ?_⟩
        have hlive0 : isChainLive st e0.ver bu1 = true := by
          simp only [isChainLive_eq] at hlive2 ⊢
          rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hver_eq] at hlive2
          by_cases hself : id0 = sgId ∧ s0 = s
          · obtain ⟨rfl, rfl⟩ := hself
            rw [hsg] at hsg0; cases hsg0; rw [hval] at hv0; cases hv0; rw [he_ver]; exact hlive_u
          · simp only [hself, ↓reduceIte] at hlive2; exact hlive2
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw0'.2.2.2.2.2 hlive0
        refine ⟨by rw [hst2_basic.2.2.2.2.2.2.2.1]; exact h1, h2,
          by rw [hptr2, hp_eq]; exact h3, by rw [hptr2, hp_eq]; exact h4,
          fun hb1 hb2 => by
            rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.1] at hb1
            rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1] at hb2
            rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.1,
              hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact h5 hb1 hb2,
          fun id2 e2 s2 hsg2 hv2 hlive2' => ?_⟩
        obtain ⟨id0', e0', s0', hsg0', hv0', hp_eq', hver_eq'⟩ := hbwd id2 e2 s2 bu1 hsg2 hv2
        have hlive0' : isChainLive st e0'.ver bu1 = true := by
          simp only [isChainLive_eq] at hlive2' ⊢
          rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hver_eq'] at hlive2'
          by_cases hself : id0' = sgId ∧ s0' = s
          · obtain ⟨rfl, rfl⟩ := hself
            rw [hsg] at hsg0'; cases hsg0'; rw [hval] at hv0'; cases hv0'
            rw [he_ver]; exact hlive_u
          · simp only [hself, ↓reduceIte] at hlive2'; exact hlive2'
        obtain ⟨hid0_eq, hs0_eq⟩ := h6 id0' e0' s0' hsg0' hv0' hlive0'
        subst id0'; subst s0'
        rw [hsg0] at hsg0'; cases hsg0'
        have hB := hslot_id id0 e0 s0 bu1 hsg0 hv0 id2 e2 s2 bu1 hsg2 hv2 hp_eq'
        exact ⟨hB.1.trans hA.1.symm, hB.2.trans hA.2.symm⟩ }
  have hlw_iff : ∀ B', (lookupSgWritten st2 B').isSome ↔ (lookupSgWritten st B').isSome := by
    intro B'; constructor <;> intro hs
    · cases hm : lookupSgWritten st2 B' with
      | none => rw [hm] at hs; simp at hs
      | some val =>
        rcases val with ⟨id1, s1, e1, bu1⟩
        obtain ⟨hsg1, hv1, hp1⟩ := (sgStore_lookupSgWritten_some_iff hinv2 B' id1 s1 e1 bu1).mp hm
        obtain ⟨id0, e0, s0, hsg0, hv0, hp0, _⟩ := hbwd id1 e1 s1 bu1 hsg1 hv1
        rw [(sgStore_lookupSgWritten_some_iff h B' id0 s0 e0 bu1).mpr
          ⟨hsg0, hv0, hp0.symm.trans hp1⟩]; simp
    · cases hm : lookupSgWritten st B' with
      | none => rw [hm] at hs; simp at hs
      | some val =>
        rcases val with ⟨id0, s0, e0, bu0⟩
        obtain ⟨hsg0, hv0, hp0⟩ := (sgStore_lookupSgWritten_some_iff h B' id0 s0 e0 bu0).mp hm
        obtain ⟨id1, e1, s1, hsg1, hv1, hp1, _⟩ := hfwd id0 e0 s0 bu0 hsg0 hv0
        rw [(sgStore_lookupSgWritten_some_iff hinv2 B' id1 s1 e1 bu0).mpr
          ⟨hsg1, hv1, hp1.trans hp0⟩]; simp
  have hpur2 : PurMemRel st st2 :=
    { ht := hst2_basic.2.2.2.2.2.2.2.1, hinit := hst2_basic.2.2.2.2.2.2.2.2.1,
      hmem_ge := fun a ha => by
        rw [hst2_basic.1]; dsimp only [mem2]; rw [hmem2_spec.2.2.2.2.2 a (by omega), hmem_del],
      hmem_none := fun a ha hnone2 => by
        have hnone0 : lookupSgWritten st (a / dynBlockLayout.b) = none := by
          cases hm : lookupSgWritten st (a / dynBlockLayout.b) with
          | none => rfl
          | some _ =>
            have hs2 := (hlw_iff _).mpr (by rw [hm]; rfl); rw [hnone2] at hs2; simp at hs2
        have hneW : a / dynBlockLayout.b ≠ B_w := fun heq => by
          have hs0 : (lookupSgWritten st B_w).isSome := by
            rw [(sgStore_lookupSgWritten_some_iff h B_w sgId s e B_u).mpr ⟨hsg, hval, rfl⟩]; simp
          rw [← heq, hnone0] at hs0; simp at hs0
        exact ⟨fun _ => by
            rw [hst2_basic.1]; dsimp only [mem2]; rw [hmem2_spec.2.2.2.2.2 a hneW, hmem_del],
          fun hs0 => by rw [hnone0] at hs0; simp at hs0⟩,
      hmem_some := fun B' hs2 =>
        ⟨(hlw_iff B').mp hs2,
          by rw [hst2_basic.1]; dsimp only [mem2]; rw [hmem2_spec.2.2.1, hmem_del],
          fun Bu r _ hne hr => by
            rw [hst2_basic.1]; dsimp only [mem2]
            rw [hmem2_spec.2.2.2.1 B' Bu r hne hr, hmem_del]⟩ }
  have hpl_pres : PurLiveWf w st maxBu v' → PurLiveWf w st2 maxBu v' := by
    intro hpl id1 e1 s1 bu1 hsg1 hv1 hlive1
    obtain ⟨id0, e0, s0, hsg0, hv0, hp_eq, hver_eq⟩ := hbwd id1 e1 s1 bu1 hsg1 hv1
    have hlive0 : purLive st v' e0.ver bu1 = true := by
      rw [hver_eq] at hlive1
      by_cases hself : id0 = sgId ∧ s0 = s
      · obtain ⟨rfl, rfl⟩ := hself
        rw [hsg] at hsg0; cases hsg0; rw [hval] at hv0; cases hv0; rw [he_ver]
        rw [purLive_eq_ite]; split_ifs
        · rfl
        · exact hlive_u
      · simp only [hself, ↓reduceIte] at hlive1
        rw [← purLive_congr hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hlive1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpl id0 e0 s0 bu1 hsg0 hv0 hlive0
    have hptr2 : ∀ B', st2.mem (dynBlockLayout.ptrAddr B') = st.mem (dynBlockLayout.ptrAddr B') :=
      fun B' => by rw [hst2_basic.1]; dsimp only [mem2]; rw [hmem2_spec.2.2.1, hmem_del]
    refine ⟨by rw [hst2_basic.2.2.2.2.2.2.2.1]; exact h1, h2,
      by rw [hptr2, hp_eq]; exact h3, by rw [hptr2, hp_eq]; exact h4,
      fun hb1 hb2 => by
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.1] at hb1
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1] at hb2
        rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact h5 hb1 hb2,
      fun id2 e2 s2 hsg2 hv2 hlive2 => ?_⟩
    obtain ⟨id0', e0', s0', hsg0', hv0', hp_eq', hver_eq'⟩ := hbwd id2 e2 s2 bu1 hsg2 hv2
    have hlive0' : purLive st v' e0'.ver bu1 = true := by
      rw [hver_eq'] at hlive2
      by_cases hself : id0' = sgId ∧ s0' = s
      · obtain ⟨rfl, rfl⟩ := hself
        rw [hsg] at hsg0'; cases hsg0'; rw [hval] at hv0'; cases hv0'; rw [he_ver]
        rw [purLive_eq_ite]; split_ifs
        · rfl
        · exact hlive_u
      · simp only [hself, ↓reduceIte] at hlive2
        rw [← purLive_congr hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hlive2
    obtain ⟨rfl, rfl⟩ := h6 id0' e0' s0' hsg0' hv0' hlive0'
    rw [hsg0] at hsg0'; cases hsg0'
    exact (hinv2.hwf id1 e1 s1 bu1 hsg1 hv1).2.2.2.2.1 id2 e2 s2 bu1 hsg2 hv2
      (hp_eq'.trans hp_eq.symm)
  have hcur_eq : curChains st2 = curChains st1 := by
    simp only [curChains_eq]
    rw [hst2_basic.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← hold.2.2.2.1, ← hold.2.2.1]
    have hcf_nm : dstId ∉ st1.curFull := fun hm =>
      hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inl hm)))
    dsimp only [sgMap2]; rw [sgListChains_update_not_mem hcf_nm]
    cases hl1 : st1.latestSg with
    | none => rfl
    | some lid =>
      have hne_l : lid ≠ dstId := fun heq =>
        hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inr (heq ▸ hl1))))
      dsimp only; rw [Function.update_of_ne hne_l]
  have hcf_miss_eq : sgListMissing st2.sgMap st2.curFull = sgListMissing st1.sgMap st1.curFull := by
    rw [hst2_basic.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hold.2.2.2.1]
    have hcf_nm : dstId ∉ st1.curFull := fun hm =>
      hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inr (Or.inl hm)))
    exact sgListMissing_update_not_mem hcf_nm _
  have hver_ch_eq : ∀ u < st1.vCur, sgListChains st2.sgMap (st2.verSgs u) =
      sgListChains st1.sgMap (st1.verSgs u) + (if u = v' ∧ dstE1.idx.size = w then w else 0) := by
    intro u hu
    have hnm_u : dstId ∉ st1.verSgs u := fun hm =>
      hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inl ⟨u, hu, hm⟩))
    rw [hst2_basic.2.1]; dsimp only [st2, sgMap2]
    by_cases hfull_w : dstE1.idx.size = w
    · simp only [hfull_w, ↓reduceIte]
      by_cases huv : u = v'
      · subst huv
        simp only [Function.update_self, sgListChains_cons, and_self, ↓reduceIte, hfull_w]
        rw [sgListChains_update_not_mem hnm_u, Nat.add_comm]
      · simp only [Function.update_of_ne huv, huv, false_and, ↓reduceIte, Nat.add_zero]
        rw [sgListChains_update_not_mem hnm_u]
    · simp only [hfull_w, ↓reduceIte, and_false, Nat.add_zero]
      rw [sgListChains_update_not_mem hnm_u]
  have hver_miss_eq : ∀ u < st1.vCur, sgListMissing st2.sgMap (st2.verSgs u) =
      sgListMissing st1.sgMap (st1.verSgs u) := by
    intro u hu
    have hnm_u : dstId ∉ st1.verSgs u := fun hm =>
      hdst_nact1 ((mem_allActiveSgIds_iff st1 dstId).mpr (Or.inl ⟨u, hu, hm⟩))
    rw [hst2_basic.2.1]; dsimp only [st2, sgMap2]
    by_cases hfull_w : dstE1.idx.size = w
    · simp only [hfull_w, ↓reduceIte]
      by_cases huv : u = v'
      · subst huv
        simp only [Function.update_self, sgListMissing_cons, hfull_w, Nat.sub_self, Nat.zero_add]
        exact sgListMissing_update_not_mem hnm_u _
      · rw [Function.update_of_ne huv]; exact sgListMissing_update_not_mem hnm_u _
    · simp only [hfull_w, ↓reduceIte]; exact sgListMissing_update_not_mem hnm_u _
  have hv1_mem : v' ∈ Finset.range st1.vCur := Finset.mem_range.mpr (by rw [hd.hvc]; exact hv'_lt)
  have hold_ch2 : oldChains st2 = oldChains st1 + (if dstE1.idx.size = w then w else 0) := by
    simp only [oldChains_eq]; rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hd.hvc]
    rw [← Finset.add_sum_erase _ _ hv1_mem, ← Finset.add_sum_erase _ _ hv1_mem,
      hver_ch_eq v' (by rw [hd.hvc]; exact hv'_lt)]
    have hrest : ((Finset.range st1.vCur).erase v').sum
        (fun u => sgListChains st2.sgMap (st2.verSgs u)) =
        ((Finset.range st1.vCur).erase v').sum
          (fun u => sgListChains st1.sgMap (st1.verSgs u)) :=
      Finset.sum_congr rfl fun u hu => by
        have h1 := Finset.mem_erase.mp hu
        rw [hver_ch_eq u (Finset.mem_range.mp h1.2)]; simp [h1.1]
    rw [hrest]; simp only [true_and]; omega
  have hgold2 : sgGoldNum st2 = sgGoldNum st1 + (if dstE1.idx.size = w then v' * w else 0) := by
    simp only [sgGoldNum_eq]; rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hd.hvc, hcur_eq]
    rw [← Finset.add_sum_erase _ _ hv1_mem, ← Finset.add_sum_erase _ _ hv1_mem,
      hver_ch_eq v' (by rw [hd.hvc]; exact hv'_lt)]
    have hrest : ((Finset.range st1.vCur).erase v').sum
        (fun u => u * sgListChains st2.sgMap (st2.verSgs u)) =
        ((Finset.range st1.vCur).erase v').sum
          (fun u => u * sgListChains st1.sgMap (st1.verSgs u)) :=
      Finset.sum_congr rfl fun u hu => by
        have h1 := Finset.mem_erase.mp hu
        rw [hver_ch_eq u (Finset.mem_range.mp h1.2)]; simp [h1.1]
    rw [hrest]; simp only [true_and]; split_ifs <;> ring
  have hmiss2_eq1 : sgMissingSlots st2 = sgMissingSlots st1 := by
    simp only [sgMissingSlots_eq]
    rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hd.hvc, hcf_miss_eq]
    congr 1; exact Finset.sum_congr rfl fun u hu => hver_miss_eq u (Finset.mem_range.mp hu)
  have hmiss1_exact : sgMissingSlots st1 + (if e.idx.size = 1 then w - 1 else 0) =
      sgMissingSlots st + (if 1 < e.idx.size then 1 else 0) := by
    simp only [sgMissingSlots_eq]; rw [hd.hvc, hold.2.2.2.1]
    have hcf1_m : sgListMissing st1.sgMap st.curFull = sgListMissing st.sgMap st.curFull := by
      refine sgListMissing_congr fun id hid => hold.2.2.2.2.1 id ?_
      intro heq; subst id; obtain ⟨e', he', _, hv', _⟩ := h.hcur_full sgId hid
      rw [hsg] at he'; cases he'; omega
    rw [hcf1_m]
    have hv_mem : v ∈ Finset.range st.vCur := Finset.mem_range.mpr hv_lt
    rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
    have hrest : ((Finset.range st.vCur).erase v).sum
        (fun u => sgListMissing st1.sgMap (st1.verSgs u)) =
        ((Finset.range st.vCur).erase v).sum (fun u => sgListMissing st.sgMap (st.verSgs u)) :=
      Finset.sum_congr rfl fun u hu => by
        have h1 := Finset.mem_erase.mp hu
        rw [hold.2.2.2.2.2.1 u (by omega)]
        refine sgListMissing_congr fun id hid => hold.2.2.2.2.1 id ?_
        intro heq; subst heq
        exact verSgs_disj h (Finset.mem_range.mp h1.2) hv_lt h1.1 hmem_v hid
    rw [hrest]
    have hnd_v := verSgs_nodup h hv_lt
    have hbr := hhold_br
    by_cases hsz1 : e.idx.size = 1
    · simp only [hsz1, ↓reduceIte] at hbr ⊢
      simp only [show ¬(1 < 1) by omega, ↓reduceIte, Nat.add_zero]
      rw [hbr.2]
      have hcongr : sgListMissing st1.sgMap (listEraseOne sgId (st.verSgs v)) =
          sgListMissing st.sgMap (listEraseOne sgId (st.verSgs v)) :=
        sgListMissing_congr fun id hid =>
          hold.2.2.2.2.1 id ((listEraseOne_mem_iff hnd_v).mp hid).2
      rw [hcongr]
      have her := sgListMissing_listEraseOne hnd_v hmem_v hsg
      rw [hsz1] at her; omega
    · have hgt1 : 1 < e.idx.size := by omega
      simp only [hsz1, hgt1, ↓reduceIte, Nat.add_zero] at hbr ⊢
      rw [hbr.2]
      have hupd : sgListMissing st1.sgMap (st.verSgs v) =
          sgListMissing (Function.update st.sgMap sgId (some (e.deleteChain s))) (st.verSgs v) :=
        sgListMissing_congr fun id _ => by
          by_cases hid : id = sgId
          · subst hid; simp [hbr.1]
          · rw [Function.update_of_ne hid]; exact hold.2.2.2.2.1 id hid
      rw [hupd]
      have hu := sgListMissing_update_mem hnd_v hmem_v hsg (e₂ := e.deleteChain s)
      have hle_w := SubgroupEntry.size_le_w he_inv
      rw [hdel_e.2.2.1] at hu; omega
  have hold_sg2_eq : oldSubgroups st2 + dstOpt'.toList.length = oldSubgroups st1 + 1 := by
    have h1 := htot_cnt2
    simp only [sgTotalCount_eq] at h1
    change (oldSubgroups st2 + st2.curFull.length + if st2.latestSg.isSome then 1 else 0) +
        dstOpt'.toList.length =
      (oldSubgroups st1 + st1.curFull.length + if st1.latestSg.isSome then 1 else 0) + 1 at h1
    rw [hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← hold.2.2.2.1, ← hold.2.2.1] at h1
    omega
  have hold_sg1_eq : oldSubgroups st1 + (if e.idx.size = 1 then 1 else 0) = oldSubgroups st := by
    simp only [oldSubgroups_eq]; rw [hd.hvc]
    have hv_mem : v ∈ Finset.range st.vCur := Finset.mem_range.mpr hv_lt
    rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
    have hrest : ((Finset.range st.vCur).erase v).sum (fun u => (st1.verSgs u).length) =
        ((Finset.range st.vCur).erase v).sum (fun u => (st.verSgs u).length) :=
      Finset.sum_congr rfl fun u hu => by
        rw [hold.2.2.2.2.2.1 u (by have := (Finset.mem_erase.mp hu).1; omega)]
    rw [hrest]
    have hbr := hhold_br
    by_cases hsz1 : e.idx.size = 1
    · simp only [hsz1, ↓reduceIte] at hbr ⊢
      rw [hbr.2]; have := listEraseOne_length_mem hmem_v; omega
    · simp only [hsz1, ↓reduceIte] at hbr ⊢; rw [hbr.2]; omega
  have hex_ch2 : extraSgChains st2.sgMap dstOpt' =
      if dstE1.idx.size = w then 0 else dstE1.idx.size := by
    simp only [extraSgChains_eq]; dsimp only [dstOpt']
    split_ifs
    · rfl
    · rw [hst2_basic.2.1]; simp [sgMap2]
  have hex_m2 : extraSgMissing st2.sgMap dstOpt' = w - dstE1.idx.size := by
    unfold extraSgMissing; dsimp only [dstOpt']
    split_ifs with hw
    · dsimp only; omega
    · rw [hst2_basic.2.1]; simp [sgMap2]
  have hex_m0 : extraSgMissing st.sgMap dstOpt =
      if dstOpt.isSome then w - dstE.idx.size else 0 := by
    rcases Option.eq_none_or_eq_some dstOpt with hdo | ⟨did, hdo⟩
    · simp [hdo, extraSgMissing]
    · have hde0 : st.sgMap did = some dstE := (hdst_some did hdo).2.2.1
      simp [hdo, extraSgMissing, hde0]
  have hdst_sz_mod : extraSgChains st2.sgMap dstOpt' =
      (extraSgChains st.sgMap dstOpt + 1) % w := by
    rw [hex_ch2, hE1_sz, hdstE_sz]
    by_cases hw : extraSgChains st.sgMap dstOpt + 1 = w
    · simp [hw]
    · simp only [hw, ↓reduceIte]; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hdst_some_iff : dstOpt'.isSome ↔ (extraSgChains st.sgMap dstOpt + 1) % w ≠ 0 := by
    dsimp only [dstOpt']
    by_cases hw : dstE1.idx.size = w
    · have h1 : extraSgChains st.sgMap dstOpt + 1 = w := by omega
      simp [hw, h1]
    · have hlt : extraSgChains st.sgMap dstOpt + 1 < w := by omega
      have hpos_m : (extraSgChains st.sgMap dstOpt + 1) % w ≠ 0 := by
        rw [Nat.mod_eq_of_lt hlt]; omega
      simp [hw, hpos_m]
  have hvs_v'_eq : st2.verSgs v' =
      let base := if v = v' ∧ e.idx.size = 1 then listEraseOne sgId (st.verSgs v')
        else st.verSgs v'
      if dstE1.idx.size = w then dstId :: base else base := by
    have h1 : st1.verSgs v' = if v = v' ∧ e.idx.size = 1 then listEraseOne sgId (st.verSgs v')
        else st.verSgs v' := by
      by_cases hvv : v = v'
      · subst hvv; have hbr := hhold_br
        by_cases hsz1 : e.idx.size = 1
        · simp only [hsz1, and_self, ↓reduceIte] at hbr ⊢; exact hbr.2
        · simp only [hsz1, and_false, ↓reduceIte] at hbr ⊢; exact hbr.2
      · simp only [hvv, false_and, ↓reduceIte]; exact hold.2.2.2.2.2.1 v' (by omega)
    dsimp only [st2]; by_cases hw : dstE1.idx.size = w <;> simp [hw, h1]
  have hdst_ne_other : ∀ id e0, st.sgMap id = some e0 → id ≠ sgId → dstOpt ≠ some id →
      id ≠ dstId := by
    intro id e0 hsg0 hid hnd heq; subst heq
    have hsg1 : st1.sgMap dstId = some e0 := (hold.2.2.2.2.1 dstId hid).trans hsg0
    have hm1 := (hd.hinv.hdom dstId).mpr (by simp [hsg1])
    rw [List.mem_append] at hm1
    have hact1 : dstId ∈ allActiveSgIds st1 := hm1.resolve_right fun hex => by
      cases hdo : dstOpt with
      | none => rw [hdo] at hex; simp at hex
      | some did =>
        rw [hdo] at hex; simp only [Option.toList_some, List.mem_singleton] at hex
        exact hnd (by rw [hdo, hex])
    exact hdst_nact1 hact1
  exact ⟨dstId, ns, dstE1,
    { hinv := hinv2, hpur := hpur2,
      hfull := hst2_basic.2.2.2.2.2.1, hN := hst2_basic.2.2.2.2.2.2.1,
      ht := hst2_basic.2.2.2.2.2.2.2.1, hinit := hst2_basic.2.2.2.2.2.2.2.2.1,
      huc := hst2_basic.2.2.2.2.2.2.2.2.2.1, hbb := hst2_basic.2.2.2.2.2.2.2.2.2.2.1,
      hbe := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1, hbv01 := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hbv10 := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hvd := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hvc := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hcf := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hlat := hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hsg_dst := by rw [hst2_basic.2.1]; simp [sgMap2],
      hdstOpt'_eq := rfl, hgt1 := hdst_ne_sg_gt1,
      hvs_other := fun u huv huv' => by
        have h1 := hold.2.2.2.2.2.1 u (by omega)
        dsimp only [st2]; split_ifs
        · dsimp only; rw [Function.update_of_ne huv', h1]
        · exact h1,
      hvs_v_ne := fun hne => by
        have hbr := hhold_br
        dsimp only [st2]
        by_cases hw : dstE1.idx.size = w
        · simp only [hw, ↓reduceIte]; rw [Function.update_of_ne hne]
          by_cases hsz1 : e.idx.size = 1 <;> (simp only [hsz1, ↓reduceIte] at hbr ⊢; exact hbr.2)
        · simp only [hw, ↓reduceIte]
          by_cases hsz1 : e.idx.size = 1 <;> (simp only [hsz1, ↓reduceIte] at hbr ⊢; exact hbr.2),
      hvs_v'_eq := hvs_v'_eq,
      hsg_other := fun id hid1 hid2 => by
        rw [hst2_basic.2.1]; dsimp only [sgMap2]
        rw [Function.update_of_ne hid2]; exact hold.2.2.2.2.1 id hid1,
      hdst_not_v' := fun id hid hne => by
        have hm1 : id ∈ st1.verSgs v' := by
          by_cases hvv : v = v'
          · subst hvv; have hbr := hhold_br
            by_cases hsz1 : e.idx.size = 1
            · simp only [hsz1, ↓reduceIte] at hbr
              rw [hbr.2]; exact (listEraseOne_mem_iff (verSgs_nodup h hv_lt)).mpr ⟨hid, hne⟩
            · simp only [hsz1, ↓reduceIte] at hbr; rw [hbr.2]; exact hid
          · rw [hold.2.2.2.2.2.1 v' (by omega)]; exact hid
        exact fun heq => hdst_not_v' (heq ▸ hm1),
      hdst_ne_other := hdst_ne_other,
      hE1_sz := by omega, hE1_ver := hE1_ver.trans hdstE_ver, hE1_chains := hE1_chains,
      hpl_wf := hpl_pres, hfwd := hfwd, hbwd := hbwd,
      heff_chains := by
        unfold effChains; simp only [sgTotalChains_eq]; rw [hold_ch2, hcur_eq, hex_ch2, hold.2.1]
        have h1 := hold.1; split_ifs <;> omega,
      heff_gold := by
        unfold effGoldNum; rw [hgold2, hex_ch2]
        have hg1 := hd.hgold; rw [he_ver] at hg1
        have hsz_e1 : dstE1.idx.size = extraSgChains st.sgMap dstOpt + 1 := by omega
        by_cases hfull_w : dstE1.idx.size = w
        · simp only [hfull_w, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          have hw_eq : w = extraSgChains st.sgMap dstOpt + 1 := by omega
          have hmul : v' * w = v' * extraSgChains st.sgMap dstOpt + v' := by
            conv_lhs => rw [hw_eq]
            ring
          omega
        · simp only [hfull_w, ↓reduceIte]
          have hmul : v' * dstE1.idx.size = v' * extraSgChains st.sgMap dstOpt + v' := by
            rw [hsz_e1]; ring
          omega,
      heff_miss := by
        unfold effMissing; rw [hmiss2_eq1, hex_m2, hex_m0]
        have hsz_e1 : dstE1.idx.size = dstE.idx.size + 1 := hE1_sz
        have hdst_lt : dstE.idx.size < w := hdstE_lt
        rcases Option.eq_none_or_eq_some dstOpt with hdo | ⟨did, hdo⟩
        · have h0 : dstE.idx.size = 0 := by
            have := hdstE_sz; rw [hdo] at this; exact this
          simp only [hdo, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
            Option.isNone_none, and_true, Nat.add_zero]
          by_cases hsz1 : e.idx.size = 1
          · simp [hsz1] at hmiss1_exact ⊢; omega
          · have hgt : 1 < e.idx.size := by omega
            simp [hsz1, hgt] at hmiss1_exact ⊢; omega
        · simp only [hdo, Option.isSome_some, and_true, Option.isNone_some, Bool.false_eq_true,
            and_false, ↓reduceIte, Nat.add_zero]
          by_cases hsz1 : e.idx.size = 1
          · simp [hsz1] at hmiss1_exact ⊢; omega
          · have hgt : 1 < e.idx.size := by omega
            simp [hsz1, hgt] at hmiss1_exact ⊢; omega,
      hdst'_sz := hdst_sz_mod, hdst'_some := hdst_some_iff,
      hold_cnt := by
        rw [hold_sg2_eq]
        rcases Option.eq_none_or_eq_some dstOpt with hdo | ⟨did, hdo⟩
        · simp only [hdo, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
            Option.isNone_none, and_true, Option.toList_none, List.length_nil, Nat.add_zero]
          by_cases hsz1 : e.idx.size = 1
          · simp [hsz1] at hold_sg1_eq ⊢; omega
          · have hgt : 1 < e.idx.size := by omega
            simp [hsz1, hgt] at hold_sg1_eq ⊢; omega
        · simp only [hdo, Option.isSome_some, and_true, Option.isNone_some, Bool.false_eq_true,
            and_false, ↓reduceIte, Option.toList_some, List.length_singleton, Nat.add_zero]
          by_cases hsz1 : e.idx.size = 1
          · simp [hsz1] at hold_sg1_eq ⊢; omega
          · simp [hsz1] at hold_sg1_eq ⊢; omega,
      hbv01_cnt := by
        simp only [activeBv01Count_eq]
        rw [hst2_basic.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.1],
      hbv10_cnt := by
        simp only [activeBv10Count_eq]
        rw [hst2_basic.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
      hfree := by
        simp only [dynFreeBlocks_eq, activeBv01Count_eq]
        rw [hst2_basic.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.1, hst2_basic.2.2.2.2.2.2.2.2.2.2.2.1,
          hst2_basic.2.2.2.2.2.2.2.2.2.2.2.2.1] }⟩

end Papers.arxiv_1803_09675
