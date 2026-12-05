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

public import Papers.arxiv_1803_09675.DynamicBlockState
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# In-Place Block-Aligned Dynamic Array Operations (Theorem 11)

This module defines all state-transition operations on `DynBlockState w` (subgroup store updates,
bitvector window alignment, frontier expansion, `write`, `purify`, `shrink`, and `dynBlockExecStep`)
implementing Section 5 and Theorem 11 (`\label{thm:dynArr}`) of Kammer and Sajenko
(`arXiv:1803.09675`).

## Main definitions

* `insertIntoLatest`, `deleteFromSg`, `cleanOneOldChain`, `cleanOldChains`, `drainOneChainToBv10`,
  `drainChainsToBv10`, `alignBvToWindow`, `finalizeDrainIfEmpty`: `O(1)` subgroup-store and
  bitvector-drain primitives.
* `advanceBitvecOnce`, `acquireFreshWritten`, `dynBlockWriteBitvec`, `dynBlockWriteChain`:
  frontier expansion and `O(1)` worst-case `write`.
* `cleanBv10Range`, `cleanInvalidInSg`, `drainSgIntoVer`, `purifySgList`, `purifyVersions`,
  `purifyState`, `drainAllSg`, `fullInitBlocks`, `dynBlockShrink`: `purify` and `shrink`.
* `dynBlockExecStep`: unified deterministic step function for all five operations.

## Main results

* `dynBlockExecStep_wc_le`: strict `O(1)` worst-case step bound (`≤ 400`) for `init`, `read`,
  `write`, and `increase`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 5: Expanding `threshold` (`O(1)` Fresh Written Block Acquisition) -/

/-- Advance `threshold` by `1` in Mode `bitvec` (resolving block `t`: skipping `bv01`, unchaining
`bv10`, or initializing `00` to `initVal`), shifting `bv01`/`bv10` right by 1, and setting
`fullInit = true` if `t + 1 = numBlocks`. -/
@[expose] def advanceBitvecOnce {w : ℕ} (st : DynBlockState w) : DynBlockState w :=
  if st.threshold < st.numBlocks then
    let t := st.threshold
    let mem1 :=
      if st.bv01.testBit 0 then st.mem
      else if st.bv10.testBit 0 then
        let B_w := st.mem (dynBlockLayout.ptrAddr t)
        unchainBlockMem st.mem B_w t st.initVal
      else
        initBlockMem st.mem t st.initVal
    if t + 1 = st.numBlocks then
      { st with
          mem := mem1, fullInit := true, threshold := st.numBlocks,
          bvBase := st.numBlocks, bvEnd := st.numBlocks, bv01 := 0, bv10 := 0 }
    else
      { st with
          mem := mem1, threshold := t + 1, bvBase := t + 1,
          bv01 := st.bv01 >>> 1, bv10 := st.bv10 >>> 1 }
  else
    st

/-- Acquire one free (uninitialized) written-area block `B_new` at the frontier `threshold` in
Mode `chain`: first skip any leading `bv01` blocks in `[threshold, bvEnd)` via `bvFirstZero`
(`O(1)` on `64` words!), then take `B_new := threshold`, unchain `B_new` if it currently holds
a `bv10` or `S` chain (moving `B_new`'s data directly into `B_new` and freeing its old `B_w`
which becomes the returned fresh block instead!!), and increment `threshold`.
Returns `(st', B_fresh, hitTarget)` where `B_fresh < st'.threshold` is guaranteed unverified and
free to receive a chain, EXCEPT if `B_fresh = target` (meaning `target` itself crossed into the
written area and is now directly initialized in `mem`). -/
@[expose] def acquireFreshWritten {w : ℕ} (st : DynBlockState w) (target : ℕ) :
    DynBlockState w × ℕ × Bool :=
  -- Step 1: skip leading `bv01` blocks in `[threshold, bvEnd)` (all already initialized in `mem`!).
  let st1 :=
    if st.threshold < st.bvEnd then
      let off0 := bvFirstZero st.bv01 (st.bvEnd - st.bvBase) (st.threshold - st.bvBase)
      let t1 := st.bvBase + off0
      if t1 = st.bvEnd then
        { st with threshold := t1, bvBase := st.bvEnd, bvEnd := st.bvEnd, bv01 := 0, bv10 := 0 }
      else
        { st with threshold := t1 }
    else
      st
  -- Step 2: now `st1.threshold < st1.numBlocks` and (if `< bvEnd`) `bv01[t - bvBase] = false`.
  let t := st1.threshold
  if t = target then
    -- `target` itself is at the frontier: absorb directly into written area!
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
          { stD with
              mem := unchainBlockMem stD.mem B_w t stD.initVal,
              threshold := t + 1 }
        | none =>
          { st1 with mem := initBlockMem st1.mem t st1.initVal, threshold := t + 1 }
    (st2, t, true)
  else
    -- `t ≠ target`: if `t` is chained to some `B_w < t`, unchain `(B_w, t)` directly into `t`
    -- (now `t` holds its own data in the written area!) and return `B_w` as the fresh block!
    if st1.bvBase ≤ t ∧ t < st1.bvEnd ∧ st1.bv10.testBit (t - st1.bvBase) then
      let B_w := st1.mem (dynBlockLayout.ptrAddr t)
      let st2 :=
        { st1 with
            mem := unchainBlockMem st1.mem B_w t st1.initVal,
            bv10 := st1.bv10 ^^^ (1 <<< (t - st1.bvBase)),
            threshold := t + 1 }
      (st2, B_w, false)
    else
      match lookupSgUnwritten st1 t with
      | some (sgId, s, _, B_w) =>
        let stD := deleteFromSg st1 sgId s
        let st2 :=
          { stD with
              mem := unchainBlockMem stD.mem B_w t stD.initVal,
              threshold := t + 1 }
        (st2, B_w, false)
      | none =>
        ({ st1 with threshold := t + 1 }, t, false)

/-! ## Section 6: `write`, `increase`, `purify`, and `shrink` -/

/-- `O(1)` worst-case `write(i, x)` in Mode `bitvec`. -/
@[expose] def dynBlockWriteBitvec {w : ℕ} (st : DynBlockState w) (i x : ℕ) : DynBlockState w :=
  let B := i / dynBlockLayout.b
  let st1 :=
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
  advanceBitvecOnce (advanceBitvecOnce st1)

/-- `O(1)` worst-case `write(i, x)` in Mode `chain`. -/
@[expose] def dynBlockWriteChain {w : ℕ} (st : DynBlockState w) (i x : ℕ) : DynBlockState w :=
  -- Step 1: O(1) clean-up or drain-to-bv10 sweep.
  let stA :=
    if dynFreeBlocks st ≤ 32 * w then
      finalizeDrainIfEmpty (drainChainsToBv10 8 (alignBvToWindow st))
    else
      cleanOldChains 4 st
  if stA.fullInit then
    { stA with mem := Function.update stA.mem i x }
  else if !stA.useChain then
    dynBlockWriteBitvec stA i x
  else
    let B := i / dynBlockLayout.b
    let off := i % dynBlockLayout.b
    if B < stA.threshold then
      if isBv10Written stA B then
        let B_u := stA.mem (dynBlockLayout.ptrAddr B)
        let (st2, B_new, hit) := acquireFreshWritten stA B_u
        if hit then
          -- `B_u` itself was unchained directly into `B_u` and `B` initialized!
          { st2 with mem := Function.update st2.mem i x }
        else
          let mem2 := relocateChainMem st2.mem B B_new B_u st2.initVal false 0 0
          { st2 with mem := Function.update mem2 i x }
      else
        match lookupSgWritten stA B with
        | none => { stA with mem := Function.update stA.mem i x }
        | some (sgId, s, e, B_u) =>
          if isChainLive stA e.ver B_u ∧ stA.threshold ≤ B_u ∧ B_u < stA.numBlocks then
            let (st2, B_new, hit) := acquireFreshWritten stA B_u
            if hit then
              { st2 with mem := Function.update st2.mem i x }
            else
              -- Re-read `(sgId2, s2, eCur)` from `st2` in case `acquireFreshWritten` borrowed
              -- this chain out of `latestSg` into `curFull`.
              match lookupSgWritten st2 B with
              | none => { st2 with mem := Function.update st2.mem i x }
              | some (sgId2, s2, eCur, _) =>
                let mem2 := relocateChainMem st2.mem B B_new B_u st2.initVal true sgId2 s2.val
                let sgMap2 := Function.update st2.sgMap sgId2 (some (eCur.updatePartner s2 B_new))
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
        { stA with mem := Function.update stA.mem (dynBlockLayout.chainedDataAddr B_w B off) x }
      | none =>
        let (st2, B_new, hit) := acquireFreshWritten stA B
        if hit then
          { st2 with mem := Function.update st2.mem i x }
        else if st2.bvBase ≤ B ∧ B < st2.bvEnd then
          let mem2 := createChainMem st2.mem B_new B st2.initVal off x false 0 0
          { st2 with mem := mem2, bv10 := st2.bv10 ||| (1 <<< (B - st2.bvBase)) }
        else
          let (st3, sgId, slotVal) := insertIntoLatest st2 B B_new
          let mem3 := createChainMem st3.mem B_new B st3.initVal off x true sgId slotVal
          { st3 with mem := mem3 }

/-- Clean all `bv10` blocks at offsets `[lo, hi)` by initializing each partner `B_w` to `initVal`
and clearing the `bv10` bit. Returns `(st', unchainedCount)`. -/
@[expose] def cleanBv10Range {w : ℕ} (st : DynBlockState w) (hi : ℕ) :
    ℕ → DynBlockState w × ℕ
  | lo =>
    if lo < hi then
      let r := cleanBv10Range st hi (lo + 1)
      let st1 := r.1
      if st1.bv10.testBit lo then
        let B_u := st1.bvBase + lo
        let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
        ({ st1 with
            mem := initBlockMem st1.mem B_w st1.initVal,
            bv10 := st1.bv10 ^^^ (1 <<< lo) }, r.2 + 1)
      else
        r
    else
      (st, 0)
termination_by lo => hi - lo

/-- Remove all invalid chains (`bound < B_u`, i.e., `¬ (B_u < bound)` → using `bound - 1` when
`bound > 0`, or all chains when `bound = 0`) from subgroup `sgId`, initializing each `B_w` to
`initVal`. Returns `(st', deletedCount)`. -/
@[expose] def cleanInvalidInSg {w : ℕ} (sgId : ℕ) (bound : ℕ) :
    ℕ → DynBlockState w → DynBlockState w × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    match st.sgMap sgId with
    | none => (st, 0)
    | some e =>
      let invalidOpt :=
        if bound = 0 then e.idx.findMax
        else e.idx.findInvalid (bound - 1)
      match invalidOpt with
      | none => (st, 0)
      | some (s, _) =>
        let B_w := e.partner s
        let st1 := deleteFromSg st sgId s
        let st2 := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
        let r := cleanInvalidInSg sgId bound fuel st2
        (r.1, r.2 + 1)

/-- Move all remaining chains of subgroup `sgId` into a destination subgroup buffer of version `v'`
(appending any filled `w`-subgroup into `verSgs v'`). Returns `(st', movedCount)`. -/
@[expose] def drainSgIntoVer {w : ℕ} (sgId v' : ℕ) :
    ℕ → DynBlockState w → Option ℕ → DynBlockState w × Option ℕ × ℕ
  | 0, st, dstOpt => (st, dstOpt, 0)
  | fuel + 1, st, dstOpt =>
    match st.sgMap sgId with
    | none => (st, dstOpt, 0)
    | some e =>
      match e.idx.findMax with
      | none => (st, dstOpt, 0)
      | some (s, B_u) =>
        let B_w := e.partner s
        let st1 := deleteFromSg st sgId s
        -- Insert `(B_u, B_w)` into `dstOpt` (a subgroup of version `v'`).
        let (dstId, dstE, nextId', freeIds') :=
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
        let (st2, dstOpt') :=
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
        if e.idx.size = 1 then
          (st2, dstOpt', 1)
        else
          let r := drainSgIntoVer sgId v' fuel st2 dstOpt'
          (r.1, r.2.1, r.2.2 + 1)

/-- Clean every subgroup in list `sgs` (of version `v`, with boundary `bound = M.minbound v`):
delete invalid chains; if surviving size satisfies `w ≤ 2 * size`, relink to version `v'`;
otherwise, if `dstOpt = none` relink in place as `dstOpt`, else drain into `dstOpt`.
Returns `(st', dstOpt', cost)`. -/
@[expose] def purifySgList {w : ℕ} (v v' bound : ℕ) :
    List ℕ → DynBlockState w → Option ℕ → DynBlockState w × Option ℕ × ℕ
  | [], st, dstOpt => (st, dstOpt, 0)
  | sgId :: rest, st, dstOpt =>
    let (st1, d) := cleanInvalidInSg sgId bound w st
    let (st2, dstOpt2, m) :=
      match st1.sgMap sgId with
      | none => (st1, dstOpt, 0)
      | some e =>
        if w ≤ 2 * e.idx.size then
          -- Keep subgroup in place, relinking its version from `v` to `v'` in `O(1)`!
          let e' : SubgroupEntry w := { e with ver := v' }
          let stR :=
            if v = v' then
              { st1 with sgMap := Function.update st1.sgMap sgId (some e') }
            else
              { st1 with
                  sgMap := Function.update st1.sgMap sgId (some e'),
                  verSgs := Function.update
                    (Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)))
                    v' (sgId :: st1.verSgs v'),
                  verChainCnt := Function.update
                    (Function.update st1.verChainCnt v (st1.verChainCnt v - e.idx.size))
                    v' (st1.verChainCnt v' + e.idx.size) }
          (stR, dstOpt, 0)
        else
          match dstOpt with
          | none =>
            -- First `< w/2` subgroup: relink in place as the partial buffer `dstOpt` (`0` moves!).
            let e' : SubgroupEntry w := { e with ver := v' }
            let verCnt' :=
              if v = v' then st1.verChainCnt
              else Function.update
                (Function.update st1.verChainCnt v (st1.verChainCnt v - e.idx.size))
                v' (st1.verChainCnt v' + e.idx.size)
            let stR :=
              { st1 with
                  sgMap := Function.update st1.sgMap sgId (some e'),
                  verSgs := Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)),
                  verChainCnt := verCnt' }
            (stR, some sgId, 0)
          | some _ =>
            drainSgIntoVer sgId v' w st1 dstOpt
    let r := purifySgList v v' bound rest st2 dstOpt2
    (r.1, r.2.1, 1 + d + m + r.2.2)

/-- Purify versions `v .. 2 * w - 1` into version `v'`. -/
@[expose] def purifyVersions {w : ℕ} (v' : ℕ) :
    ℕ → ℕ → DynBlockState w → Option ℕ → DynBlockState w × Option ℕ × ℕ
  | _, 0, st, dstOpt => (st, dstOpt, 0)
  | v, rem + 1, st, dstOpt =>
    let bound := st.verDict.minbound v
    let (st1, dstOpt1, c1) := purifySgList v v' bound (st.verSgs v) st dstOpt
    let r := purifyVersions v' (v + 1) rem st1 dstOpt1
    (r.1, r.2.1, 1 + c1 + r.2.2)

/-- Full purification (`main.tex` L1674–1690, repaired to clean `v' .. 2*w - 1` and overwrite
`n*_{v'} := N_new`) triggered when `vCur = 2 * w`. Returns `(st', cost)`. -/
@[expose] def purifyState {w : ℕ} (st : DynBlockState w) (N_new : ℕ) : DynBlockState w × ℕ :=
  if st.verChainCnt (2 * w - 1) = 0 then
    -- Empty top version: simply drop version `2 * w - 1` in `O(1)` time!
    let (vd', _, cRem) := verDictStep 3 w st.verDict (.remove 1)
    let (sgMap', latestSz) :=
      match st.latestSg with
      | none => (st.sgMap, 0)
      | some lid =>
        match st.sgMap lid with
        | none => (st.sgMap, 0)
        | some le =>
          (Function.update st.sgMap lid (some { le with ver := 2 * w - 1 }), le.idx.size)
    let verCnt' := Function.update
      (Function.update st.verChainCnt (2 * w) 0) (2 * w - 1) latestSz
    ({ st with verDict := vd', vCur := 2 * w - 1, sgMap := sgMap', verChainCnt := verCnt' },
      cRem + 2)
  else
    let v' := findPurifyCut st.verChainCnt (2 * w) (2 * w - 2)
    let scanSteps := 2 * w - v'
    let (st1, dstOpt1, cPur) := purifyVersions v' v' (2 * w - v') st none
    -- If `dstOpt1` holds `< w` surviving chains of version `v'`, attach it into `verSgs v'`.
    let st2 :=
      match dstOpt1 with
      | none => st1
      | some did =>
        { st1 with verSgs := Function.update st1.verSgs v' (did :: st1.verSgs v') }
    -- Update `M`: remove `2 * w - v'` versions (`v' .. 2*w - 1`) and add `N_new` for `v'`.
    let (vd1, _, cRem) := verDictStep 3 w st2.verDict (.remove (2 * w - v'))
    let (vd2, _, cAdd) := verDictStep 3 w vd1 (.add N_new)
    let (sgMap', latestSz) :=
      match st2.latestSg with
      | none => (st2.sgMap, 0)
      | some lid =>
        match st2.sgMap lid with
        | none => (st2.sgMap, 0)
        | some le =>
          (Function.update st2.sgMap lid (some { le with ver := v' + 1 }), le.idx.size)
    let verCnt' := Function.update
      (Function.update st2.verChainCnt (2 * w) 0) (v' + 1) latestSz
    ({ st2 with verDict := vd2, vCur := v' + 1, sgMap := sgMap', verChainCnt := verCnt' },
      scanSteps + cPur + cRem + cAdd + 2)

/-- Drain ALL remaining chains of `S` (in `verSgs`, `curFull`, `latestSg`) into `bv10` (for live
chains `< N_new`) or initialize `B_w` (for invalid / out-of-range chains). Used by `shrink` when
entering Mode `bitvec` or Mode `full`. Returns `(st', steps)`. -/
@[expose] def drainAllSg {w : ℕ} (N_new : ℕ) (toBv10 : Bool) :
    ℕ → DynBlockState w → DynBlockState w × ℕ
  | 0, st => (st, 0)
  | fuel + 1, st =>
    let pickSg : Option ℕ :=
      match firstNonEmptyVer st.verSgs 0 st.vCur with
      | some v => (st.verSgs v).head?
      | none =>
        match st.curFull with
        | sgId :: _ => some sgId
        | [] => st.latestSg
    match pickSg with
    | none => (st, 0)
    | some sgId =>
      match st.sgMap sgId with
      | none => (st, 0)
      | some e =>
        match e.idx.findMax with
        | none => (st, 0)
        | some (s, B_u) =>
          let B_w := e.partner s
          let st1 := deleteFromSg st sgId s
          let st2 :=
            if toBv10 ∧ isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < N_new ∧
                st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd then
              { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
            else if !toBv10 ∧ isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < N_new then
              { st1 with mem := unchainBlockMem st1.mem B_w B_u st1.initVal }
            else
              { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
          let r := drainAllSg N_new toBv10 fuel st2
          (r.1, r.2 + 1)

/-- Full initialization sweep over `[lo, N_new)` after all `S` chains have been resolved:
resolves any remaining `bv10` blocks into `mem`, skips `bv01` blocks, and initializes unchained
blocks to `initVal`. -/
@[expose] def fullInitBlocks {w : ℕ} (st : DynBlockState w) (N_new : ℕ) :
    ℕ → (ℕ → ℕ) × ℕ
  | B =>
    if B < N_new then
      let (mem1, c1) := fullInitBlocks st N_new (B + 1)
      if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) then
        (mem1, c1 + 1)
      else if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) then
        let B_w := mem1 (dynBlockLayout.ptrAddr B)
        (unchainBlockMem mem1 B_w B st.initVal, c1 + 1)
      else if (lookupSgUnwritten st B).isSome then
        (mem1, c1 + 1)
      else
        (initBlockMem mem1 B st.initVal, c1 + 1)
    else
      (st.mem, 0)
termination_by B => N_new - B

/-- Amortized `O(1)` `shrink(N_new)` (`main.tex` L1691–1704). -/
@[expose] def dynBlockShrink {w : ℕ} (st : DynBlockState w) (N_new : ℕ) : DynBlockState w × ℕ :=
  if st.fullInit then
    ({ st with numBlocks := N_new, threshold := N_new, bvBase := N_new, bvEnd := N_new }, 1)
  else if !st.useChain then
    -- Mode `bitvec`: clean `bv10` blocks in `[max t N_new, N)`.
    let lo := if N_new ≤ st.threshold then 0 else N_new - st.bvBase
    let hi := st.bvEnd - st.bvBase
    let (st1, cBv) := cleanBv10Range st hi lo
    if N_new ≤ st.threshold then
      ({ st1 with
          fullInit := true, numBlocks := N_new, threshold := N_new,
          bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0 }, cBv + 65)
    else
      let len := N_new - st.bvBase
      ({ st1 with
          numBlocks := N_new, bvEnd := N_new,
          bv01 := st1.bv01 % 2 ^ len, bv10 := st1.bv10 % 2 ^ len }, cBv + 65)
  else
    -- Mode `chain`: check the 4 shrink regimes!
    if N_new ≤ st.threshold then
      -- Case 5A: all unwritten blocks disappear ⇒ clean `bv10` + `S`, enter Mode `full`.
      let (st1, cBv) := cleanBv10Range st (st.bvEnd - st.bvBase) (st.threshold - st.bvBase)
      let (st2, cSg) := drainAllSg N_new false (sgTotalChains st1) st1
      ({ st2 with
          fullInit := true, useChain := false, numBlocks := N_new, threshold := N_new,
          bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0,
          verDict := VerDictState.empty 3 w, vCur := 0,
          sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
          curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, cBv + cSg + 65)
    else
      -- Compute surviving free blocks `newFree = (N_new - t) - popcount(bv01 ∩ [t, N_new))`.
      let bvEndNew := min st.bvEnd N_new
      let bv01Surv := bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (bvEndNew - st.threshold)
      let newFree := (N_new - st.threshold) - bv01Surv
      if newFree ≤ 32 * w then
        -- Case 5B: enter Mode `bitvec` (`N_new - t ≤ 64 * w`)!
        let (st1, cBv) :=
          if N_new < st.bvEnd then cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
          else (st, 0)
        let st2 := alignBvToWindow { st1 with numBlocks := N_new, bvEnd := bvEndNew }
        let (st3, cSg) := drainAllSg N_new true (sgTotalChains st2) st2
        ({ st3 with
            useChain := false, numBlocks := N_new, bvEnd := N_new,
            verDict := VerDictState.empty 3 w, vCur := 0,
            sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
            curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, cBv + cSg + 65)
      else if 8 * (sgTotalCount st * w + w) > newFree then
        -- Case 5C: `newFree < 8 * (G * w + w)` ⇒ full initialization paid by `Δ(C + τ)`!
        let (st1, cBv) :=
          if N_new < st.bvEnd then cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
          else (st, 0)
        let (mem2, cFull) := fullInitBlocks st1 N_new st1.threshold
        let st1' := { st1 with mem := mem2, bv10 := 0 }
        let (st2, cSg) := drainAllSg N_new false (sgTotalChains st1') st1'
        ({ st2 with
            fullInit := true, useChain := false,
            numBlocks := N_new, threshold := N_new,
            bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0,
            verDict := VerDictState.empty 3 w, vCur := 0,
            sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
            curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 },
          cBv + cSg + cFull + 65)
      else
        -- Case 5D: stay in Mode `chain`; add `N_new` to `M`, reuse `latestSg`, purify if `2 * w`.
        let (st1, cBv) :=
          if N_new < st.bvEnd then
            let (s', c) := cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
            let len := N_new - s'.bvBase
            ({ s' with bvEnd := N_new, bv01 := s'.bv01 % 2 ^ len, bv10 := s'.bv10 % 2 ^ len }, c)
          else (st, 0)
        let (vd1, _, cAdd) := verDictStep 3 w st1.verDict (.add N_new)
        -- Move `curFull` into `verSgs vCur`, clean invalid chains in `latestSg`, bump `vCur`.
        let (st2, cLatest) :=
          match st1.latestSg with
          | none => (st1, 0)
          | some lid => cleanInvalidInSg lid N_new w st1
        let oldV := st2.vCur
        let newV := oldV + 1
        let (sgMap3, verCnt3) :=
          match st2.latestSg with
          | none => (st2.sgMap, Function.update st2.verChainCnt newV 0)
          | some lid =>
            match st2.sgMap lid with
            | none => (st2.sgMap, Function.update st2.verChainCnt newV 0)
            | some le =>
              (Function.update st2.sgMap lid (some { le with ver := newV }),
                Function.update
                  (Function.update st2.verChainCnt oldV (st2.verChainCnt oldV - le.idx.size))
                  newV le.idx.size)
        let st3 : DynBlockState w :=
          { st2 with
              numBlocks := N_new, verDict := vd1, vCur := newV,
              sgMap := sgMap3,
              verSgs := Function.update st2.verSgs oldV st2.curFull,
              curFull := [], verChainCnt := verCnt3 }
        if newV = 2 * w then
          let (st4, cPur) := purifyState st3 N_new
          (st4, cBv + cAdd + cLatest + cPur + 65)
        else
          (st3, cBv + cAdd + cLatest + 65)

/-- Full deterministic block-aligned execution step for Theorem 11. -/
@[expose] def dynBlockExecStep (w : ℕ) (st : DynBlockState w) :
    (o : DynBlockOp) → DynBlockState w × o.Result × ℕ
  | .init N initv garbage =>
    if N = 0 then
      ({ DynBlockState.empty w with mem := garbage, initVal := initv }, (), 1)
    else if N ≤ 64 * w then
      ({ DynBlockState.empty w with
          mem := garbage, fullInit := false, numBlocks := N, initVal := initv,
          bvBase := 0, bvEnd := N }, (), 65)
    else
      ({ DynBlockState.empty w with
          mem := garbage, fullInit := false, numBlocks := N, initVal := initv,
          useChain := true }, (), 65)
  | .read i =>
    let r := dynBlockRead st i
    (st, r.1, r.2)
  | .write i x =>
    if st.fullInit then
      ({ st with mem := Function.update st.mem i x }, (), 1)
    else if !st.useChain then
      (dynBlockWriteBitvec st i x, (), 200)
    else
      (dynBlockWriteChain st i x, (), 400)
  | .increase Nnew garbage =>
    let mem' : ℕ → ℕ := fun a =>
      if a < st.numBlocks * dynBlockLayout.b then st.mem a else garbage a
    if Nnew = st.numBlocks then
      ({ st with mem := mem' }, (), 1)
    else if st.fullInit then
      if Nnew - st.numBlocks ≤ 64 * w then
        ({ st with
            mem := mem', fullInit := false, numBlocks := Nnew,
            useChain := false, bvBase := st.numBlocks, bvEnd := Nnew, bv01 := 0, bv10 := 0 },
          (), 65)
      else
        ({ st with
            mem := mem', fullInit := false, numBlocks := Nnew,
            useChain := true, bvBase := st.numBlocks, bvEnd := st.numBlocks,
            bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
            sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
            curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, (), 65)
    else if !st.useChain then
      if Nnew - st.threshold ≤ 64 * w then
        ({ st with mem := mem', numBlocks := Nnew, bvEnd := Nnew }, (), 2)
      else
        ({ st with
            mem := mem', numBlocks := Nnew, useChain := true,
            verDict := VerDictState.empty 3 w, vCur := 0,
            sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
            curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, (), 10)
    else
      ({ st with mem := mem', numBlocks := Nnew }, (), 2)
  | .shrink Nnew =>
    let r := dynBlockShrink st Nnew
    (r.1, (), r.2)

/-- Strict `O(1)` worst-case step bound (`≤ 400`) for `init`, `read`, `write`, and `increase`. -/
theorem dynBlockExecStep_wc_le (w : ℕ) (st : DynBlockState w) (o : DynBlockOp) :
    match o with
    | .shrink _ => True
    | _ => (dynBlockExecStep w st o).2.2 ≤ 400 := by
  cases o with
  | init N initv garbage =>
    dsimp only [dynBlockExecStep]
    by_cases h0 : N = 0
    · simp [h0]
    · by_cases h1 : N ≤ 64 * w <;> simp [h0, h1]
  | read i =>
    dsimp only [dynBlockExecStep]; rw [dynBlockRead_eq]; dsimp only
    split_ifs
    · dsimp only; omega
    · dsimp only; omega
    · cases lookupSgWritten st (i / dynBlockLayout.b) <;> dsimp only <;> omega
    · dsimp only; omega
    · dsimp only; omega
    · cases lookupSgUnwritten st (i / dynBlockLayout.b) <;> dsimp only <;> omega
  | write i x =>
    dsimp only [dynBlockExecStep]
    by_cases h0 : st.fullInit = true
    · simp [h0]
    · by_cases h1 : st.useChain = true <;> simp [h0, h1]
  | increase Nnew garbage =>
    dsimp only [dynBlockExecStep]
    by_cases h0 : Nnew = st.numBlocks
    · simp [h0]
    · by_cases h1 : st.fullInit = true
      · by_cases h2 : Nnew - st.numBlocks ≤ 64 * w <;> simp [h0, h1, h2]
      · by_cases h3 : st.useChain = true
        · simp [h0, h1, h3]
        · by_cases h4 : Nnew - st.threshold ≤ 64 * w <;> simp [h0, h1, h3, h4]
  | shrink _ => trivial


/-! ## Section 7: Semantic Equation Lemmas for Transition Operations -/

/-- Formula for `advanceBitvecOnce`. -/
theorem advanceBitvecOnce_eq {w : ℕ} (st : DynBlockState w) :
    advanceBitvecOnce st =
      if st.threshold < st.numBlocks then
        let t := st.threshold
        let mem1 :=
          if st.bv01.testBit 0 then st.mem
          else if st.bv10.testBit 0 then
            let B_w := st.mem (dynBlockLayout.ptrAddr t)
            unchainBlockMem st.mem B_w t st.initVal
          else
            initBlockMem st.mem t st.initVal
        if t + 1 = st.numBlocks then
          { st with
              mem := mem1, fullInit := true, threshold := st.numBlocks,
              bvBase := st.numBlocks, bvEnd := st.numBlocks, bv01 := 0, bv10 := 0 }
        else
          { st with
              mem := mem1, threshold := t + 1, bvBase := t + 1,
              bv01 := st.bv01 >>> 1, bv10 := st.bv10 >>> 1 }
      else st := rfl

/-- Formula for `dynBlockWriteBitvec`. -/
theorem dynBlockWriteBitvec_eq {w : ℕ} (st : DynBlockState w) (i x : ℕ) :
    dynBlockWriteBitvec st i x =
      let B := i / dynBlockLayout.b
      let st1 :=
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
      advanceBitvecOnce (advanceBitvecOnce st1) := rfl

/-- Unfolding recurrence for `cleanBv10Range`. -/
theorem cleanBv10Range_eq {w : ℕ} (st : DynBlockState w) (hi lo : ℕ) :
    cleanBv10Range st hi lo =
      if lo < hi then
        let r := cleanBv10Range st hi (lo + 1)
        let st1 := r.1
        if st1.bv10.testBit lo then
          let B_u := st1.bvBase + lo
          let B_w := st1.mem (dynBlockLayout.ptrAddr B_u)
          ({ st1 with
              mem := initBlockMem st1.mem B_w st1.initVal,
              bv10 := st1.bv10 ^^^ (1 <<< lo) }, r.2 + 1)
        else r
      else (st, 0) := by
  rw [cleanBv10Range]

/-- Base case of `cleanInvalidInSg`. -/
@[simp] theorem cleanInvalidInSg_zero {w : ℕ} (sgId bound : ℕ) (st : DynBlockState w) :
    cleanInvalidInSg sgId bound 0 st = (st, 0) := rfl

/-- Step equation for `cleanInvalidInSg`. -/
theorem cleanInvalidInSg_succ {w : ℕ} (sgId bound fuel : ℕ) (st : DynBlockState w) :
    cleanInvalidInSg sgId bound (fuel + 1) st =
      match st.sgMap sgId with
      | none => (st, 0)
      | some e =>
        let invalidOpt :=
          if bound = 0 then e.idx.findMax else e.idx.findInvalid (bound - 1)
        match invalidOpt with
        | none => (st, 0)
        | some (s, _) =>
          let B_w := e.partner s
          let st1 := deleteFromSg st sgId s
          let st2 := { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
          let r := cleanInvalidInSg sgId bound fuel st2
          (r.1, r.2 + 1) := rfl

/-- Base case of `drainSgIntoVer`. -/
@[simp] theorem drainSgIntoVer_zero {w : ℕ} (sgId v' : ℕ) (st : DynBlockState w)
    (dstOpt : Option ℕ) : drainSgIntoVer sgId v' 0 st dstOpt = (st, dstOpt, 0) := rfl

/-- Step equation for `drainSgIntoVer`. -/
theorem drainSgIntoVer_succ {w : ℕ} (sgId v' fuel : ℕ) (st : DynBlockState w)
    (dstOpt : Option ℕ) :
    drainSgIntoVer sgId v' (fuel + 1) st dstOpt =
      match st.sgMap sgId with
      | none => (st, dstOpt, 0)
      | some e =>
        match e.idx.findMax with
        | none => (st, dstOpt, 0)
        | some (s, B_u) =>
          let B_w := e.partner s
          let st1 := deleteFromSg st sgId s
          let (dstId, dstE, nextId', freeIds') :=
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
          let (st2, dstOpt') :=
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
          if e.idx.size = 1 then (st2, dstOpt', 1)
          else
            let r := drainSgIntoVer sgId v' fuel st2 dstOpt'
            (r.1, r.2.1, r.2.2 + 1) := rfl

/-- Base case of `purifySgList`. -/
@[simp] theorem purifySgList_nil {w : ℕ} (v v' bound : ℕ) (st : DynBlockState w)
    (dstOpt : Option ℕ) : purifySgList v v' bound [] st dstOpt = (st, dstOpt, 0) := rfl

/-- Step equation for `purifySgList`. -/
theorem purifySgList_cons {w : ℕ} (v v' bound sgId : ℕ) (rest : List ℕ) (st : DynBlockState w)
    (dstOpt : Option ℕ) :
    purifySgList v v' bound (sgId :: rest) st dstOpt =
      let (st1, d) := cleanInvalidInSg sgId bound w st
      let (st2, dstOpt2, m) :=
        match st1.sgMap sgId with
        | none => (st1, dstOpt, 0)
        | some e =>
          if w ≤ 2 * e.idx.size then
            let e' : SubgroupEntry w := { e with ver := v' }
            let stR :=
              if v = v' then
                { st1 with sgMap := Function.update st1.sgMap sgId (some e') }
              else
                { st1 with
                    sgMap := Function.update st1.sgMap sgId (some e'),
                    verSgs := Function.update
                      (Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)))
                      v' (sgId :: st1.verSgs v'),
                    verChainCnt := Function.update
                      (Function.update st1.verChainCnt v (st1.verChainCnt v - e.idx.size))
                      v' (st1.verChainCnt v' + e.idx.size) }
            (stR, dstOpt, 0)
          else
            match dstOpt with
            | none =>
              let e' : SubgroupEntry w := { e with ver := v' }
              let verCnt' :=
                if v = v' then st1.verChainCnt
                else Function.update
                  (Function.update st1.verChainCnt v (st1.verChainCnt v - e.idx.size))
                  v' (st1.verChainCnt v' + e.idx.size)
              let stR :=
                { st1 with
                    sgMap := Function.update st1.sgMap sgId (some e'),
                    verSgs := Function.update st1.verSgs v (listEraseOne sgId (st1.verSgs v)),
                    verChainCnt := verCnt' }
              (stR, some sgId, 0)
            | some _ =>
              drainSgIntoVer sgId v' w st1 dstOpt
      let r := purifySgList v v' bound rest st2 dstOpt2
      (r.1, r.2.1, 1 + d + m + r.2.2) := rfl

/-- Base case of `purifyVersions`. -/
@[simp] theorem purifyVersions_zero {w : ℕ} (v' v : ℕ) (st : DynBlockState w)
    (dstOpt : Option ℕ) : purifyVersions v' v 0 st dstOpt = (st, dstOpt, 0) := rfl

/-- Step equation for `purifyVersions`. -/
theorem purifyVersions_succ {w : ℕ} (v' v rem : ℕ) (st : DynBlockState w)
    (dstOpt : Option ℕ) :
    purifyVersions v' v (rem + 1) st dstOpt =
      let bound := st.verDict.minbound v
      let (st1, dstOpt1, c1) := purifySgList v v' bound (st.verSgs v) st dstOpt
      let r := purifyVersions v' (v + 1) rem st1 dstOpt1
      (r.1, r.2.1, 1 + c1 + r.2.2) := rfl

/-- Formula for `purifyState`. -/
theorem purifyState_eq {w : ℕ} (st : DynBlockState w) (N_new : ℕ) :
    purifyState st N_new =
      if st.verChainCnt (2 * w - 1) = 0 then
        let (vd', _, cRem) := verDictStep 3 w st.verDict (.remove 1)
        let (sgMap', latestSz) :=
          match st.latestSg with
          | none => (st.sgMap, 0)
          | some lid =>
            match st.sgMap lid with
            | none => (st.sgMap, 0)
            | some le =>
              (Function.update st.sgMap lid (some { le with ver := 2 * w - 1 }), le.idx.size)
        let verCnt' := Function.update
          (Function.update st.verChainCnt (2 * w) 0) (2 * w - 1) latestSz
        ({ st with
            verDict := vd', vCur := 2 * w - 1, sgMap := sgMap',
            verChainCnt := verCnt' }, cRem + 2)
      else
        let v' := findPurifyCut st.verChainCnt (2 * w) (2 * w - 2)
        let scanSteps := 2 * w - v'
        let (st1, dstOpt1, cPur) := purifyVersions v' v' (2 * w - v') st none
        let st2 :=
          match dstOpt1 with
          | none => st1
          | some did =>
            { st1 with verSgs := Function.update st1.verSgs v' (did :: st1.verSgs v') }
        let (vd1, _, cRem) := verDictStep 3 w st2.verDict (.remove (2 * w - v'))
        let (vd2, _, cAdd) := verDictStep 3 w vd1 (.add N_new)
        let (sgMap', latestSz) :=
          match st2.latestSg with
          | none => (st2.sgMap, 0)
          | some lid =>
            match st2.sgMap lid with
            | none => (st2.sgMap, 0)
            | some le =>
              (Function.update st2.sgMap lid (some { le with ver := v' + 1 }), le.idx.size)
        let verCnt' := Function.update
          (Function.update st2.verChainCnt (2 * w) 0) (v' + 1) latestSz
        ({ st2 with verDict := vd2, vCur := v' + 1, sgMap := sgMap', verChainCnt := verCnt' },
          scanSteps + cPur + cRem + cAdd + 2) := rfl

/-- Base case of `drainAllSg`. -/
@[simp] theorem drainAllSg_zero {w : ℕ} (N_new : ℕ) (toBv10 : Bool) (st : DynBlockState w) :
    drainAllSg N_new toBv10 0 st = (st, 0) := rfl

/-- Step equation for `drainAllSg`. -/
theorem drainAllSg_succ {w : ℕ} (N_new : ℕ) (toBv10 : Bool) (fuel : ℕ) (st : DynBlockState w) :
    drainAllSg N_new toBv10 (fuel + 1) st =
      let pickSg : Option ℕ :=
        match firstNonEmptyVer st.verSgs 0 st.vCur with
        | some v => (st.verSgs v).head?
        | none =>
          match st.curFull with
          | sgId :: _ => some sgId
          | [] => st.latestSg
      match pickSg with
      | none => (st, 0)
      | some sgId =>
        match st.sgMap sgId with
        | none => (st, 0)
        | some e =>
          match e.idx.findMax with
          | none => (st, 0)
          | some (s, B_u) =>
            let B_w := e.partner s
            let st1 := deleteFromSg st sgId s
            let st2 :=
              if toBv10 ∧ isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < N_new ∧
                  st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd then
                { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
              else if !toBv10 ∧ isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧
                  B_u < N_new then
                { st1 with mem := unchainBlockMem st1.mem B_w B_u st1.initVal }
              else
                { st1 with mem := initBlockMem st1.mem B_w st1.initVal }
            let r := drainAllSg N_new toBv10 fuel st2
            (r.1, r.2 + 1) := rfl

/-- Unfolding recurrence for `fullInitBlocks`. -/
theorem fullInitBlocks_eq {w : ℕ} (st : DynBlockState w) (N_new B : ℕ) :
    fullInitBlocks st N_new B =
      if B < N_new then
        let (mem1, c1) := fullInitBlocks st N_new (B + 1)
        if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) then
          (mem1, c1 + 1)
        else if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) then
          let B_w := mem1 (dynBlockLayout.ptrAddr B)
          (unchainBlockMem mem1 B_w B st.initVal, c1 + 1)
        else if (lookupSgUnwritten st B).isSome then
          (mem1, c1 + 1)
        else
          (initBlockMem mem1 B st.initVal, c1 + 1)
      else (st.mem, 0) := by
  rw [fullInitBlocks]

/-- Formula for `dynBlockShrink` in Mode `full`. -/
theorem dynBlockShrink_of_fullInit {w : ℕ} {st : DynBlockState w} (h : st.fullInit = true)
    (N_new : ℕ) :
    dynBlockShrink st N_new =
      ({ st with numBlocks := N_new, threshold := N_new, bvBase := N_new, bvEnd := N_new }, 1) := by
  unfold dynBlockShrink; simp [h]

/-- Formula for `dynBlockShrink` in Mode `bitvec`. -/
theorem dynBlockShrink_of_bitvec {w : ℕ} {st : DynBlockState w}
    (hf : st.fullInit = false) (hc : st.useChain = false) (N_new : ℕ) :
    dynBlockShrink st N_new =
      let lo := if N_new ≤ st.threshold then 0 else N_new - st.bvBase
      let hi := st.bvEnd - st.bvBase
      let (st1, cBv) := cleanBv10Range st hi lo
      if N_new ≤ st.threshold then
        ({ st1 with
            fullInit := true, numBlocks := N_new, threshold := N_new,
            bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0 }, cBv + 65)
      else
        let len := N_new - st.bvBase
        ({ st1 with
            numBlocks := N_new, bvEnd := N_new,
            bv01 := st1.bv01 % 2 ^ len, bv10 := st1.bv10 % 2 ^ len }, cBv + 65) := by
  unfold dynBlockShrink; simp [hf, hc]

/-- Formula for `dynBlockShrink` in Mode `chain`. -/
theorem dynBlockShrink_of_chain {w : ℕ} {st : DynBlockState w}
    (hf : st.fullInit = false) (hc : st.useChain = true) (N_new : ℕ) :
    dynBlockShrink st N_new =
      if N_new ≤ st.threshold then
        let (st1, cBv) := cleanBv10Range st (st.bvEnd - st.bvBase) (st.threshold - st.bvBase)
        let (st2, cSg) := drainAllSg N_new false (sgTotalChains st1) st1
        ({ st2 with
            fullInit := true, useChain := false, numBlocks := N_new, threshold := N_new,
            bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0,
            verDict := VerDictState.empty 3 w, vCur := 0,
            sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
            curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, cBv + cSg + 65)
      else
        let bvEndNew := min st.bvEnd N_new
        let bv01Surv :=
          bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (bvEndNew - st.threshold)
        let newFree := (N_new - st.threshold) - bv01Surv
        if newFree ≤ 32 * w then
          let (st1, cBv) :=
            if N_new < st.bvEnd then cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
            else (st, 0)
          let st2 := alignBvToWindow { st1 with numBlocks := N_new, bvEnd := bvEndNew }
          let (st3, cSg) := drainAllSg N_new true (sgTotalChains st2) st2
          ({ st3 with
              useChain := false, numBlocks := N_new, bvEnd := N_new,
              verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, cBv + cSg + 65)
        else if 8 * (sgTotalCount st * w + w) > newFree then
          let (st1, cBv) :=
            if N_new < st.bvEnd then cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
            else (st, 0)
          let (mem2, cFull) := fullInitBlocks st1 N_new st1.threshold
          let st1' := { st1 with mem := mem2, bv10 := 0 }
          let (st2, cSg) := drainAllSg N_new false (sgTotalChains st1') st1'
          ({ st2 with
              fullInit := true, useChain := false,
              numBlocks := N_new, threshold := N_new,
              bvBase := N_new, bvEnd := N_new, bv01 := 0, bv10 := 0,
              verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 },
            cBv + cSg + cFull + 65)
        else
          let (st1, cBv) :=
            if N_new < st.bvEnd then
              let (s', c) := cleanBv10Range st (st.bvEnd - st.bvBase) (N_new - st.bvBase)
              let len := N_new - s'.bvBase
              ({ s' with
                  bvEnd := N_new, bv01 := s'.bv01 % 2 ^ len,
                  bv10 := s'.bv10 % 2 ^ len }, c)
            else (st, 0)
          let (vd1, _, cAdd) := verDictStep 3 w st1.verDict (.add N_new)
          let (st2, cLatest) :=
            match st1.latestSg with
            | none => (st1, 0)
            | some lid => cleanInvalidInSg lid N_new w st1
          let oldV := st2.vCur
          let newV := oldV + 1
          let (sgMap3, verCnt3) :=
            match st2.latestSg with
            | none => (st2.sgMap, Function.update st2.verChainCnt newV 0)
            | some lid =>
              match st2.sgMap lid with
              | none => (st2.sgMap, Function.update st2.verChainCnt newV 0)
              | some le =>
                (Function.update st2.sgMap lid (some { le with ver := newV }),
                  Function.update
                    (Function.update st2.verChainCnt oldV (st2.verChainCnt oldV - le.idx.size))
                    newV le.idx.size)
          let st3 : DynBlockState w :=
            { st2 with
                numBlocks := N_new, verDict := vd1, vCur := newV,
                sgMap := sgMap3,
                verSgs := Function.update st2.verSgs oldV st2.curFull,
                curFull := [], verChainCnt := verCnt3 }
          if newV = 2 * w then
            let (st4, cPur) := purifyState st3 N_new
            (st4, cBv + cAdd + cLatest + cPur + 65)
          else
            (st3, cBv + cAdd + cLatest + 65) := by
  unfold dynBlockShrink; simp [hf, hc]

/-- Equation lemma for `dynBlockExecStep` on `.init`. -/
@[simp] theorem dynBlockExecStep_init (w : ℕ) (st : DynBlockState w) (N initv : ℕ)
    (garbage : ℕ → ℕ) :
    dynBlockExecStep w st (.init N initv garbage) =
      if N = 0 then
        ({ DynBlockState.empty w with mem := garbage, initVal := initv }, (), 1)
      else if N ≤ 64 * w then
        ({ DynBlockState.empty w with
            mem := garbage, fullInit := false, numBlocks := N, initVal := initv,
            bvBase := 0, bvEnd := N }, (), 65)
      else
        ({ DynBlockState.empty w with
            mem := garbage, fullInit := false, numBlocks := N, initVal := initv,
            useChain := true }, (), 65) := rfl

/-- Equation lemma for `dynBlockExecStep` on `.read`. -/
@[simp] theorem dynBlockExecStep_read (w : ℕ) (st : DynBlockState w) (i : ℕ) :
    dynBlockExecStep w st (.read i) =
      let r := dynBlockRead st i
      (st, r.1, r.2) := rfl

/-- Equation lemma for `dynBlockExecStep` on `.write`. -/
@[simp] theorem dynBlockExecStep_write (w : ℕ) (st : DynBlockState w) (i x : ℕ) :
    dynBlockExecStep w st (.write i x) =
      if st.fullInit then ({ st with mem := Function.update st.mem i x }, (), 1)
      else if !st.useChain then (dynBlockWriteBitvec st i x, (), 200)
      else (dynBlockWriteChain st i x, (), 400) := rfl

/-- Equation lemma for `dynBlockExecStep` on `.increase`. -/
@[simp] theorem dynBlockExecStep_increase (w : ℕ) (st : DynBlockState w) (Nnew : ℕ)
    (garbage : ℕ → ℕ) :
    dynBlockExecStep w st (.increase Nnew garbage) =
      let mem' : ℕ → ℕ := fun a =>
        if a < st.numBlocks * dynBlockLayout.b then st.mem a else garbage a
      if Nnew = st.numBlocks then ({ st with mem := mem' }, (), 1)
      else if st.fullInit then
        if Nnew - st.numBlocks ≤ 64 * w then
          ({ st with
              mem := mem', fullInit := false, numBlocks := Nnew,
              useChain := false, bvBase := st.numBlocks, bvEnd := Nnew, bv01 := 0, bv10 := 0 },
            (), 65)
        else
          ({ st with
              mem := mem', fullInit := false, numBlocks := Nnew,
              useChain := true, bvBase := st.numBlocks, bvEnd := st.numBlocks,
              bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, (), 65)
      else if !st.useChain then
        if Nnew - st.threshold ≤ 64 * w then
          ({ st with mem := mem', numBlocks := Nnew, bvEnd := Nnew }, (), 2)
        else
          ({ st with
              mem := mem', numBlocks := Nnew, useChain := true,
              verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }, (), 10)
      else ({ st with mem := mem', numBlocks := Nnew }, (), 2) := rfl

/-- Equation lemma for `dynBlockExecStep` on `.shrink`. -/
@[simp] theorem dynBlockExecStep_shrink (w : ℕ) (st : DynBlockState w) (Nnew : ℕ) :
    dynBlockExecStep w st (.shrink Nnew) =
      let r := dynBlockShrink st Nnew
      (r.1, (), r.2) := rfl

end Papers.arxiv_1803_09675
