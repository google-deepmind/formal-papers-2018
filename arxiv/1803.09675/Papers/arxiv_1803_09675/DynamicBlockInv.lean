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

public import Papers.arxiv_1803_09675.DynamicBlockOps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representation Invariant, In-Place Space Bound, and Lookup Lemmas (`DynBlockState`)

This module defines the full structural representation invariant `DynBlockRep w mb st` for the
in-place block-aligned dynamic array (`DynamicBlockOps.lean`) and establishes:

1. Exact bitvector popcount lemmas and the birth-time injection proof `activeBv01Count st ≤ 32 * w`.
2. The in-place space theorem `dynBlockRep_space`: at every valid state,
   `dynAuxWordSpace st ≤ dynFreeBlocks st * dynBlockLayout.cU` (`cU = 4092`).
3. Characterization of `isBv10Written`, `lookupSgWritten`, and `lookupSgUnwritten`.
4. Helper lemmas for `listEraseOne`, `sgListChains`, `sgListMissing`, `firstNonEmptyVer`, and
   potential reduction in Mode `full` / Mode `bitvec`.

## Main definitions

* `oldSubgroups`, `headOldSize`, `oldDrainQ`, `allActiveSgIds`: structural drain/inventory metrics.
* `DynBlockRep`: full representation invariant relating `DynBlockModel` to `DynBlockState w`.

## Main results

* `activeBv01Count_le`: `activeBv01Count st ≤ 32 * w` via the 2-step birth-time injection.
* `dynBlockRep_space`: `dynAuxWordSpace st ≤ dynFreeBlocks st * dynBlockLayout.cU`.
* `isBv10Written_true_iff`, `lookupSgWritten_some_iff`, `lookupSgUnwritten_some_iff`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Bitvector Popcount Lemmas -/

private theorem testBit_one_of_ne_zero {n : ℕ} (hn : n ≠ 0) : Nat.testBit 1 n = false := by
  cases h : Nat.testBit 1 n
  · rfl
  · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h) hn

theorem bvPopcount_zero (len : ℕ) : bvPopcount 0 len = 0 := by
  simp only [bvPopcount_eq]; simp

theorem bvPopcount_eq_card (bv len : ℕ) :
    bvPopcount bv len = ((Finset.range len).filter fun k => bv.testBit k = true).card := by
  simp only [bvPopcount_eq]
  rw [Finset.card_filter]

theorem bvPopcount_le (bv len : ℕ) : bvPopcount bv len ≤ len := by
  rw [bvPopcount_eq_card]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem bvPopcount_congr {bv₁ bv₂ len : ℕ} (h : ∀ k < len, bv₁.testBit k = bv₂.testBit k) :
    bvPopcount bv₁ len = bvPopcount bv₂ len := by
  simp only [bvPopcount_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

theorem bvPopcount_mono {bv len₁ len₂ : ℕ} (h : len₁ ≤ len₂) :
    bvPopcount bv len₁ ≤ bvPopcount bv len₂ := by
  rw [bvPopcount_eq_card, bvPopcount_eq_card]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem bvPopcount_add (bv a b : ℕ) :
    bvPopcount bv (a + b) = bvPopcount bv a + bvPopcount (bv >>> a) b := by
  simp only [bvPopcount_eq]
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bv_shiftRight_testBit, Nat.add_comm a k]

theorem bvPopcount_all_true {bv a : ℕ} (h : ∀ k < a, bv.testBit k = true) :
    bvPopcount bv a = a := by
  simp only [bvPopcount_eq]
  have hs : (Finset.range a).sum (fun k => if bv.testBit k = true then 1 else 0) =
      (Finset.range a).sum (fun _ => 1) :=
    Finset.sum_congr rfl fun k hk => by simp [h k (Finset.mem_range.mp hk)]
  rw [hs]; simp

theorem bvPopcount_mod_pow {bv len m : ℕ} (hle : len ≤ m) :
    bvPopcount (bv % 2 ^ m) len = bvPopcount bv len := by
  refine bvPopcount_congr fun k hk => ?_
  rw [bv_trunc_testBit]
  have hkm : k < m := lt_of_lt_of_le hk hle
  simp [hkm]

theorem bvPopcount_setBit_false {bv len k : ℕ} (hk : k < len) (hf : bv.testBit k = false) :
    bvPopcount (bv ||| (1 <<< k)) len = bvPopcount bv len + 1 := by
  simp only [bvPopcount_eq]
  have hmem : k ∈ Finset.range len := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hself : (bv ||| (1 <<< k)).testBit k = true := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp
  have hrest : (Finset.range len |>.erase k).sum
      (fun j => if (bv ||| (1 <<< k)).testBit j = true then 1 else 0) =
      (Finset.range len |>.erase k).sum (fun j => if bv.testBit j = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hbit : (1 <<< k).testBit j = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases hkj : k ≤ j
      · simp [hkj, testBit_one_of_ne_zero (n := j - k) (by omega)]
      · simp [hkj]
    rw [Nat.testBit_or, hbit, Bool.or_false]
  rw [hself, hf, hrest]
  simp only [↓reduceIte, Bool.false_eq_true]
  omega

theorem bvPopcount_clearBit_true {bv len k : ℕ} (hk : k < len) (ht : bv.testBit k = true) :
    bvPopcount (bv ^^^ (1 <<< k)) len + 1 = bvPopcount bv len := by
  simp only [bvPopcount_eq]
  have hmem : k ∈ Finset.range len := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hself : (bv ^^^ (1 <<< k)).testBit k = false := by
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, ht]; simp
  have hrest : (Finset.range len |>.erase k).sum
      (fun j => if (bv ^^^ (1 <<< k)).testBit j = true then 1 else 0) =
      (Finset.range len |>.erase k).sum (fun j => if bv.testBit j = true then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hbit : (1 <<< k).testBit j = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases hkj : k ≤ j
      · simp [hkj, testBit_one_of_ne_zero (n := j - k) (by omega)]
      · simp [hkj]
    rw [Nat.testBit_xor, hbit, Bool.xor_false]
  rw [hself, ht, hrest]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem testBit_or_one_shiftLeft (bv k j : ℕ) :
    (bv ||| (1 <<< k)).testBit j = (bv.testBit j || decide (j = k)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hkj : k ≤ j
    · simp [hjk, hkj, testBit_one_of_ne_zero (n := j - k) (by omega)]
    · simp [hjk, hkj]

theorem testBit_xor_one_shiftLeft (bv k j : ℕ) :
    (bv ^^^ (1 <<< k)).testBit j = (bv.testBit j ^^ decide (j = k)) := by
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hjk : j = k
  · subst hjk; simp
  · by_cases hkj : k ≤ j
    · simp [hjk, hkj, testBit_one_of_ne_zero (n := j - k) (by omega)]
    · simp [hjk, hkj]

/-! ## Section 2: Subgroup Inventory, Drain Potential `oldDrainQ`, and List Helpers -/

/-- Total number of subgroups across old versions `0 .. vCur - 1`. -/
@[expose] def oldSubgroups {w : ℕ} (st : DynBlockState w) : ℕ :=
  (Finset.range st.vCur).sum fun v => (st.verSgs v).length

/-- Formula for `oldSubgroups`. -/
theorem oldSubgroups_eq {w : ℕ} (st : DynBlockState w) :
    oldSubgroups st = (Finset.range st.vCur).sum (fun v => (st.verSgs v).length) := rfl

/-- `oldSubgroups` depends only on `vCur` and `verSgs`. -/
theorem oldSubgroups_congr {w : ℕ} {st₁ st₂ : DynBlockState w}
    (hvc : st₁.vCur = st₂.vCur) (hvs : ∀ v < st₁.vCur, st₁.verSgs v = st₂.verSgs v) :
    oldSubgroups st₁ = oldSubgroups st₂ := by
  unfold oldSubgroups; rw [hvc]
  exact Finset.sum_congr rfl fun v hv => by rw [hvs v (by rw [hvc]; exact Finset.mem_range.mp hv)]

/-- When `vCur = 0`, `oldSubgroups = 0`. -/
theorem oldSubgroups_of_vCur_zero {w : ℕ} {st : DynBlockState w} (h : st.vCur = 0) :
    oldSubgroups st = 0 := by
  unfold oldSubgroups; rw [h]; simp

/-- Size of the head subgroup of the oldest nonempty version `< vCur` (or `0` if none). -/
@[expose] def headOldSize {w : ℕ} (st : DynBlockState w) : ℕ :=
  match firstNonEmptyVer st.verSgs 0 st.vCur with
  | none => 0
  | some v =>
    match st.verSgs v with
    | [] => 0
    | id :: _ => match st.sgMap id with | none => 0 | some e => e.idx.size

/-- Formula for `headOldSize`. -/
theorem headOldSize_eq {w : ℕ} (st : DynBlockState w) :
    headOldSize st =
      match firstNonEmptyVer st.verSgs 0 st.vCur with
      | none => 0
      | some v =>
        match st.verSgs v with
        | [] => 0
        | id :: _ => match st.sgMap id with | none => 0 | some e => e.idx.size := rfl

/-- `headOldSize` depends only on `vCur`, `verSgs`, and `sgMap`. -/
theorem headOldSize_congr {w : ℕ} {st₁ st₂ : DynBlockState w}
    (hvc : st₁.vCur = st₂.vCur) (hvs : st₁.verSgs = st₂.verSgs) (hsg : st₁.sgMap = st₂.sgMap) :
    headOldSize st₁ = headOldSize st₂ := by
  unfold headOldSize; rw [hvc, hvs, hsg]

/-- Drain-progress weight for old subgroups: `headOldSize + (oldSubgroups - 1) * w` when
`oldSubgroups ≥ 1`, else `0`. Decreases by `≥ 1` on every `cleanOneOldChain` / `drainOneChainToBv10`
pop while bounding `oldSubgroups * w ≤ oldDrainQ + w`. -/
@[expose] def oldDrainQ {w : ℕ} (st : DynBlockState w) : ℕ :=
  if oldSubgroups st = 0 then 0 else headOldSize st + (oldSubgroups st - 1) * w

/-- Formula for `oldDrainQ`. -/
theorem oldDrainQ_eq {w : ℕ} (st : DynBlockState w) :
    oldDrainQ st =
      if oldSubgroups st = 0 then 0 else headOldSize st + (oldSubgroups st - 1) * w := rfl

/-- `oldDrainQ` is `0` when `oldSubgroups = 0`. -/
theorem oldDrainQ_of_oldSubgroups_zero {w : ℕ} {st : DynBlockState w} (h : oldSubgroups st = 0) :
    oldDrainQ st = 0 := by
  unfold oldDrainQ; simp [h]

/-- `oldDrainQ` depends only on `vCur`, `verSgs`, and `sgMap`. -/
theorem oldDrainQ_congr {w : ℕ} {st₁ st₂ : DynBlockState w}
    (hvc : st₁.vCur = st₂.vCur) (hvs : st₁.verSgs = st₂.verSgs) (hsg : st₁.sgMap = st₂.sgMap) :
    oldDrainQ st₁ = oldDrainQ st₂ := by
  unfold oldDrainQ
  rw [oldSubgroups_congr hvc (fun _ _ => congrFun hvs _), headOldSize_congr hvc hvs hsg]

/-- Flat list of all active subgroup IDs in `S` (`verSgs 0..vCur-1`, `curFull`, `latestSg`). -/
@[expose] def allActiveSgIds {w : ℕ} (st : DynBlockState w) : List ℕ :=
  ((List.range st.vCur).flatMap st.verSgs) ++ st.curFull ++ st.latestSg.toList

/-- Formula for `allActiveSgIds`. -/
theorem allActiveSgIds_eq {w : ℕ} (st : DynBlockState w) :
    allActiveSgIds st =
      ((List.range st.vCur).flatMap st.verSgs) ++ st.curFull ++ st.latestSg.toList := rfl

/-- `allActiveSgIds` depends only on `vCur`, `verSgs`, `curFull`, and `latestSg`. -/
theorem allActiveSgIds_congr {w : ℕ} {st₁ st₂ : DynBlockState w}
    (hvc : st₁.vCur = st₂.vCur) (hvs : st₁.verSgs = st₂.verSgs)
    (hcf : st₁.curFull = st₂.curFull) (hlat : st₁.latestSg = st₂.latestSg) :
    allActiveSgIds st₁ = allActiveSgIds st₂ := by
  unfold allActiveSgIds; rw [hvc, hvs, hcf, hlat]

/-- When `vCur = 0`, `curFull = []`, and `latestSg = none`, `allActiveSgIds = []`. -/
theorem allActiveSgIds_of_empty {w : ℕ} {st : DynBlockState w}
    (hvc : st.vCur = 0) (hcf : st.curFull = []) (hlat : st.latestSg = none) :
    allActiveSgIds st = [] := by
  unfold allActiveSgIds; simp [hvc, hcf, hlat]

theorem list_range_flatMap_length (f : ℕ → List ℕ) (n : ℕ) :
    ((List.range n).flatMap f).length = (Finset.range n).sum (fun v => (f v).length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Finset.sum_range_succ, ih]

theorem allActiveSgIds_length {w : ℕ} (st : DynBlockState w) :
    (allActiveSgIds st).length = sgTotalCount st := by
  unfold allActiveSgIds; simp only [sgTotalCount_eq]
  simp only [List.length_append, list_range_flatMap_length]
  cases st.latestSg <;> simp

theorem mem_allActiveSgIds_iff {w : ℕ} (st : DynBlockState w) (id : ℕ) :
    id ∈ allActiveSgIds st ↔
      (∃ v < st.vCur, id ∈ st.verSgs v) ∨ id ∈ st.curFull ∨ st.latestSg = some id := by
  unfold allActiveSgIds
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  cases st.latestSg with
  | none => simp
  | some lid => simp [eq_comm, or_assoc]

theorem listEraseOne_mem_iff {id x : ℕ} {l : List ℕ} (hnd : l.Nodup) :
    x ∈ listEraseOne id l ↔ x ∈ l ∧ x ≠ id := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
    rw [listEraseOne_cons]
    by_cases ha : a = id
    · subst ha
      simp only [↓reduceIte, List.mem_cons]
      exact ⟨fun hx => ⟨Or.inr hx, fun h => han (h ▸ hx)⟩,
        fun ⟨hx, hne⟩ => hx.resolve_left hne⟩
    · simp only [ha, ↓reduceIte, List.mem_cons, ih hnd']
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩

theorem listEraseOne_nodup {id : ℕ} {l : List ℕ} (hnd : l.Nodup) :
    (listEraseOne id l).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
    rw [listEraseOne_cons]
    split_ifs with ha
    · exact hnd'
    · refine List.nodup_cons.mpr ⟨fun hmem => han ((listEraseOne_mem_iff hnd').mp hmem).1, ih hnd'⟩

theorem listEraseOne_length_mem {id : ℕ} {l : List ℕ} (hmem : id ∈ l) :
    (listEraseOne id l).length + 1 = l.length := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    rw [listEraseOne_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · simp [ha]
    · simp only [ha, ↓reduceIte, List.length_cons]
      have := ih (hmem.resolve_left (Ne.symm ha))
      omega

theorem listEraseOne_of_not_mem {id : ℕ} {l : List ℕ} (hnm : id ∉ l) :
    listEraseOne id l = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hnm
    rw [listEraseOne_cons]
    simp only [Ne.symm hnm.1, ↓reduceIte, ih hnm.2]

theorem sgListChains_congr {w : ℕ} {m₁ m₂ : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (h : ∀ id ∈ l, m₁ id = m₂ id) :
    sgListChains m₁ l = sgListChains m₂ l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [sgListChains_cons]
    rw [h a (by simp), ih (fun id hid => h id (by simp [hid]))]

theorem sgListMissing_congr {w : ℕ} {m₁ m₂ : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (h : ∀ id ∈ l, m₁ id = m₂ id) :
    sgListMissing m₁ l = sgListMissing m₂ l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [sgListMissing_cons]
    rw [h a (by simp), ih (fun id hid => h id (by simp [hid]))]

theorem sgListChains_update_mem {w : ℕ} {m : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (hnd : l.Nodup) {id : ℕ} (hmem : id ∈ l) {e₁ e₂ : SubgroupEntry w}
    (hcur : m id = some e₁) :
    sgListChains (Function.update m id (some e₂)) l + e₁.idx.size =
      sgListChains m l + e₂.idx.size := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [sgListChains_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · subst ha
      simp only [Function.update_self, hcur]
      have hrest : sgListChains (Function.update m a (some e₂)) rest = sgListChains m rest :=
        sgListChains_congr fun x hx =>
          Function.update_of_ne (fun h => by subst h; exact han hx) _ _
      rw [hrest]; omega
    · rw [Function.update_of_ne ha]
      have hrec := ih hnd' (hmem.resolve_left (Ne.symm ha))
      omega

theorem sgListMissing_update_mem {w : ℕ} {m : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (hnd : l.Nodup) {id : ℕ} (hmem : id ∈ l) {e₁ e₂ : SubgroupEntry w}
    (hcur : m id = some e₁) :
    sgListMissing (Function.update m id (some e₂)) l + (w - e₁.idx.size) =
      sgListMissing m l + (w - e₂.idx.size) := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [sgListMissing_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · subst ha
      simp only [Function.update_self, hcur]
      have hrest : sgListMissing (Function.update m a (some e₂)) rest = sgListMissing m rest :=
        sgListMissing_congr fun x hx =>
          Function.update_of_ne (fun h => by subst h; exact han hx) _ _
      rw [hrest]; omega
    · rw [Function.update_of_ne ha]
      have hrec := ih hnd' (hmem.resolve_left (Ne.symm ha))
      omega

theorem sgListChains_erase_mem {w : ℕ} {m : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (hnd : l.Nodup) {id : ℕ} (hmem : id ∈ l) {e : SubgroupEntry w} (hcur : m id = some e) :
    sgListChains m (listEraseOne id l) + e.idx.size = sgListChains m l := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rw [listEraseOne_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · subst ha; simp [hcur, Nat.add_comm]
    · simp only [ha, ↓reduceIte, sgListChains_cons]
      have hrec := ih hnd' (hmem.resolve_left (Ne.symm ha))
      omega

theorem sgListMissing_erase_mem {w : ℕ} {m : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (hnd : l.Nodup) {id : ℕ} (hmem : id ∈ l) {e : SubgroupEntry w} (hcur : m id = some e) :
    sgListMissing m (listEraseOne id l) + (w - e.idx.size) = sgListMissing m l := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rw [listEraseOne_cons]
    simp only [List.mem_cons] at hmem
    by_cases ha : a = id
    · subst ha; simp [hcur, Nat.add_comm]
    · simp only [ha, ↓reduceIte, sgListMissing_cons]
      have hrec := ih hnd' (hmem.resolve_left (Ne.symm ha))
      omega

theorem sgListChains_add_missing {w : ℕ} {m : ℕ → Option (SubgroupEntry w)} {l : List ℕ}
    (h : ∀ id ∈ l, ∃ e, m id = some e ∧ e.idx.size ≤ w) :
    sgListChains m l + sgListMissing m l = l.length * w := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨e, he, hle⟩ := h a (by simp)
    have hrest := ih (fun id hid => h id (by simp [hid]))
    have hadd : e.idx.size + (w - e.idx.size) = w := Nat.add_sub_cancel' hle
    simp only [sgListChains_cons, sgListMissing_cons, he, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem firstNonEmptyVer_none_iff (verSgs : ℕ → List ℕ) (start rem : ℕ) :
    firstNonEmptyVer verSgs start rem = none ↔
      ∀ v, start ≤ v → v < start + rem → verSgs v = [] := by
  induction rem generalizing start with
  | zero =>
    simp only [firstNonEmptyVer_zero, Nat.add_zero, true_iff]
    intro v h1 h2; omega
  | succ rem ih =>
    rw [firstNonEmptyVer_succ]
    split_ifs with hemp
    · rw [ih (start + 1)]
      have hnil : verSgs start = [] := List.isEmpty_iff.mp hemp
      constructor
      · intro h v hv1 hv2
        by_cases hvs : v = start
        · subst hvs; exact hnil
        · exact h v (by omega) (by omega)
      · intro h v hv1 hv2
        exact h v (by omega) (by omega)
    · simp only [false_iff, not_forall]
      refine ⟨start, le_rfl, by omega, ?_⟩
      intro h; exact hemp (List.isEmpty_iff.mpr h)

theorem firstNonEmptyVer_some_spec (verSgs : ℕ → List ℕ) (start rem v : ℕ)
    (h : firstNonEmptyVer verSgs start rem = some v) :
    start ≤ v ∧ v < start + rem ∧ verSgs v ≠ [] ∧
      ∀ u, start ≤ u → u < v → verSgs u = [] := by
  induction rem generalizing start with
  | zero => simp [firstNonEmptyVer_zero] at h
  | succ rem ih =>
    rw [firstNonEmptyVer_succ] at h
    split_ifs at h with hemp
    · obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, h3, fun u hu1 hu2 => ?_⟩
      by_cases hus : u = start
      · subst hus; exact List.isEmpty_iff.mp hemp
      · exact h4 u (by omega) hu2
    · cases h
      exact ⟨le_rfl, by omega, fun hn => hemp (List.isEmpty_iff.mpr hn),
        fun _ h1 h2 => by omega⟩

theorem oldSubgroups_eq_zero_iff {w : ℕ} (st : DynBlockState w) :
    oldSubgroups st = 0 ↔ firstNonEmptyVer st.verSgs 0 st.vCur = none := by
  unfold oldSubgroups
  rw [Finset.sum_eq_zero_iff, firstNonEmptyVer_none_iff]
  simp only [Finset.mem_range, List.length_eq_zero_iff, Nat.zero_le, Nat.zero_add, true_implies]

/-! ## Section 3: Representation Invariant `DynBlockRep w mb st` -/

/-- Structural representation invariant relating the abstract block-aligned model `mb` to the
concrete in-place state `st : DynBlockState w`. -/
structure DynBlockRep (w : ℕ) (mb : DynBlockModel) (st : DynBlockState w) : Prop where
  /-- Allocated block count matches the model. -/
  hN : st.numBlocks = mb.numBlocks
  /-- Default initial value matches the model and fits in a `w`-bit word. -/
  hinit : st.initVal = mb.initVal
  hinit_bd : st.initVal < 2 ^ w
  /-- Written/unwritten frontier lies in `[0, numBlocks]`. -/
  ht_le : st.threshold ≤ st.numBlocks
  /-- Total array size fits in `w`-bit addresses (`numBlocks > 0` forces `13 ≤ w`). -/
  hN_bd : st.numBlocks * dynBlockLayout.b < 2 ^ w
  /-- Every raw memory cell holds a valid `w`-bit word. -/
  hmem_bd : ∀ a, st.mem a < 2 ^ w
  /-- Exact logical read fidelity across all `numBlocks * b` words. -/
  hread : ∀ i < st.numBlocks * dynBlockLayout.b, (dynBlockRead st i).1 = mb.val i
  /-- Mode 1 (`fullInit = true`): all blocks directly initialized, auxiliary structures reset. -/
  hmode_full : st.fullInit = true →
    st.threshold = st.numBlocks ∧ st.useChain = false ∧
    st.bvBase = st.numBlocks ∧ st.bvEnd = st.numBlocks ∧ st.bv01 = 0 ∧ st.bv10 = 0 ∧
    st.verDict = VerDictState.empty 3 w ∧ st.vCur = 0 ∧
    (∀ id, st.sgMap id = none) ∧ st.nextSgId = 0 ∧ st.freeSgIds = [] ∧
    st.latestSg = none ∧ st.curFull = [] ∧ (∀ v, st.verSgs v = []) ∧
    (∀ v, st.verChainCnt v = 0)
  /-- Mode 2 (`fullInit = false, useChain = false`): `64`-word bitvector window `[t, N)`. -/
  hmode_bv : st.fullInit = false → st.useChain = false →
    st.threshold < st.numBlocks ∧ st.bvBase = st.threshold ∧ st.bvEnd = st.numBlocks ∧
    st.numBlocks - st.threshold ≤ 64 * w ∧
    st.verDict = VerDictState.empty 3 w ∧ st.vCur = 0 ∧
    (∀ id, st.sgMap id = none) ∧ st.nextSgId = 0 ∧ st.freeSgIds = [] ∧
    st.latestSg = none ∧ st.curFull = [] ∧ (∀ v, st.verSgs v = []) ∧
    (∀ v, st.verChainCnt v = 0)
  /-- Bitvector overlay invariants (whenever `fullInit = false`). -/
  hbv_win : st.fullInit = false →
    st.bvBase ≤ st.threshold ∧ st.bvBase ≤ st.bvEnd ∧ st.bvEnd ≤ st.numBlocks ∧
    st.bvEnd - st.bvBase ≤ 64 * w ∧
    (∀ k, st.bvEnd - st.bvBase ≤ k → st.bv01.testBit k = false ∧ st.bv10.testBit k = false)
  /-- Birth-time separation invariant guaranteeing `activeBv01Count st ≤ 32 * w`. -/
  hbv01_birth : st.fullInit = false →
    ∃ birth : ℕ → ℕ,
      (∀ B, st.threshold ≤ B → B < st.bvEnd → st.bv01.testBit (B - st.bvBase) = true →
        birth B + 2 ≤ st.threshold ∧ B < birth B + 64 * w) ∧
      (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv01.testBit (B₁ - st.bvBase) = true →
        st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv01.testBit (B₂ - st.bvBase) = true →
        B₁ ≠ B₂ → birth B₁ + 2 ≤ birth B₂ ∨ birth B₂ + 2 ≤ birth B₁)
  /-- Well-formedness of active `bv10` chains (disjoint from `bv01`, mutually unique partners). -/
  hbv10_wf : st.fullInit = false →
    (∀ B_u, st.threshold ≤ B_u → B_u < st.bvEnd → st.bv10.testBit (B_u - st.bvBase) = true →
      st.bv01.testBit (B_u - st.bvBase) = false ∧
      let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
      B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u) ∧
    (∀ B₁ B₂, st.threshold ≤ B₁ → B₁ < st.bvEnd → st.bv10.testBit (B₁ - st.bvBase) = true →
      st.threshold ≤ B₂ → B₂ < st.bvEnd → st.bv10.testBit (B₂ - st.bvBase) = true →
      st.mem (dynBlockLayout.ptrAddr B₁) = st.mem (dynBlockLayout.ptrAddr B₂) → B₁ = B₂)
  /-- Mode 3 (`useChain = true`): version dictionary `M` and monotone boundary list. -/
  hchain_ver : st.useChain = true →
    st.fullInit = false ∧ st.threshold < st.numBlocks ∧
    ∃ bounds : List ℕ,
      VerDictRep 3 w bounds st.verDict ∧ bounds.length = st.vCur ∧ st.vCur < 2 * w ∧
      (∀ v (hv : v < bounds.length), bounds[v]'hv ≤ st.numBlocks) ∧
      (∀ v₁ v₂ (h1 : v₁ < v₂) (h2 : v₂ < bounds.length), bounds[v₁]'(by omega) ≤ bounds[v₂]'h2)
  /-- Mode 3 (`useChain = true`): subgroup inventory, ID recycling, and count table `T`. -/
  hchain_inv : st.useChain = true →
    (allActiveSgIds st).Nodup ∧
    (∀ id, id ∈ allActiveSgIds st ↔ (st.sgMap id).isSome) ∧
    st.freeSgIds.Nodup ∧
    (∀ id ∈ st.freeSgIds, id ∉ allActiveSgIds st ∧ id < st.nextSgId) ∧
    (∀ id ∈ allActiveSgIds st, id < st.nextSgId) ∧
    st.nextSgId = sgTotalCount st + st.freeSgIds.length ∧
    st.nextSgId < 2 ^ w ∧
    (∀ v, st.vCur ≤ v → st.verSgs v = []) ∧
    (∀ v, st.vCur < v → st.verChainCnt v = 0) ∧
    (∀ v < st.vCur, st.verChainCnt v = sgListChains st.sgMap (st.verSgs v) ∧
      ∀ id ∈ st.verSgs v, ∃ e, st.sgMap id = some e ∧ e.Inv ∧ e.ver = v ∧ 0 < e.idx.size) ∧
    st.verChainCnt st.vCur = curChains st ∧
    (∀ id ∈ st.curFull, ∃ e, st.sgMap id = some e ∧ e.Inv ∧ e.ver = st.vCur ∧ e.idx.size = w) ∧
    (∀ lid, st.latestSg = some lid →
      ∃ e, st.sgMap lid = some e ∧ e.Inv ∧ e.ver = st.vCur ∧ 0 < e.idx.size ∧ e.idx.size < w)
  /-- Mode 3 (`useChain = true`): subgroup chain back-pointers, disjointness, and liveness. -/
  hchain_wf : st.useChain = true →
    (∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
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
        st.threshold ≤ B_u ∧ B_u < st.numBlocks ∧
        st.mem (dynBlockLayout.ptrAddr B_w) = B_u ∧
        st.mem (dynBlockLayout.ptrAddr B_u) = B_w ∧
        (st.bvBase ≤ B_u → B_u < st.bvEnd →
          st.bv01.testBit (B_u - st.bvBase) = false ∧
          st.bv10.testBit (B_u - st.bvBase) = false) ∧
        (∀ sgId' e' (s' : Fin w), st.sgMap sgId' = some e' → e'.idx.vals s' = some B_u →
          isChainLive st e'.ver B_u = true → sgId' = sgId ∧ s' = s)))
  /-- Mode 3 (`useChain = true`): drain & space invariants guaranteeing `dynFreeBlocks ≥ 27 * w`
  and `dynAuxWordSpace ≤ dynFreeBlocks * cU` at every reachable state. -/
  hchain_drain : st.useChain = true →
    4 * oldDrainQ st ≤ dynFreeBlocks st ∧
    oldDrainQ st + curChains st + 216 * w ≤ 8 * dynFreeBlocks st

/-! ## Section 4: Fundamental Structural Consequences & In-Place Space Theorem -/

/-- Any nonempty block-aligned array (`0 < numBlocks`) forces `13 ≤ w` (`4096 < 2 ^ w`). -/
theorem dynBlockRep_w_ge {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hpos : 0 < st.numBlocks) : 13 ≤ w := by
  have hlt : 4096 < 2 ^ w := by
    have h1 := hrep.hN_bd
    rw [dynBlockLayout_b] at h1
    have : 1 * 4096 ≤ st.numBlocks * 4096 := Nat.mul_le_mul_right 4096 hpos
    omega
  by_contra hlt13
  have hw12 : w ≤ 12 := by omega
  have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hw12
  have h4096 : 2 ^ 12 = 4096 := by decide
  omega

/-- The empty state `DynBlockState.empty w` represents `⟨0, 0, fun _ => 0⟩` for every `w : ℕ`. -/
theorem dynBlockRep_empty (w : ℕ) :
    DynBlockRep w ⟨0, 0, fun _ => 0⟩ (DynBlockState.empty w) where
  hN := rfl
  hinit := rfl
  hinit_bd := Nat.two_pow_pos w
  ht_le := le_rfl
  hN_bd := by simp
  hmem_bd := fun _ => Nat.two_pow_pos w
  hread := fun i hi => by simp at hi
  hmode_full := fun _ => by simp
  hmode_bv := fun h => by simp at h
  hbv_win := fun h => by simp at h
  hbv01_birth := fun h => by simp at h
  hbv10_wf := fun h => by simp at h
  hchain_ver := fun h => by simp at h
  hchain_inv := fun h => by simp at h
  hchain_wf := fun h => by simp at h
  hchain_drain := fun h => by simp at h

/-- **2-Step Birth-Time Injection**: `activeBv01Count st ≤ 32 * w` at EVERY reachable state. -/
theorem activeBv01Count_le {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) : activeBv01Count st ≤ 32 * w := by
  cases hfull : st.fullInit with
  | true =>
    obtain ⟨_, _, _, _, h01, _⟩ := hrep.hmode_full hfull
    simp only [activeBv01Count_eq]
    rw [h01, Nat.zero_shiftRight, bvPopcount_zero]
    exact Nat.zero_le _
  | false =>
    obtain ⟨hbt, _, _, _, _⟩ := hrep.hbv_win hfull
    obtain ⟨birth, hbr, hsep⟩ := hrep.hbv01_birth hfull
    simp only [activeBv01Count_eq]
    rw [bvPopcount_eq_card]
    set S := (Finset.range (st.bvEnd - st.threshold)).filter fun k =>
      (st.bv01 >>> (st.threshold - st.bvBase)).testBit k = true
    have hbit : ∀ k ∈ S, st.threshold ≤ st.threshold + k ∧ st.threshold + k < st.bvEnd ∧
        st.bv01.testBit ((st.threshold + k) - st.bvBase) = true := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_range, bv_shiftRight_testBit] at hk
      refine ⟨by omega, by omega, ?_⟩
      have heq : st.threshold + k - st.bvBase = k + (st.threshold - st.bvBase) := by omega
      rw [heq]; exact hk.2
    let f : ℕ → ℕ := fun k => (st.threshold - 2 - birth (st.threshold + k)) / 2
    have hmaps : Set.MapsTo f ↑S ↑(Finset.range (32 * w)) := by
      intro k hk
      obtain ⟨h1, h2, h3⟩ := hbit k (Finset.mem_coe.mp hk)
      obtain ⟨hb1, hb2⟩ := hbr (st.threshold + k) h1 h2 h3
      simp only [Finset.mem_coe, Finset.mem_range, f]
      omega
    have hinj : Set.InjOn f ↑S := by
      intro k₁ hk₁ k₂ hk₂ hfeq
      obtain ⟨h1a, h1b, h1c⟩ := hbit k₁ (Finset.mem_coe.mp hk₁)
      obtain ⟨h2a, h2b, h2c⟩ := hbit k₂ (Finset.mem_coe.mp hk₂)
      obtain ⟨hb1, _⟩ := hbr (st.threshold + k₁) h1a h1b h1c
      obtain ⟨hb2, _⟩ := hbr (st.threshold + k₂) h2a h2b h2c
      by_contra hne
      have hBne : st.threshold + k₁ ≠ st.threshold + k₂ := by omega
      rcases hsep (st.threshold + k₁) (st.threshold + k₂) h1a h1b h1c h2a h2b h2c hBne with
        hs | hs <;> (dsimp only [f] at hfeq; omega)
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simpa using hcard

theorem oldSubgroups_mul_le_oldDrainQ_add {w : ℕ} (st : DynBlockState w) :
    oldSubgroups st * w ≤ oldDrainQ st + w := by
  unfold oldDrainQ
  split_ifs with h0
  · rw [h0]; simp
  · have hpos : 1 ≤ oldSubgroups st := by omega
    have hmul : oldSubgroups st * w = (oldSubgroups st - 1) * w + w := by
      have : oldSubgroups st = (oldSubgroups st - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
    omega

theorem curFull_mul_le_curChains {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) :
    st.curFull.length * w ≤ curChains st := by
  have hcf := (hrep.hchain_inv hc).2.2.2.2.2.2.2.2.2.2.2.1
  simp only [curChains_eq]
  have hEq : sgListChains st.sgMap st.curFull = st.curFull.length * w := by
    have haux : ∀ l : List ℕ, (∀ id ∈ l, ∃ e, st.sgMap id = some e ∧ e.idx.size = w) →
        sgListChains st.sgMap l = l.length * w := by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨e, he, hsz⟩ := hl a (by simp)
        simp only [sgListChains_cons, he, hsz, List.length_cons, Nat.add_mul, Nat.one_mul]
        rw [ih (fun id hid => hl id (by simp [hid]))]
        omega
    exact haux st.curFull (fun id hid => let ⟨e, he, _, _, hsz⟩ := hcf id hid; ⟨e, he, hsz⟩)
  omega

theorem sgTotalCount_mul_le_drain {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) :
    sgTotalCount st * w ≤ oldDrainQ st + curChains st + 2 * w := by
  have h1 := oldSubgroups_mul_le_oldDrainQ_add st
  have h2 := curFull_mul_le_curChains hrep hc
  have htot : sgTotalCount st =
      oldSubgroups st + st.curFull.length + (if st.latestSg.isSome then 1 else 0) := rfl
  rw [htot, Nat.add_mul, Nat.add_mul]
  have h3 : (if st.latestSg.isSome then 1 else 0) * w ≤ w := by split_ifs <;> omega
  omega

/-- In Mode `chain`, at least `27 * w` free unwritten blocks are always available. -/
theorem dynBlockRep_free_ge {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) :
    27 * w ≤ dynFreeBlocks st := by
  have h2 := (hrep.hchain_drain hc).2
  omega

/-- **Current-version live-chain bound**: `curChains st ≤ dynFreeBlocks st` in Mode `chain`. -/
theorem curChains_le_freeBlocks {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) :
    curChains st ≤ dynFreeBlocks st := by
  have hinv := hrep.hchain_inv hc
  have hwf := hrep.hchain_wf hc
  have hfull : st.fullInit = false := (hrep.hchain_ver hc).1
  obtain ⟨hbt, _, hbeN, _, _⟩ := hrep.hbv_win hfull
  set Fset := (Finset.range (st.numBlocks - st.threshold)).filter fun k =>
    ¬(st.threshold + k < st.bvEnd ∧
      st.bv01.testBit (st.threshold + k - st.bvBase) = true)
  have hFcard : Fset.card = dynFreeBlocks st := by
    simp only [dynFreeBlocks_eq, activeBv01Count_eq]
    rw [bvPopcount_eq_card]
    set Bset := (Finset.range (st.numBlocks - st.threshold)).filter fun k =>
      st.threshold + k < st.bvEnd ∧
      st.bv01.testBit (st.threshold + k - st.bvBase) = true
    have hBcard : Bset.card =
        ((Finset.range (st.bvEnd - st.threshold)).filter fun k =>
          (st.bv01 >>> (st.threshold - st.bvBase)).testBit k = true).card := by
      congr 1; ext k
      simp only [Bset, Finset.mem_filter, Finset.mem_range, bv_shiftRight_testBit]
      constructor
      · rintro ⟨_, hlt, htb⟩
        refine ⟨by omega, ?_⟩
        have heq : k + (st.threshold - st.bvBase) = st.threshold + k - st.bvBase := by omega
        rw [heq]; exact htb
      · rintro ⟨hlt, htb⟩
        refine ⟨by omega, by omega, ?_⟩
        have heq : st.threshold + k - st.bvBase = k + (st.threshold - st.bvBase) := by omega
        rw [heq]; exact htb
    have hcomp : Bset.card + Fset.card = st.numBlocks - st.threshold := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      have hunion : Bset ∪ Fset = Finset.range (st.numBlocks - st.threshold) := by
        ext k
        simp only [Bset, Fset, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h1 | h1)
          · exact h1.1
          · exact h1.1
        · intro hk
          by_cases hp : st.threshold + k < st.bvEnd ∧
              st.bv01.testBit (st.threshold + k - st.bvBase) = true
          · exact Or.inl ⟨hk, hp⟩
          · exact Or.inr ⟨hk, hp⟩
      rw [hunion, Finset.card_range]
    omega
  set curIds := st.curFull ++ st.latestSg.toList
  have hcur_nd : curIds.Nodup := by
    have hnd := hinv.1
    unfold allActiveSgIds at hnd
    rw [List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).2.1
  have hcur_chains : curChains st = sgListChains st.sgMap curIds := by
    unfold curIds; simp only [curChains_eq]
    have haux : ∀ l₁ l₂ : List ℕ,
        sgListChains st.sgMap (l₁ ++ l₂) =
          sgListChains st.sgMap l₁ + sgListChains st.sgMap l₂ := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a r ih => simp [ih, Nat.add_assoc]
    rw [haux]
    cases st.latestSg <;> simp
  set Ppred : ℕ × Fin w → Bool := fun p =>
    match st.sgMap p.1 with
    | none => false
    | some e => (e.idx.vals p.2).isSome
  set Pset := (curIds.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true
  have hPcard : Pset.card = sgListChains st.sgMap curIds := by
    have hmem_cur : ∀ id ∈ curIds, ∃ e, st.sgMap id = some e ∧ e.Inv := by
      intro id hid
      simp only [curIds, List.mem_append] at hid
      rcases hid with hcf | hlat
      · obtain ⟨e, he, hi, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.1 id hcf
        exact ⟨e, he, hi⟩
      · cases hls : st.latestSg with
        | none => rw [hls] at hlat; simp at hlat
        | some lid =>
          rw [hls] at hlat; simp only [Option.toList_some, List.mem_singleton] at hlat
          subst hlat
          obtain ⟨e, he, hi, _, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2 id hls
          exact ⟨e, he, hi⟩
    have hsum : ∀ (l : List ℕ), l.Nodup →
        (∀ id ∈ l, ∃ e, st.sgMap id = some e ∧ e.Inv) →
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
        set B := (rest.toFinset ×ˢ (Finset.univ : Finset (Fin w))).filter fun p => Ppred p = true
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
    exact hsum curIds hcur_nd hmem_cur
  let g : ℕ × Fin w → ℕ := fun p =>
    match st.sgMap p.1 with
    | none => 0
    | some e => (e.idx.vals p.2).getD 0 - st.threshold
  have hver_cur : ∀ p ∈ Pset, ∃ e B_u, st.sgMap p.1 = some e ∧ e.ver = st.vCur ∧
      e.idx.vals p.2 = some B_u := by
    intro ⟨id, s⟩ hp
    simp only [Pset, Ppred, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
      Finset.mem_univ, and_true] at hp
    have hev : ∃ e, st.sgMap id = some e ∧ e.ver = st.vCur := by
      simp only [curIds, List.mem_append] at hp
      rcases hp.1 with hcf | hlat
      · obtain ⟨e, he, _, hv, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.1 id hcf
        exact ⟨e, he, hv⟩
      · cases hls : st.latestSg with
        | none => rw [hls] at hlat; simp at hlat
        | some lid =>
          rw [hls] at hlat; simp only [Option.toList_some, List.mem_singleton] at hlat
          subst hlat
          obtain ⟨e, he, _, hv, _, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2 id hls
          exact ⟨e, he, hv⟩
    obtain ⟨e, he, hv⟩ := hev
    have hsome := hp.2
    rw [he] at hsome
    dsimp only at hsome
    cases hval : e.idx.vals s with
    | none => rw [hval] at hsome; simp at hsome
    | some B_u => exact ⟨e, B_u, he, hv, hval⟩
  have hmaps : Set.MapsTo g ↑Pset ↑Fset := by
    intro p hp
    obtain ⟨e, B_u, he, hv, hval⟩ := hver_cur p (Finset.mem_coe.mp hp)
    have hlive : isChainLive st e.ver B_u = true := by simp [isChainLive_eq, hv]
    obtain ⟨htB, hBN, _, _, hnbv, _⟩ := (hwf p.1 e p.2 B_u he hval).2.2.2.2.2 hlive
    simp only [Finset.mem_coe, Fset, Finset.mem_filter, Finset.mem_range, g, he, hval,
      Option.getD_some]
    refine ⟨by omega, ?_⟩
    rintro ⟨hlt, htb⟩
    have heq : st.threshold + (B_u - st.threshold) = B_u := by omega
    rw [heq] at hlt htb
    exact Bool.false_ne_true ((hnbv (by omega) hlt).1.symm.trans htb)
  have hinj : Set.InjOn g ↑Pset := by
    intro p₁ hp₁ p₂ hp₂ hgeq
    obtain ⟨e₁, B₁, he₁, hv₁, hval₁⟩ := hver_cur p₁ (Finset.mem_coe.mp hp₁)
    obtain ⟨e₂, B₂, he₂, hv₂, hval₂⟩ := hver_cur p₂ (Finset.mem_coe.mp hp₂)
    have hlive₁ : isChainLive st e₁.ver B₁ = true := by simp [isChainLive_eq, hv₁]
    have hlive₂ : isChainLive st e₂.ver B₂ = true := by simp [isChainLive_eq, hv₂]
    have htB₁ := ((hwf p₁.1 e₁ p₁.2 B₁ he₁ hval₁).2.2.2.2.2 hlive₁).1
    have htB₂ := ((hwf p₂.1 e₂ p₂.2 B₂ he₂ hval₂).2.2.2.2.2 hlive₂).1
    have hBeq : B₁ = B₂ := by
      dsimp only [g] at hgeq
      rw [he₁, he₂] at hgeq
      dsimp only at hgeq
      rw [hval₁, hval₂] at hgeq
      simp only [Option.getD_some] at hgeq
      omega
    subst hBeq
    have huniq := ((hwf p₁.1 e₁ p₁.2 B₁ he₁ hval₁).2.2.2.2.2 hlive₁).2.2.2.2.2
      p₂.1 e₂ p₂.2 he₂ hval₂ hlive₂
    exact Prod.ext huniq.1.symm huniq.2.symm
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [hPcard, hFcard, ← hcur_chains] at hcard
  exact hcard

/-- **In-Place Space Theorem (Theorem 11)**: at EVERY reachable state, all auxiliary structures
(`M`, `T`, `S`) fit strictly inside the `cU = 4092` free words of unwritten non-`bv01` blocks. -/
theorem dynBlockRep_space {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) :
    dynAuxWordSpace st ≤ dynFreeBlocks st * dynBlockLayout.cU := by
  simp only [dynAuxWordSpace_eq]
  split_ifs with hc
  · obtain ⟨_, htl, _⟩ := hrep.hchain_ver hc
    have hw13 : 13 ≤ w := dynBlockRep_w_ge hrep (by omega)
    have hfree27 : 27 * w ≤ dynFreeBlocks st := dynBlockRep_free_ge hrep hc
    have hG := sgTotalCount_mul_le_drain hrep hc
    have hdrain := hrep.hchain_drain hc
    have hsp := subgroupWordSpace_le w
    have hcur_le := curChains_le_freeBlocks hrep hc
    have hGw_le : sgTotalCount st * w + w ≤ 2 * dynFreeBlocks st := by
      by_cases hdz : dynFreeBlocks st ≤ 32 * w <;> omega
    have hcoeff : subgroupWordSpace w + 2 * w + 8 ≤ 1010 * w := by omega
    have hmul1 : sgTotalCount st * (subgroupWordSpace w + 2 * w + 8) ≤
        sgTotalCount st * (1010 * w) := Nat.mul_le_mul_left _ hcoeff
    have hmul2 : sgTotalCount st * (1010 * w) = 1010 * (sgTotalCount st * w) := by ring
    rw [dynBlockLayout_cU]
    omega
  · exact Nat.zero_le _

/-! ## Section 5: Chain-Lookup Characterizations & Mode Potentials -/

theorem isBv10Written_true_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hfull : st.fullInit = false) (B_w : ℕ) :
    isBv10Written st B_w = true ↔
      ∃ B_u, st.threshold ≤ B_u ∧ B_u < st.bvEnd ∧
        st.bv10.testBit (B_u - st.bvBase) = true ∧
        st.mem (dynBlockLayout.ptrAddr B_u) = B_w := by
  obtain ⟨hbt, _, _, _, _⟩ := hrep.hbv_win hfull
  obtain ⟨hwf1, _⟩ := hrep.hbv10_wf hfull
  simp only [isBv10Written_eq]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, htBu, _, hBuEnd, hbit, hback⟩
    exact ⟨st.mem (dynBlockLayout.ptrAddr B_w), htBu, hBuEnd, hbit, hback⟩
  · rintro ⟨B_u, htBu, hBuEnd, hbit, hptr⟩
    obtain ⟨_, hlt, hback⟩ := hwf1 B_u htBu hBuEnd hbit
    rw [hptr] at hlt hback
    rw [hback]
    exact ⟨hlt, htBu, by omega, hBuEnd, hbit, hptr⟩

theorem lookupSgWritten_some_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) (B_w : ℕ)
    (sgId : ℕ) (s : Fin w) (e : SubgroupEntry w) (B_u : ℕ) :
    lookupSgWritten st B_w = some (sgId, s, e, B_u) ↔
      st.sgMap sgId = some e ∧ e.idx.vals s = some B_u ∧ e.partner s = B_w := by
  have hwf := hrep.hchain_wf hc
  simp only [lookupSgWritten_eq]
  constructor
  · intro h
    split_ifs at h with h1 hs
    cases hsg : st.sgMap (st.mem (dynSgIdAddr B_w)) with
    | none => rw [hsg] at h; simp at h
    | some e0 =>
      rw [hsg] at h; dsimp only at h
      cases hv : e0.idx.vals ⟨st.mem (dynSlotAddr B_w), hs⟩ with
      | none => rw [hv] at h; simp at h
      | some bu0 =>
        rw [hv] at h; dsimp only at h
        split_ifs at h with hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hsg, hv, hp⟩
  · rintro ⟨hsg, hv, hp⟩
    obtain ⟨hlt, hsgAddr, hslAddr, _⟩ := hwf sgId e s B_u hsg hv
    rw [hp] at hlt hsgAddr hslAddr
    have h1 : st.useChain = true ∧ B_w < st.threshold := ⟨hc, hlt⟩
    have hs : st.mem (dynSlotAddr B_w) < w := by rw [hslAddr]; exact s.isLt
    simp only [h1, and_self, ↓reduceIte, hs, ↓reduceDIte, hsgAddr, hsg]
    have hfin : (⟨st.mem (dynSlotAddr B_w), hs⟩ : Fin w) = s := Fin.ext hslAddr
    rw [hfin, hv, hp]
    simp

theorem lookupSgWritten_none_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) (B_w : ℕ) :
    lookupSgWritten st B_w = none ↔
      ∀ sgId e (s : Fin w) B_u, st.sgMap sgId = some e → e.idx.vals s = some B_u →
        e.partner s ≠ B_w := by
  constructor
  · intro hnone sgId e s B_u hsg hv hp
    have hsome := (lookupSgWritten_some_iff hrep hc B_w sgId s e B_u).mpr ⟨hsg, hv, hp⟩
    rw [hnone] at hsome; simp at hsome
  · intro hall
    cases h : lookupSgWritten st B_w with
    | none => rfl
    | some val =>
      rcases val with ⟨sgId, s, e, B_u⟩
      obtain ⟨hsg, hv, hp⟩ := (lookupSgWritten_some_iff hrep hc B_w sgId s e B_u).mp h
      exact absurd hp (hall sgId e s B_u hsg hv)

theorem lookupSgUnwritten_some_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) (B_u : ℕ)
    (sgId : ℕ) (s : Fin w) (e : SubgroupEntry w) (B_w : ℕ) :
    lookupSgUnwritten st B_u = some (sgId, s, e, B_w) ↔
      st.sgMap sgId = some e ∧ e.idx.vals s = some B_u ∧ e.partner s = B_w ∧
      isChainLive st e.ver B_u = true := by
  have hwf := hrep.hchain_wf hc
  simp only [lookupSgUnwritten_eq]
  constructor
  · intro h
    split_ifs at h with h1 h2
    cases hlw : lookupSgWritten st (st.mem (dynBlockLayout.ptrAddr B_u)) with
    | none => rw [hlw] at h; simp at h
    | some val =>
      rcases val with ⟨sgId0, s0, e0, bu0⟩
      rw [hlw] at h; dsimp only at h
      split_ifs at h with h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hsg, hv, hp⟩ :=
        (lookupSgWritten_some_iff hrep hc _ sgId0 s0 e0 bu0).mp hlw
      rw [h3.1] at hv
      exact ⟨hsg, hv, hp, h3.2⟩
  · rintro ⟨hsg, hv, hp, hlive⟩
    have hw := hwf sgId e s B_u hsg hv
    have hBwlt : B_w < st.threshold := by rw [← hp]; exact hw.1
    obtain ⟨htBu, hBuN, hptrW, hptrU, _, _⟩ := hw.2.2.2.2.2 hlive
    rw [hp] at hptrW hptrU
    have h1 : st.useChain = true ∧ st.threshold ≤ B_u ∧ B_u < st.numBlocks := ⟨hc, htBu, hBuN⟩
    simp only [h1, and_self, ↓reduceIte, hptrU]
    have h2 : B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u := ⟨hBwlt, hptrW⟩
    simp only [h2, and_self, ↓reduceIte]
    have hlw := (lookupSgWritten_some_iff hrep hc B_w sgId s e B_u).mpr ⟨hsg, hv, hp⟩
    rw [hlw]
    simp [hlive]

theorem lookupSgUnwritten_none_iff {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hc : st.useChain = true) (B_u : ℕ) :
    lookupSgUnwritten st B_u = none ↔
      ∀ sgId e (s : Fin w), st.sgMap sgId = some e → e.idx.vals s = some B_u →
        isChainLive st e.ver B_u = false := by
  constructor
  · intro hnone sgId e s hsg hv
    cases hl : isChainLive st e.ver B_u with
    | false => rfl
    | true =>
      have hsome := (lookupSgUnwritten_some_iff hrep hc B_u sgId s e (e.partner s)).mpr
        ⟨hsg, hv, rfl, hl⟩
      rw [hnone] at hsome; simp at hsome
  · intro hall
    cases h : lookupSgUnwritten st B_u with
    | none => rfl
    | some val =>
      rcases val with ⟨sgId, s, e, B_w⟩
      obtain ⟨hsg, hv, _, hl⟩ := (lookupSgUnwritten_some_iff hrep hc B_u sgId s e B_w).mp h
      exact absurd hl (by rw [hall sgId e s hsg hv]; decide)

theorem lookupSgWritten_of_useChain_false {w : ℕ} {st : DynBlockState w}
    (h : st.useChain = false) (B_w : ℕ) : lookupSgWritten st B_w = none := by
  simp only [lookupSgWritten_eq]; simp [h]

theorem lookupSgUnwritten_of_useChain_false {w : ℕ} {st : DynBlockState w}
    (h : st.useChain = false) (B_u : ℕ) : lookupSgUnwritten st B_u = none := by
  simp only [lookupSgUnwritten_eq]; simp [h]

/-- Under `DynBlockRep`, Mode `full` or Mode `bitvec` has zero subgroup chains, missing slots,
versions, gold coins, and version-dictionary popcount. -/
theorem dynBlockPot_of_not_useChain {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hnc : st.useChain = false) :
    dynBlockPot w st = 40 * activeBv10Count st := by
  have hclean : st.verDict = VerDictState.empty 3 w ∧ st.vCur = 0 ∧
      (∀ id, st.sgMap id = none) ∧ st.latestSg = none ∧ st.curFull = [] ∧
      (∀ v, st.verSgs v = []) := by
    cases hf : st.fullInit with
    | true =>
      have hm := hrep.hmode_full hf
      exact ⟨hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    | false =>
      have hm := hrep.hmode_bv hf hnc
      exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hvd, hvc, _, hlat, hcf, _⟩ := hclean
  simp only [dynBlockPot_eq, sgTotalChains_eq, oldChains_eq, curChains_eq, sgMissingSlots_eq,
    sgGoldNum_eq]
  rw [hvc, hlat, hcf, hvd, bitsetPopcount_empty]
  simp

theorem dynBlockPot_of_fullInit {w : ℕ} {mb : DynBlockModel} {st : DynBlockState w}
    (hrep : DynBlockRep w mb st) (hf : st.fullInit = true) :
    dynBlockPot w st = 0 := by
  have hm := hrep.hmode_full hf
  rw [dynBlockPot_of_not_useChain hrep hm.2.1]
  simp only [activeBv10Count_eq]
  rw [hm.2.2.2.2.2.1, Nat.zero_shiftRight, bvPopcount_zero]

end Papers.arxiv_1803_09675
