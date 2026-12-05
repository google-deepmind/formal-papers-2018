module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.BitPacking
public import CslibFrontier.Probability.HashFamily.MultiplyShift
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Static $y$-Fast Trie on 2-Universal Multiply-Shift Hashing

This module constructs and verifies a concrete static $y$-fast trie (`main.tex:343-351`)
parameterized by bit-width `W ≥ 1`, built directly on `Cslib.Probability.multiplyShift`:

- `groupByKey`: linear-time run-grouper used both to deduplicate sorted `(key, pos)` arrays
  into strictly increasing `KeyRun` intervals and to construct each $x$-fast trie level.
- `ChainedTable W` / `buildChainedTable` / `lookupChainedTable`: chained hash table of `2^M`
  buckets hashed via `multiplyShift W M seed`, deterministically exact (`lookupChainedTable_spec`)
  with expected lookup cost `≤ 4` over a uniform seed (`expected_lookupChainedTable_cost_le`).
- `StaticYFastTrie W` / `buildYFastTrie` / `yFastQuerySplit`: partitions the deduplicated keys
  into chunks of size `W`, indexes the `≤ ⌈n / W⌉` chunk representatives in `W + 1` level hash
  tables, and answers split-rank (predecessor/successor) queries deterministically exactly for
  every seed (`yFastQuerySplit_spec`) in `O(log W) = O(log log U)` expected time over a uniform
  seed (`expected_yFastQuerySplit_cost_le`), with worst-case `O(n + W)` build time and space
  (`buildYFastTrie_buildSteps_and_space_le`).
-/

public section

namespace Papers.arxiv_1801_04425

open Cslib.Probability

section RunGrouping

/-- Contiguous key run `(key, loIdx, hiIdx)` produced by linear-time grouping of sorted items. -/
structure KeyRun where
  /-- Key value shared across the interval `[loIdx, hiIdx]`. -/
  key : ℕ
  /-- First index in the source array with this key. -/
  loIdx : ℕ
  /-- Last index in the source array with this key. -/
  hiIdx : ℕ
  deriving DecidableEq

/-- Group consecutive elements of a non-decreasing list into contiguous `KeyRun` intervals
starting at offset `idx`. -/
def groupByKey {α : Type*} (keyOf : α → ℕ) : ℕ → List α → List KeyRun
  | _, [] => []
  | idx, x :: rest =>
    let k := keyOf x
    match groupByKey keyOf (idx + 1) rest with
    | [] => [⟨k, idx, idx⟩]
    | r :: rs =>
      if k = r.key then { r with loIdx := idx } :: rs
      else ⟨k, idx, idx⟩ :: r :: rs

/-- Unified specification for `groupByKey` on any list sorted by `keyOf`. -/
theorem groupByKey_spec {α : Type*} (keyOf : α → ℕ) (xs : List α)
    (hxs : xs.Pairwise fun a b => keyOf a ≤ keyOf b) (idx : ℕ) :
    let gs := groupByKey keyOf idx xs
    gs.Pairwise (fun a b => a.key < b.key) ∧
      gs.length ≤ xs.length ∧
      (gs = [] ↔ xs = []) ∧
      (∀ r ∈ gs, idx ≤ r.loIdx ∧ r.loIdx ≤ r.hiIdx ∧ r.hiIdx < idx + xs.length) ∧
      (∀ r, gs.head? = some r → r.loIdx = idx ∧
        ∀ x ∈ xs, r.key ≤ keyOf x) ∧
      (∀ r, gs.getLast? = some r → r.hiIdx + 1 = idx + xs.length) ∧
      (∀ k (hk : k + 1 < gs.length),
        (gs[k]'(Nat.lt_of_succ_lt hk)).hiIdx + 1 = (gs[k + 1]'hk).loIdx) ∧
      (∀ r ∈ gs, ∀ j (hj : j < xs.length),
        keyOf (xs[j]'hj) = r.key ↔ r.loIdx ≤ idx + j ∧ idx + j ≤ r.hiIdx) ∧
      (∀ j (hj : j < xs.length), ∃ r ∈ gs, r.key = keyOf (xs[j]'hj)) := by
  induction xs generalizing idx with
  | nil =>
    simp [groupByKey]
  | cons x rest ih =>
    have hrest_pw : rest.Pairwise fun a b => keyOf a ≤ keyOf b := (List.pairwise_cons.mp hxs).2
    have hx_le : ∀ y ∈ rest, keyOf x ≤ keyOf y := (List.pairwise_cons.mp hxs).1
    have hih := ih hrest_pw (idx + 1)
    have hrec_eq : groupByKey keyOf idx (x :: rest) =
        match groupByKey keyOf (idx + 1) rest with
        | [] => [⟨keyOf x, idx, idx⟩]
        | r :: rs =>
          if keyOf x = r.key then { r with loIdx := idx } :: rs
          else ⟨keyOf x, idx, idx⟩ :: r :: rs := rfl
    cases hrec : groupByKey keyOf (idx + 1) rest with
    | nil =>
      rw [hrec] at hih hrec_eq
      dsimp only at hrec_eq ⊢
      rw [hrec_eq]
      have hrest_nil : rest = [] := hih.2.2.1.mp rfl
      subst hrest_nil
      refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        simp only [List.head?_cons, Option.some.injEq] at hr; subst hr; simp
      · intro r hr
        simp only [List.getLast?_singleton, Option.some.injEq] at hr; subst hr; simp
      · intro k hk; simp at hk
      · intro r hr j hj
        simp only [List.mem_singleton] at hr; subst hr
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp
      · intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact ⟨⟨keyOf x, idx, idx⟩, List.mem_singleton_self _, rfl⟩
    | cons r rs =>
      rw [hrec] at hih hrec_eq
      dsimp only at hrec_eq ⊢
      rw [hrec_eq]
      have hr_head := hih.2.2.2.2.1 r rfl
      have hr_lo : r.loIdx = idx + 1 := hr_head.1
      have hr_mem : r ∈ r :: rs := List.mem_cons_self
      have hr_bounds := hih.2.2.2.1 r hr_mem
      have hrest_ne : rest ≠ [] := fun hn => by
        have := hih.2.2.1.mpr hn; simp at this
      have hx_le_r : keyOf x ≤ r.key := by
        obtain ⟨y, hy_mem, hy_eq⟩ : ∃ y ∈ rest, keyOf y = r.key := by
          obtain ⟨j, hj, hjeq⟩ : ∃ j, ∃ hj : j < rest.length,
              r.loIdx ≤ idx + 1 + j ∧ idx + 1 + j ≤ r.hiIdx := by
            refine ⟨0, List.length_pos_of_ne_nil hrest_ne, by omega, by omega⟩
          exact ⟨rest[j]'hj, List.getElem_mem hj, (hih.2.2.2.2.2.2.2.1 r hr_mem j hj).mpr hjeq⟩
        rw [← hy_eq]; exact hx_le y hy_mem
      split_ifs with heq
      · set r' : KeyRun := { r with loIdx := idx }
        have hpw1 := List.pairwise_cons.mp hih.1
        have hpw' : (r' :: rs).Pairwise fun a b => a.key < b.key :=
          List.pairwise_cons.mpr ⟨hpw1.1, hpw1.2⟩
        refine ⟨hpw', by simp only [List.length_cons] at hih ⊢; omega, by simp, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨le_rfl, by dsimp [r']; omega, by simp only [r', List.length_cons]; omega⟩
          · have hb := hih.2.2.2.1 a (List.mem_cons_of_mem _ ha')
            exact ⟨by omega, hb.2.1, by simp only [List.length_cons]; omega⟩
        · intro a ha
          simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
          refine ⟨rfl, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_of_eq heq.symm
          · exact hr_head.2 y hy'
        · intro a ha
          have hlast := hih.2.2.2.2.2.1 a
          cases hrs : rs with
          | nil =>
            rw [hrs] at ha
            simp only [List.getLast?_singleton, Option.some.injEq] at ha; subst ha
            have h0 := hih.2.2.2.2.2.1 r (by rw [hrs]; rfl)
            have hlen : (x :: rest).length = rest.length + 1 := rfl
            dsimp only [r']; omega
          | cons b bs =>
            rw [hrs] at ha hlast
            simp only [List.getLast?_cons_cons] at ha hlast
            have h0 := hlast ha
            simp only [List.length_cons]; omega
        · intro k hk
          have h0 := hih.2.2.2.2.2.2.1 k hk
          cases k with
          | zero => simpa [r'] using h0
          | succ k' => exact h0
        · intro a ha j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp only [r', heq, true_iff]; omega
            · have hr_lt_a : r.key < a.key := (List.pairwise_cons.mp hih.1).1 a ha'
              have hb := hih.2.2.2.1 a (List.mem_cons_of_mem _ ha')
              simp only [heq, hr_lt_a.ne, false_iff]; omega
          | succ j' =>
            have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
            simp only [List.getElem_cons_succ]
            have hsum : idx + (j' + 1) = idx + 1 + j' := by omega
            rw [hsum]
            rcases List.mem_cons.mp ha with rfl | ha'
            · have h0 := hih.2.2.2.2.2.2.2.1 r hr_mem j' hj'
              dsimp [r']
              rw [h0]; omega
            · exact hih.2.2.2.2.2.2.2.1 a (List.mem_cons_of_mem _ ha') j' hj'
        · intro j hj
          cases j with
          | zero => exact ⟨r', List.mem_cons_self, heq.symm⟩
          | succ j' =>
            have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
            obtain ⟨a, ha, haeq⟩ := hih.2.2.2.2.2.2.2.2 j' hj'
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact ⟨r', List.mem_cons_self, haeq⟩
            · exact ⟨a, List.mem_cons_of_mem _ ha', haeq⟩
      · have hx_lt_r : keyOf x < r.key := lt_of_le_of_ne hx_le_r heq
        set nr : KeyRun := ⟨keyOf x, idx, idx⟩
        have hpw' : (nr :: r :: rs).Pairwise fun a b => a.key < b.key := by
          rw [List.pairwise_cons]
          refine ⟨fun a ha => ?_, hih.1⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hx_lt_r
          · exact lt_trans hx_lt_r ((List.pairwise_cons.mp hih.1).1 a ha')
        refine ⟨hpw', by simp only [List.length_cons] at hih ⊢; omega, by simp, ?_, ?_, ?_, ?_,
          ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨le_rfl, le_rfl, by simp [nr]⟩
          · have hb := hih.2.2.2.1 a ha'
            exact ⟨by omega, hb.2.1, by simp only [List.length_cons]; omega⟩
        · intro a ha
          simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
          refine ⟨rfl, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact hx_le y hy'
        · intro a ha
          simp only [List.getLast?_cons_cons] at ha
          have h0 := hih.2.2.2.2.2.1 a ha
          simp only [List.length_cons]; omega
        · intro k hk
          cases k with
          | zero => simp [nr, hr_lo]
          | succ k' => exact hih.2.2.2.2.2.2.1 k' (Nat.lt_of_succ_lt_succ hk)
        · intro a ha j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            rcases List.mem_cons.mp ha with rfl | ha'
            · simp [nr]
            · have hx_lt_a : keyOf x < a.key := by
                rcases List.mem_cons.mp ha' with rfl | ha''
                · exact hx_lt_r
                · exact lt_trans hx_lt_r ((List.pairwise_cons.mp hih.1).1 a ha'')
              have hb := hih.2.2.2.1 a ha'
              simp only [hx_lt_a.ne, false_iff]; omega
          | succ j' =>
            have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
            simp only [List.getElem_cons_succ]
            have hsum : idx + (j' + 1) = idx + 1 + j' := by omega
            rw [hsum]
            rcases List.mem_cons.mp ha with rfl | ha'
            · have hlt_y : keyOf x < keyOf (rest[j']'hj') :=
                lt_of_lt_of_le hx_lt_r (hr_head.2 _ (List.getElem_mem hj'))
              simp only [nr, hlt_y.ne', false_iff]; omega
            · exact hih.2.2.2.2.2.2.2.1 a ha' j' hj'
        · intro j hj
          cases j with
          | zero => exact ⟨nr, List.mem_cons_self, rfl⟩
          | succ j' =>
            have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
            obtain ⟨a, ha, haeq⟩ := hih.2.2.2.2.2.2.2.2 j' hj'
            exact ⟨a, List.mem_cons_of_mem _ ha, haeq⟩

/-- Linear-time deduplication of a sorted `(key, pos)` array into strictly increasing `KeyRun`s. -/
def dedupSortedKeys (arr : Array (ℕ × ℕ)) : Array KeyRun :=
  (groupByKey Prod.fst 0 arr.toList).toArray

/-- Deduplicated prefix runs at level `ℓ` (`shift = W - ℓ`) over sorted chunk representatives. -/
def buildLevelEntries (W ℓ : ℕ) (reps : Array ℕ) : List KeyRun :=
  groupByKey (fun k => k >>> (W - ℓ)) 0 reps.toList

end RunGrouping

section StaticYFastTrie

/-- Chained hash table for `W`-bit keys built using `Cslib.Probability.multiplyShift W M seed`. -/
structure ChainedTable (W : ℕ) where
  /-- Log2 of number of hash buckets (`M ≤ W`). -/
  M : ℕ
  /-- Array of `2 ^ M` collision chains. -/
  buckets : Array (List KeyRun)

/-- Build a chained hash table of `2 ^ M` buckets from `entries` using `multiplyShift W M seed`. -/
def buildChainedTable (W M : ℕ) (seed : Fin (2 ^ (W - 1))) (entries : List KeyRun) :
    ChainedTable W :=
  let init : Array (List KeyRun) := Array.replicate (2 ^ M) []
  let filled := entries.foldl (fun tbl e =>
    if h : e.key < 2 ^ W then
      let b := multiplyShift W M seed ⟨e.key, h⟩
      if hb : b < tbl.size then tbl.set b (e :: tbl[b]) hb else tbl
    else tbl) init
  ⟨M, filled⟩

/-- Exact bucket lookup in `ChainedTable W`, returning `(result, steps)` with
`steps = 1 + bucket.length`. -/
def lookupChainedTable {W : ℕ} (tbl : ChainedTable W) (seed : Fin (2 ^ (W - 1))) (p : ℕ) :
    Option KeyRun × ℕ :=
  if h : p < 2 ^ W then
    let b := multiplyShift W tbl.M seed ⟨p, h⟩
    if hb : b < tbl.buckets.size then
      let bucket := tbl.buckets[b]
      (bucket.find? (fun e => e.key == p), 1 + bucket.length)
    else (none, 1)
  else (none, 1)

/-- Static $y$-fast trie over a sorted `(key, pos)` array with `W`-bit keys (`1 ≤ W`), built
using 2-universal `Cslib.Probability.multiplyShift` hashing (`main.tex:343-351`). -/
structure StaticYFastTrie (W : ℕ) where
  /-- Sorted `(key, pos)` array of length `n`. -/
  sorted : Array (ℕ × ℕ)
  /-- Deduplicated strictly increasing key runs. -/
  runs : Array KeyRun
  /-- Chunk size `B = max 1 W`. -/
  chunkSize : ℕ
  /-- Chunk representative keys (`reps[c] = runs[c * B].key`), length `m ≤ ⌈u / B⌉`. -/
  reps : Array ℕ
  /-- Log2 of hash table size per level (`M = Nat.clog 2 (max 1 reps.size)`). -/
  tableLogSize : ℕ
  /-- `W + 1` level chained hash tables (`levels[ℓ]` stores `(W - ℓ)`-shifted prefixes). -/
  levels : Array (ChainedTable W)
  /-- Worst-case construction time in RAM steps. -/
  buildSteps : ℕ
  /-- Total allocated word space. -/
  wordSpace : ℕ

/-- Extract every `B`-th key from `runs` as chunk representatives. -/
def extractChunkReps (runs : Array KeyRun) (B : ℕ) : Array ℕ :=
  if B = 0 then #[]
  else
    let m := (runs.size + B - 1) / B
    Array.ofFn fun c : Fin m =>
      if h : c.val * B < runs.size then runs[c.val * B].key else 0

/-- Construct a `StaticYFastTrie W` for a sorted `(key, pos)` array with `W`-bit keys and
uniform random seed `seed : Fin (2 ^ (W - 1))`. -/
def buildYFastTrie (W : ℕ) (sorted : Array (ℕ × ℕ)) (seed : Fin (2 ^ (W - 1))) :
    StaticYFastTrie W :=
  let runs := dedupSortedKeys sorted
  let B := max 1 W
  let reps := extractChunkReps runs B
  let M := Nat.clog 2 (max 1 reps.size)
  let levels := Array.ofFn fun ℓ : Fin (W + 1) =>
    buildChainedTable W M seed (buildLevelEntries W ℓ.val reps)
  let numTables := W + 1
  let tableSlots := 2 ^ M
  { sorted := sorted
    runs := runs
    chunkSize := B
    reps := reps
    tableLogSize := M
    levels := levels
    buildSteps := 4 * sorted.size + 4 * numTables * (reps.size + tableSlots) + 4
    wordSpace := 3 * sorted.size + 3 * runs.size + numTables * (3 * reps.size + tableSlots) + 8 }

/-- Binary search on $x$-fast trie levels `[lo, hi)` using fixed fuel `fuel`. -/
def xFastLevelSearchAux {W : ℕ} (trie : StaticYFastTrie W) (seed : Fin (2 ^ (W - 1)))
    (q : ℕ) : ℕ → ℕ → ℕ → Option KeyRun → ℕ → (ℕ × Option KeyRun × ℕ)
  | 0, lo, _, best, cost => (lo, best, cost)
  | fuel + 1, lo, hi, best, cost =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < trie.levels.size then
        let (res, stepCost) := lookupChainedTable trie.levels[mid] seed (q >>> (W - mid))
        match res with
        | some e => xFastLevelSearchAux trie seed q fuel mid hi (some e) (cost + stepCost)
        | none => xFastLevelSearchAux trie seed q fuel lo mid best (cost + stepCost)
      else (lo, best, cost + 1)
    else (lo, best, cost)

/-- Binary search inside `runs[lo .. hi)` for the first index with `key ≥ q` (`lowerBound`),
returning `(idx, steps)`. -/
def runLowerBoundAux (runs : Array KeyRun) (q : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ)
  | 0, lo, _, steps => (lo, steps)
  | fuel + 1, lo, hi, steps =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < runs.size then
        if runs[mid].key < q then
          runLowerBoundAux runs q fuel (mid + 1) hi (steps + 1)
        else
          runLowerBoundAux runs q fuel lo mid (steps + 1)
      else (lo, steps + 1)
    else (lo, steps)

/-- Query a `StaticYFastTrie W` for the split rank `r_split` in `trie.sorted` (number of entries
with `key < q`), returning `(r_split, steps)`. -/
def yFastQuerySplit {W : ℕ} (trie : StaticYFastTrie W) (seed : Fin (2 ^ (W - 1))) (q : ℕ) :
    ℕ × ℕ :=
  if trie.runs.size = 0 then (0, 1)
  else if q ≥ 2 ^ W then (trie.sorted.size, 1)
  else
    let fuelX := Nat.clog 2 (W + 1)
    let (res0, cost0) :=
      if h0 : 0 < trie.levels.size then lookupChainedTable trie.levels[0] seed 0 else (none, 1)
    let (ℓ, best, costX) := xFastLevelSearchAux trie seed q fuelX 0 (W + 1) res0 cost0
    let targetChunk :=
      match best with
      | none => 0
      | some e =>
        if ℓ = W then e.loIdx
        else if q.testBit (W - 1 - ℓ) then e.hiIdx
        else if e.loIdx = 0 then 0 else e.loIdx - 1
    let lo := min (targetChunk * trie.chunkSize) trie.runs.size
    let hi := min ((targetChunk + 1) * trie.chunkSize) trie.runs.size
    let fuelC := Nat.clog 2 (trie.chunkSize + 1)
    let (runIdx, costC) := runLowerBoundAux trie.runs q fuelC lo hi 0
    let splitIdx :=
      if hidx : runIdx < trie.runs.size then trie.runs[runIdx].loIdx
      else trie.sorted.size
    (splitIdx, costX + costC + 2)

/-- Exact split-rank specification for a sorted `(key, pos)` array: `r_split` is the count of
entries with `key < q`. -/
@[expose] def IsSplitRank (sorted : Array (ℕ × ℕ)) (q r_split : ℕ) : Prop :=
  r_split ≤ sorted.size ∧
    (∀ j (hj : j < sorted.size), j < r_split → (sorted[j]'hj).1 < q) ∧
    (∀ j (hj : j < sorted.size), r_split ≤ j → q ≤ (sorted[j]'hj).1)

private theorem isSplitRank_intro {sorted : Array (ℕ × ℕ)} {q r_split : ℕ}
    (hr : r_split ≤ sorted.size)
    (hl : ∀ j (hj : j < sorted.size), j < r_split → (sorted[j]'hj).1 < q)
    (hu : ∀ j (hj : j < sorted.size), r_split ≤ j → q ≤ (sorted[j]'hj).1) :
    IsSplitRank sorted q r_split :=
  ⟨hr, hl, hu⟩

/-- Exactness of `lookupChainedTable` on a table built from entries with distinct keys `< 2^W`. -/
theorem lookupChainedTable_spec {W M : ℕ} (hM : M ≤ W) (seed : Fin (2 ^ (W - 1)))
    (entries : List KeyRun)
    (hbound : ∀ e ∈ entries, e.key < 2 ^ W)
    (hnodup : (entries.map KeyRun.key).Nodup)
    {p : ℕ} (hp : p < 2 ^ W) :
    let tbl := buildChainedTable W M seed entries
    let res := lookupChainedTable tbl seed p
    (∀ e, res.1 = some e ↔ e ∈ entries ∧ e.key = p) ∧
      res.2 = 1 + (entries.filter fun e =>
        if h : e.key < 2 ^ W then
          multiplyShift W M seed ⟨e.key, h⟩ == multiplyShift W M seed ⟨p, hp⟩
        else false).length := by
  have hhash_lt : ∀ x : Fin (2 ^ W), multiplyShift W M seed x < 2 ^ M := by
    intro x
    unfold multiplyShift
    have hpow : 2 ^ W = 2 ^ (W - M) * 2 ^ M := by rw [← pow_add]; congr 1; omega
    have hmod : (2 * seed.val + 1) * x.val % 2 ^ W < 2 ^ (W - M) * 2 ^ M := by
      rw [← hpow]; exact Nat.mod_lt _ (by positivity)
    exact Nat.div_lt_of_lt_mul hmod
  let step (tbl : Array (List KeyRun)) (e : KeyRun) : Array (List KeyRun) :=
    if h : e.key < 2 ^ W then
      let b := multiplyShift W M seed ⟨e.key, h⟩
      if hb : b < tbl.size then tbl.set b (e :: tbl[b]) hb else tbl
    else tbl
  have hfold_size : ∀ (es : List KeyRun) (init : Array (List KeyRun)),
      init.size = 2 ^ M → (es.foldl step init).size = 2 ^ M := by
    intro es
    induction es with
    | nil => intro init hsz; exact hsz
    | cons e es ih =>
      intro init hsz
      simp only [List.foldl_cons]
      apply ih
      dsimp only [step]
      split_ifs <;> simp [hsz]
  have hfold_perm : ∀ (es : List KeyRun) (init : Array (List KeyRun))
      (hsz : init.size = 2 ^ M), (∀ e ∈ es, e.key < 2 ^ W) →
      ∀ bucket (hb : bucket < 2 ^ M),
        ((es.foldl step init)[bucket]'(by rw [hfold_size es init hsz]; exact hb)).Perm
          ((es.filter fun e =>
            if h : e.key < 2 ^ W then multiplyShift W M seed ⟨e.key, h⟩ == bucket else false) ++
            init[bucket]'(hsz ▸ hb)) := by
    intro es
    induction es with
    | nil => intro init hsz _ bucket hb; simp
    | cons e es ih =>
      intro init hsz hbd bucket hb
      have he : e.key < 2 ^ W := hbd e List.mem_cons_self
      have hbe : multiplyShift W M seed ⟨e.key, he⟩ < init.size := by rw [hsz]; exact hhash_lt _
      set b0 := multiplyShift W M seed ⟨e.key, he⟩
      set init' := init.set b0 (e :: init[b0]'hbe) hbe
      have hsz' : init'.size = 2 ^ M := by simp [init', hsz]
      have hperm := ih init' hsz' (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) bucket hb
      have hstep_eq : step init e = init' := by
        simp only [step, he, ↓reduceDIte]
        have hbe' : b0 < init.size := hbe
        simp only [show multiplyShift W M seed ⟨e.key, he⟩ = b0 from rfl, hbe', ↓reduceDIte, init']
      simp only [List.foldl_cons, hstep_eq, List.filter_cons, he, ↓reduceDIte]
      by_cases hbeq : b0 = bucket
      · have hbeqT : (multiplyShift W M seed ⟨e.key, he⟩ == bucket) = true := beq_iff_eq.mpr hbeq
        simp only [hbeqT, ↓reduceIte]
        have hget : init'[bucket]'(hsz' ▸ hb) = e :: init[bucket]'(hsz ▸ hb) := by
          simp [init', hbeq]
        rw [hget] at hperm
        exact hperm.trans List.perm_middle
      · have hbeqF : (multiplyShift W M seed ⟨e.key, he⟩ == bucket) = false :=
          beq_eq_false_iff_ne.mpr hbeq
        simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
        have hget : init'[bucket]'(hsz' ▸ hb) = init[bucket]'(hsz ▸ hb) := by
          dsimp only [init']; exact Array.getElem_set_ne hbe (hsz ▸ hb) hbeq
        rwa [hget] at hperm
  have hres1 := hfold_size entries (Array.replicate (2 ^ M) []) (by simp)
  set b := multiplyShift W M seed ⟨p, hp⟩
  have hb_lt : b < 2 ^ M := hhash_lt ⟨p, hp⟩
  have hb_sz : b < (buildChainedTable W M seed entries).buckets.size := by
    simpa [buildChainedTable] using hb_lt.trans_eq hres1.symm
  have hbucket_perm : ((buildChainedTable W M seed entries).buckets[b]'hb_sz).Perm
      (entries.filter fun e =>
        if h : e.key < 2 ^ W then multiplyShift W M seed ⟨e.key, h⟩ == b else false) := by
    simpa [buildChainedTable] using
      hfold_perm entries (Array.replicate (2 ^ M) []) (by simp) hbound b hb_lt
  dsimp only [lookupChainedTable]
  simp only [hp, ↓reduceDIte]
  have hb_sz' : b < (buildChainedTable W M seed entries).buckets.size := hb_sz
  simp only [show multiplyShift W (buildChainedTable W M seed entries).M seed ⟨p, hp⟩ = b from rfl,
    hb_sz', ↓reduceDIte]
  refine ⟨fun e => ?_, by rw [hbucket_perm.length_eq]⟩
  constructor
  · intro hfind
    have hmem : e ∈ (buildChainedTable W M seed entries).buckets[b]'hb_sz :=
      List.mem_of_find?_eq_some hfind
    have hpeq : e.key = p := by simpa using List.find?_some hfind
    exact ⟨(List.mem_filter.mp (hbucket_perm.subset hmem)).1, hpeq⟩
  · rintro ⟨he_mem, hpeq⟩
    have hmem_filt : e ∈ entries.filter (fun x =>
        if h : x.key < 2 ^ W then multiplyShift W M seed ⟨x.key, h⟩ == b else false) := by
      refine List.mem_filter.mpr ⟨he_mem, ?_⟩
      have hlt := hbound e he_mem
      simp only [hlt, ↓reduceDIte, beq_iff_eq]
      congr 1; exact Fin.ext hpeq
    have hmem_b : e ∈ (buildChainedTable W M seed entries).buckets[b]'hb_sz :=
      hbucket_perm.symm.subset hmem_filt
    have hfind_ne : ((buildChainedTable W M seed entries).buckets[b]'hb_sz).find?
        (fun x => x.key == p) ≠ none := by
      rw [ne_eq, List.find?_eq_none]
      push Not
      exact ⟨e, hmem_b, by simp [hpeq]⟩
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hfind_ne
    have he'_mem : e' ∈ entries :=
      (List.mem_filter.mp (hbucket_perm.subset (List.mem_of_find?_eq_some he'))).1
    have he'_key : e'.key = p := by simpa using List.find?_some he'
    have hnd_e : ∀ (es : List KeyRun), (es.map KeyRun.key).Nodup →
        ∀ x ∈ es, ∀ y ∈ es, x.key = y.key → x = y := by
      intro es
      induction es with
      | nil => intro _ _ hx; simp at hx
      | cons a as ih =>
        intro hnd x hx y hy hxy
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hx with rfl | hx' <;>
        rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd (List.mem_map.mpr ⟨y, hy', hxy.symm⟩) hnd.1
        · exact absurd (List.mem_map.mpr ⟨x, hx', hxy⟩) hnd.1
        · exact ih hnd.2 x hx' y hy' hxy
    have heq : e' = e := hnd_e entries hnodup e' he'_mem e he_mem (he'_key.trans hpeq.symm)
    rwa [heq] at he'

/-- Expected bucket-lookup cost over a uniform random seed `seed : Fin (2 ^ (W - 1))` is `≤ 4`,
proved directly from `Cslib.Probability.card_filter_multiplyShift_eq_le`. -/
theorem expected_lookupChainedTable_cost_le {W M : ℕ} (hW : 1 ≤ W) (hM : M ≤ W)
    (entries : List KeyRun)
    (hbound : ∀ e ∈ entries, e.key < 2 ^ W)
    (hnodup : (entries.map KeyRun.key).Nodup)
    (hcard : entries.length ≤ 2 ^ M)
    {p : ℕ} (hp : p < 2 ^ W) :
    (∑ seed : Fin (2 ^ (W - 1)),
        ((lookupChainedTable (buildChainedTable W M seed entries) seed p).2 : ℝ)) /
      ((2 ^ (W - 1) : ℕ) : ℝ) ≤ 4 := by
  have hden_pos : (0 : ℝ) < ((2 ^ (W - 1) : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  let ind (seed : Fin (2 ^ (W - 1))) (e : KeyRun) : ℝ :=
    if h : e.key < 2 ^ W then
      if multiplyShift W M seed ⟨e.key, h⟩ = multiplyShift W M seed ⟨p, hp⟩ then 1 else 0
    else 0
  have hcost_eq : ∀ seed : Fin (2 ^ (W - 1)),
      ((lookupChainedTable (buildChainedTable W M seed entries) seed p).2 : ℝ) =
        1 + (entries.map (ind seed)).sum := by
    intro seed
    rw [(lookupChainedTable_spec hM seed entries hbound hnodup hp).2]
    push_cast
    congr 1
    have hfilt_sum : ∀ es : List KeyRun,
        ((es.filter fun e =>
          if h : e.key < 2 ^ W then
            multiplyShift W M seed ⟨e.key, h⟩ == multiplyShift W M seed ⟨p, hp⟩
          else false).length : ℝ) = (es.map (ind seed)).sum := by
      intro es
      induction es with
      | nil => simp
      | cons e es ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases he : e.key < 2 ^ W
        · by_cases heq : multiplyShift W M seed ⟨e.key, he⟩ = multiplyShift W M seed ⟨p, hp⟩
          · have hcond : (if h : e.key < 2 ^ W then
                multiplyShift W M seed ⟨e.key, h⟩ == multiplyShift W M seed ⟨p, hp⟩
              else false) = true := by simp [he, heq]
            have hind : ind seed e = 1 := by simp [ind, he, heq]
            rw [hcond, hind]; simp [ih, add_comm]
          · have hcond : (if h : e.key < 2 ^ W then
                multiplyShift W M seed ⟨e.key, h⟩ == multiplyShift W M seed ⟨p, hp⟩
              else false) = false := by simp [he, heq]
            have hind : ind seed e = 0 := by simp [ind, he, heq]
            rw [hcond, hind]; simp [ih]
        · have hcond : (if h : e.key < 2 ^ W then
              multiplyShift W M seed ⟨e.key, h⟩ == multiplyShift W M seed ⟨p, hp⟩
            else false) = false := by simp [he]
          have hind : ind seed e = 0 := by simp [ind, he]
          rw [hcond, hind]; simp [ih]
    exact hfilt_sum entries
  simp_rw [hcost_eq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have hswap : ∀ (es : List KeyRun),
      ∑ seed : Fin (2 ^ (W - 1)), (es.map (ind seed)).sum =
        (es.map fun e => ∑ seed : Fin (2 ^ (W - 1)), ind seed e).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  rw [hswap]
  have hterm_le : ∀ e ∈ entries,
      (∑ seed : Fin (2 ^ (W - 1)), ind seed e) ≤
        if e.key = p then ((2 ^ (W - 1) : ℕ) : ℝ) else ((2 ^ (W - M) : ℕ) : ℝ) := by
    intro e he
    have he_lt : e.key < 2 ^ W := hbound e he
    simp only [ind, he_lt, ↓reduceDIte]
    split_ifs with hpeq
    · calc
        (∑ seed : Fin (2 ^ (W - 1)),
            if multiplyShift W M seed ⟨e.key, he_lt⟩ = multiplyShift W M seed ⟨p, hp⟩
            then (1 : ℝ) else 0)
            ≤ ∑ _seed : Fin (2 ^ (W - 1)), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = ((2 ^ (W - 1) : ℕ) : ℝ) := by simp
    · have hne : (⟨e.key, he_lt⟩ : Fin (2 ^ W)) ≠ ⟨p, hp⟩ := fun hf =>
        hpeq (congrArg Fin.val hf)
      have hcoll := card_filter_multiplyShift_eq_le (w := W) (M := M) (by omega) hM hne
      have hsum_eq : (∑ seed : Fin (2 ^ (W - 1)),
          if multiplyShift W M seed ⟨e.key, he_lt⟩ = multiplyShift W M seed ⟨p, hp⟩
          then (1 : ℝ) else 0) =
          (((Finset.univ.filter fun seed : Fin (2 ^ (W - 1)) =>
              multiplyShift W M seed ⟨e.key, he_lt⟩ = multiplyShift W M seed ⟨p, hp⟩).card : ℕ) :
            ℝ) := by
        rw [Finset.card_filter]; push_cast; rfl
      rw [hsum_eq]
      exact_mod_cast hcoll
  have hsum_entries : (entries.map fun e => ∑ seed : Fin (2 ^ (W - 1)), ind seed e).sum ≤
      ((2 ^ (W - 1) : ℕ) : ℝ) + (entries.length : ℝ) * ((2 ^ (W - M) : ℕ) : ℝ) := by
    have hmono : ∀ (es : List KeyRun) (f g : KeyRun → ℝ),
        (∀ e ∈ es, f e ≤ g e) → (es.map f).sum ≤ (es.map g).sum := by
      intro es f g hfg
      induction es with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hfg a List.mem_cons_self, ih fun x hx => hfg x (List.mem_cons_of_mem _ hx)]
    have hnodup_bound : ∀ (es : List KeyRun), (es.map KeyRun.key).Nodup →
        (es.map fun e =>
          if e.key = p then ((2 ^ (W - 1) : ℕ) : ℝ) else ((2 ^ (W - M) : ℕ) : ℝ)).sum ≤
        (if p ∈ es.map KeyRun.key then ((2 ^ (W - 1) : ℕ) : ℝ) else 0) +
          (es.length : ℝ) * ((2 ^ (W - M) : ℕ) : ℝ) := by
      intro es
      induction es with
      | nil => simp
      | cons a as ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons] at hnd
        have ih' := ih hnd.2
        simp only [List.map_cons, List.sum_cons, List.mem_cons, List.length_cons]
        push_cast at ih' ⊢
        by_cases hap : a.key = p
        · have hp_not : p ∉ as.map KeyRun.key := hap ▸ hnd.1
          simp only [hap, true_or, ↓reduceIte]
          simp only [hp_not, ↓reduceIte] at ih'
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (W - M) := by positivity
          nlinarith
        · have hpa : p ≠ a.key := Ne.symm hap
          have hiff : (p = a.key ∨ p ∈ as.map KeyRun.key) ↔ p ∈ as.map KeyRun.key := by
            simp [hpa]
          simp only [hap, ↓reduceIte, hiff]
          nlinarith
    have h1 := hmono entries _ _ hterm_le
    have h2 := hnodup_bound entries hnodup
    have h3 : (if p ∈ entries.map KeyRun.key then ((2 ^ (W - 1) : ℕ) : ℝ) else 0) ≤
        ((2 ^ (W - 1) : ℕ) : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    linarith
  have hprod_le : (entries.length : ℝ) * ((2 ^ (W - M) : ℕ) : ℝ) ≤
      2 * ((2 ^ (W - 1) : ℕ) : ℝ) := by
    have hlenR : (entries.length : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast hcard
    have hpow_eq : ((2 ^ M : ℕ) : ℝ) * ((2 ^ (W - M) : ℕ) : ℝ) =
        2 * ((2 ^ (W - 1) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add, show M + (W - M) = (W - 1) + 1 by omega, pow_succ']
    calc
      (entries.length : ℝ) * ((2 ^ (W - M) : ℕ) : ℝ)
          ≤ ((2 ^ M : ℕ) : ℝ) * ((2 ^ (W - M) : ℕ) : ℝ) := by gcongr
      _ = 2 * ((2 ^ (W - 1) : ℕ) : ℝ) := hpow_eq
  linarith

/-- Shared structural invariants of `runs`, `reps`, and `tableLogSize` inside `buildYFastTrie`. -/
private theorem trie_struct_invariants {W : ℕ} (hW : 1 ≤ W) (sorted : Array (ℕ × ℕ))
    (hsorted : sorted.toList.Pairwise fun a b => a.1 ≤ b.1)
    (hbound : ∀ i (hi : i < sorted.size), (sorted[i]'hi).1 < 2 ^ W) :
    let runs := dedupSortedKeys sorted
    let reps := extractChunkReps runs W
    (∀ i j, (hij : i < j) → (hj : j < runs.size) →
      (runs[i]'(by omega)).key < (runs[j]'hj).key) ∧
    (∀ i (hi : i < runs.size), (runs[i]'hi).key < 2 ^ W) ∧
    (∀ c (hc : c < reps.size), ∃ hcW : c * W < runs.size, reps[c]'hc = (runs[c * W]'hcW).key) ∧
    (∀ c₁ c₂, (h12 : c₁ < c₂) → (hc₂ : c₂ < reps.size) →
      reps[c₁]'(by omega) < reps[c₂]'hc₂) ∧
    reps.toList.Pairwise (· ≤ ·) ∧
    (∀ c (hc : c < reps.size), reps[c]'hc < 2 ^ W) ∧
    Nat.clog 2 (max 1 reps.size) ≤ W := by
  set runs := dedupSortedKeys sorted
  set reps := extractChunkReps runs W
  have hgs := groupByKey_spec Prod.fst sorted.toList hsorted 0
  have hruns_toList : runs.toList = groupByKey Prod.fst 0 sorted.toList := by
    simp [runs, dedupSortedKeys]
  have hruns_strict : ∀ i j, (hij : i < j) → (hj : j < runs.size) →
      (runs[i]'(by omega)).key < (runs[j]'hj).key := by
    intro i j hij hj
    have hpw := List.pairwise_iff_getElem.mp (hruns_toList ▸ hgs.1)
    exact hpw i j (by simpa using (by omega : i < runs.size)) (by simpa using hj) hij
  have hruns_bound : ∀ i (hi : i < runs.size), (runs[i]'hi).key < 2 ^ W := by
    intro i hi
    have hmem : runs[i] ∈ groupByKey Prod.fst 0 sorted.toList := by
      rw [← hruns_toList]; exact Array.getElem_mem_toList hi
    have hb := hgs.2.2.2.1 runs[i] hmem
    have hlo_lt : runs[i].loIdx < sorted.size := by simp at hb; omega
    have hkey := (hgs.2.2.2.2.2.2.2.1 runs[i] hmem runs[i].loIdx (by simpa using hlo_lt)).mpr
      ⟨by omega, by omega⟩
    have hget : (sorted.toList[runs[i].loIdx]'(by simpa using hlo_lt)).1 =
        (sorted[runs[i].loIdx]'hlo_lt).1 := rfl
    rw [← hkey, hget]
    exact hbound _ hlo_lt
  have hW_ne : W ≠ 0 := by omega
  have hreps_size : reps.size = (runs.size + W - 1) / W := by
    simp only [reps, extractChunkReps, hW_ne, ↓reduceIte, Array.size_ofFn]
  have hreps_get : ∀ c (hc : c < reps.size),
      ∃ hcW : c * W < runs.size, reps[c]'hc = (runs[c * W]'hcW).key := by
    intro c hc
    have hlt : c * W < runs.size := by
      rw [hreps_size] at hc
      have h1 : (c + 1) * W ≤ runs.size + W - 1 :=
        (Nat.mul_le_mul_right W (Nat.succ_le_of_lt hc)).trans (Nat.div_mul_le_self _ _)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    refine ⟨hlt, ?_⟩
    simp only [reps, extractChunkReps, hW_ne, ↓reduceIte, Array.getElem_ofFn, hlt, ↓reduceDIte]
  have hreps_strict : ∀ c₁ c₂, (h12 : c₁ < c₂) → (hc₂ : c₂ < reps.size) →
      reps[c₁]'(by omega) < reps[c₂]'hc₂ := by
    intro c₁ c₂ h12 hc₂
    obtain ⟨h1, heq1⟩ := hreps_get c₁ (by omega)
    obtain ⟨h2, heq2⟩ := hreps_get c₂ hc₂
    rw [heq1, heq2]
    exact hruns_strict (c₁ * W) (c₂ * W) (Nat.mul_lt_mul_of_pos_right h12 (by omega)) h2
  have hreps_pw : reps.toList.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ hj hlt
    exact le_of_lt (hreps_strict i j hlt (by simpa using hj))
  have hreps_bound : ∀ c (hc : c < reps.size), reps[c]'hc < 2 ^ W := by
    intro c hc
    obtain ⟨h1, heq1⟩ := hreps_get c hc
    rw [heq1]; exact hruns_bound _ h1
  have hreps_card : reps.size ≤ 2 ^ W := by
    have hinj : Function.Injective (fun c : Fin reps.size =>
        (⟨reps[c.val], hreps_bound c.val c.isLt⟩ : Fin (2 ^ W))) := by
      intro c₁ c₂ hEq
      have hval : reps[c₁.val] = reps[c₂.val] := congrArg Fin.val hEq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact (hreps_strict _ _ h c₂.isLt).ne hval
      · exact (hreps_strict _ _ h c₁.isLt).ne hval.symm
    simpa using Fintype.card_le_of_injective _ hinj
  have hM_le : Nat.clog 2 (max 1 reps.size) ≤ W :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (max_le Nat.one_le_two_pow hreps_card)
  exact ⟨hruns_strict, hruns_bound, hreps_get, hreps_strict, hreps_pw, hreps_bound, hM_le⟩

/-- Deterministic exactness of `yFastQuerySplit`: for EVERY seed `seed`, any sorted `(key, pos)`
array with keys `< 2^W` (`1 ≤ W`), and any query `q`, `yFastQuerySplit` returns the exact split
rank `IsSplitRank sorted q r_split`. -/
theorem yFastQuerySplit_spec {W : ℕ} (hW : 1 ≤ W) (sorted : Array (ℕ × ℕ))
    (hsorted : sorted.toList.Pairwise fun a b => a.1 ≤ b.1)
    (hbound : ∀ i (hi : i < sorted.size), (sorted[i]'hi).1 < 2 ^ W)
    (seed : Fin (2 ^ (W - 1))) (q : ℕ) :
    IsSplitRank sorted q (yFastQuerySplit (buildYFastTrie W sorted seed) seed q).1 := by
  set trie := buildYFastTrie W sorted seed
  set runs := dedupSortedKeys sorted
  set reps := extractChunkReps runs W
  set M := Nat.clog 2 (max 1 reps.size)
  have hB_eq : trie.chunkSize = W := by simp [trie, buildYFastTrie, Nat.max_eq_right hW]
  have hgs := groupByKey_spec Prod.fst sorted.toList hsorted 0
  have hruns_toList : runs.toList = groupByKey Prod.fst 0 sorted.toList := by
    simp [runs, dedupSortedKeys]
  have ⟨hruns_strict, _, hreps_get, hreps_strict, hreps_pw, hreps_bound, hM_le⟩ :=
    trie_struct_invariants hW sorted hsorted hbound
  have hW_ne : W ≠ 0 := by omega
  have hreps_size : reps.size = (runs.size + W - 1) / W := by
    simp only [reps, extractChunkReps, hW_ne, ↓reduceIte, Array.size_ofFn]
  dsimp only [yFastQuerySplit]
  by_cases hruns0 : trie.runs.size = 0
  · simp only [hruns0, ↓reduceIte]
    have hnil : groupByKey Prod.fst 0 sorted.toList = [] := by
      have : runs.size = 0 := hruns0
      have : runs.toList.length = 0 := by simpa using this
      rw [hruns_toList, List.length_eq_zero_iff] at this
      exact this
    have hsnil : sorted.toList = [] := hgs.2.2.1.mp hnil
    have hs0 : sorted.size = 0 := by simpa using congrArg List.length hsnil
    exact isSplitRank_intro (by omega) (fun _ _ hj => by omega) (fun _ hj => by omega)
  · simp only [hruns0, ↓reduceIte]
    have hruns_pos : 0 < runs.size := by
      have hsz : trie.runs.size = runs.size := rfl
      omega
    by_cases hq_ge : q ≥ 2 ^ W
    · simp only [hq_ge, ↓reduceIte]
      have hsorted_eq : trie.sorted.size = sorted.size := rfl
      rw [hsorted_eq]
      exact isSplitRank_intro le_rfl (fun j hj _ => lt_of_lt_of_le (hbound j hj) hq_ge)
        (fun _ hj hge => by omega)
    · simp only [hq_ge, ↓reduceIte]
      have hq_lt : q < 2 ^ W := by omega
      have hreps_pos : 0 < reps.size := by
        rw [hreps_size]; exact Nat.div_pos (by omega) (by omega)
      -- Level-`ℓ` lookup exactness.
      have hlevel_spec : ∀ ℓ (hℓ : ℓ ≤ W),
          let entries := buildLevelEntries W ℓ reps
          let hsp := groupByKey_spec (fun k => k >>> (W - ℓ)) reps.toList
            (hreps_pw.imp fun h => Nat.shiftRight_le_shiftRight h (W - ℓ)) 0
          (∀ e, (lookupChainedTable (trie.levels[ℓ]'(by
              simp [trie, buildYFastTrie]; omega)) seed (q >>> (W - ℓ))).1 = some e ↔
            e ∈ entries ∧ e.key = q >>> (W - ℓ)) := by
        intro ℓ hℓ entries hsp e
        have hnd : (entries.map KeyRun.key).Nodup :=
          List.Pairwise.nodup (List.pairwise_map.mpr hsp.1)
        have hbd : ∀ x ∈ entries, x.key < 2 ^ W := by
          intro x hx
          have hb := hsp.2.2.2.1 x hx
          have hlo : x.loIdx < reps.size := by simp at hb; omega
          have hkey := (hsp.2.2.2.2.2.2.2.1 x hx x.loIdx (by simpa using hlo)).mpr
            ⟨by omega, by omega⟩
          rw [← hkey, Nat.shiftRight_eq_div_pow]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (hreps_bound x.loIdx hlo)
        have hqsh : q >>> (W - ℓ) < 2 ^ W := by
          rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt
        have htbl_eq : trie.levels[ℓ]'(by simp [trie, buildYFastTrie]; omega) =
            buildChainedTable W M seed entries := by
          simp [trie, buildYFastTrie, Nat.max_eq_right hW, reps, M, runs, entries]
        rw [htbl_eq]
        exact (lookupChainedTable_spec hM_le seed entries hbd hnd hqsh).1 e
      -- Level 0 lookup succeeds.
      have h0_lt : 0 < trie.levels.size := by simp [trie, buildYFastTrie]
      have hqW0 : q >>> W = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hq_lt
      have h0_res : ∃ e0,
          (lookupChainedTable (trie.levels[0]'h0_lt) seed 0).1 = some e0 ∧
          e0 ∈ buildLevelEntries W 0 reps ∧ e0.key = q >>> (W - 0) := by
        have hsp0 := groupByKey_spec (fun k => k >>> (W - 0)) reps.toList
          (hreps_pw.imp fun h => Nat.shiftRight_le_shiftRight h (W - 0)) 0
        obtain ⟨e0, he0_mem, he0_key⟩ := hsp0.2.2.2.2.2.2.2.2 0 (by simpa using hreps_pos)
        have hr0 : reps[0]'hreps_pos >>> (W - 0) = 0 := by
          rw [Nat.sub_zero, Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (hreps_bound 0 hreps_pos)
        have he0_0 : e0.key = 0 := by
          have hget : reps.toList[0]'(by simpa using hreps_pos) = reps[0]'hreps_pos := rfl
          rw [hget, hr0] at he0_key
          exact he0_key
        refine ⟨e0, ?_, he0_mem, by simp [he0_0, hqW0]⟩
        have hlk := (hlevel_spec 0 (Nat.zero_le W) e0).mpr ⟨he0_mem, by simp [he0_0, hqW0]⟩
        simpa [hqW0] using hlk
      -- Binary search on levels `[0, W + 1)`.
      have hx_inv : ∀ fuel lo hi best cost,
          lo < hi → hi ≤ W + 1 → hi - lo ≤ 2 ^ fuel →
          (∃ e, best = some e ∧ e ∈ buildLevelEntries W lo reps ∧ e.key = q >>> (W - lo)) →
          (hi ≤ W → ∀ c (hc : c < reps.size), reps[c] >>> (W - hi) ≠ q >>> (W - hi)) →
          let res := xFastLevelSearchAux trie seed q fuel lo hi best cost
          res.1 ≤ W ∧
            (∃ e, res.2.1 = some e ∧ e ∈ buildLevelEntries W res.1 reps ∧
              e.key = q >>> (W - res.1)) ∧
            (res.1 < W → ∀ c (hc : c < reps.size),
              reps[c] >>> (W - (res.1 + 1)) ≠ q >>> (W - (res.1 + 1))) := by
        intro fuel
        induction fuel with
        | zero =>
          intro lo hi best cost hlt hhi hdiff hbest hmiss
          have hhi_eq : hi = lo + 1 := by simp at hdiff; omega
          subst hhi_eq
          dsimp only [xFastLevelSearchAux]
          exact ⟨by omega, hbest, fun hltW => hmiss (by omega)⟩
        | succ fuel ih =>
          intro lo hi best cost hlt hhi hdiff hbest hmiss
          simp only [xFastLevelSearchAux]
          split_ifs with hgap hmid
          · set mid := (lo + hi) / 2
            have hmid_le : mid ≤ W := by omega
            set pair := lookupChainedTable (trie.levels[mid]'hmid) seed (q >>> (W - mid))
            cases hres : pair.1 with
            | some em =>
              have hem := (hlevel_spec mid hmid_le em).mp hres
              exact ih mid hi (some em) (cost + pair.2) (by omega) hhi
                (by rw [pow_succ] at hdiff; omega) ⟨em, rfl, hem.1, hem.2⟩ hmiss
            | none =>
              have hmiss_mid : ∀ c (hc : c < reps.size),
                  reps[c] >>> (W - mid) ≠ q >>> (W - mid) := by
                intro c hc hceq
                have hspm := groupByKey_spec (fun k => k >>> (W - mid)) reps.toList
                  (hreps_pw.imp fun h => Nat.shiftRight_le_shiftRight h (W - mid)) 0
                obtain ⟨em, hem_mem, hem_key⟩ := hspm.2.2.2.2.2.2.2.2 c (by simpa using hc)
                have hsome := (hlevel_spec mid hmid_le em).mpr
                  ⟨hem_mem, hem_key.trans hceq⟩
                change pair.1 = some em at hsome
                rw [hres] at hsome; simp at hsome
              exact ih lo mid best (cost + pair.2) (by omega) (by omega)
                (by rw [pow_succ] at hdiff; omega) hbest (fun _ => hmiss_mid)
          · exfalso
            have : (lo + hi) / 2 < trie.levels.size := by simp [trie, buildYFastTrie]; omega
            exact hmid this
          · have hhi_eq : hi = lo + 1 := by omega
            subst hhi_eq
            exact ⟨by omega, hbest, fun hltW => hmiss (by omega)⟩
      obtain ⟨e0, he0_eq, he0_mem, he0_key⟩ := h0_res
      simp only [h0_lt, ↓reduceDIte]
      set resX := xFastLevelSearchAux trie seed q (Nat.clog 2 (W + 1)) 0 (W + 1)
        (lookupChainedTable (trie.levels[0]'h0_lt) seed 0).1
        (lookupChainedTable (trie.levels[0]'h0_lt) seed 0).2
      have hsearch := hx_inv (Nat.clog 2 (W + 1)) 0 (W + 1)
        (lookupChainedTable (trie.levels[0]'h0_lt) seed 0).1
        (lookupChainedTable (trie.levels[0]'h0_lt) seed 0).2
        (by omega) le_rfl (by rw [Nat.sub_zero]; exact Nat.le_pow_clog (by norm_num) _)
        ⟨e0, he0_eq, he0_mem, he0_key⟩ (fun h => by omega)
      obtain ⟨hℓ_le, ⟨e, he_eq, he_mem, he_key⟩, hmiss⟩ := hsearch
      set ℓ := resX.1
      have hspℓ := groupByKey_spec (fun k => k >>> (W - ℓ)) reps.toList
        (hreps_pw.imp fun h => Nat.shiftRight_le_shiftRight h (W - ℓ)) 0
      have he_bds := hspℓ.2.2.2.1 e he_mem
      have he_int : ∀ c (hc : c < reps.size),
          reps[c] >>> (W - ℓ) = e.key ↔ e.loIdx ≤ c ∧ c ≤ e.hiIdx := by
        intro c hc
        have h0 := hspℓ.2.2.2.2.2.2.2.1 e he_mem c (by simpa using hc)
        have hget : reps.toList[c]'(by simpa using hc) = reps[c]'hc := rfl
        simpa only [Nat.zero_add, hget] using h0
      -- Show `targetChunk` brackets the split position in `runs`.
      set targetChunk :=
        if ℓ = W then e.loIdx
        else if q.testBit (W - 1 - ℓ) then e.hiIdx
        else if e.loIdx = 0 then 0 else e.loIdx - 1
      have hchunk_bracket :
          (∀ j (hj : j < min (targetChunk * W) runs.size), (runs[j]'(by omega)).key < q) ∧
          (∀ j (hj : j < runs.size), min ((targetChunk + 1) * W) runs.size ≤ j →
            q ≤ (runs[j]'hj).key) := by
        by_cases hℓW : ℓ = W
        · have htc : targetChunk = e.loIdx := by simp [targetChunk, hℓW]
          have hlo_lt : e.loIdx < reps.size := by simp at he_bds; omega
          have hrep_eq : reps[e.loIdx]'hlo_lt = q := by
            have := (he_int e.loIdx hlo_lt).mpr ⟨le_rfl, he_bds.2.1⟩
            rw [he_key, hℓW, Nat.sub_self, Nat.shiftRight_zero, Nat.shiftRight_zero] at this
            exact this
          obtain ⟨hminW, hrep_run⟩ := hreps_get e.loIdx hlo_lt
          refine ⟨fun j hj => ?_, fun j hj hge => ?_⟩
          · rw [htc] at hj
            have := hruns_strict j (e.loIdx * W) (by omega) hminW
            rw [← hrep_run, hrep_eq] at this; exact this
          · rw [htc] at hge
            have h1 : (e.loIdx + 1) * W ≤ j := by omega
            have hgt : e.loIdx * W < j := by rw [Nat.add_mul, Nat.one_mul] at h1; omega
            have := hruns_strict (e.loIdx * W) j hgt hj
            rw [← hrep_run, hrep_eq] at this; exact le_of_lt this
        · have hℓ_lt : ℓ < W := by omega
          set bitPos := W - 1 - ℓ
          have hbit_succ : bitPos + 1 = W - ℓ := by omega
          have hbit_eq : W - (ℓ + 1) = bitPos := by omega
          have hdiv : ∀ a b, a >>> (bitPos + 1) = b >>> (bitPos + 1) →
              a.testBit bitPos = false → b.testBit bitPos = true → a < b := by
            intro a b hp ha hb
            have hne : a >>> bitPos ≠ b >>> bitPos := by
              intro hEq
              have := congrArg (fun n => n.testBit 0) hEq
              simp [ha, hb] at this
            rw [Nat.lt_iff_shiftRight_lt_of_ne hne]
            have hdecomp : ∀ x, x >>> bitPos = 2 * (x >>> (bitPos + 1)) +
                (x.testBit bitPos).toNat := by
              intro x
              have h1 := (Nat.div_add_mod (x >>> bitPos) 2).symm
              have hdiv2 : (x >>> bitPos) / 2 = x >>> (bitPos + 1) := by
                rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
                  pow_succ]
              have hmod2 : (x >>> bitPos) % 2 = (x.testBit bitPos).toNat := by
                have hb0 : (x >>> bitPos).testBit 0 = x.testBit bitPos := by simp
                rw [← hb0, Nat.testBit_zero]
                rcases Nat.mod_two_eq_zero_or_one (x >>> bitPos) with h0 | h1
                · simp [h0]
                · simp [h1]
              rw [hdiv2, hmod2] at h1
              exact h1
            rw [hdecomp a, hdecomp b, hp, ha, hb]
            simp only [Bool.toNat_false, Bool.toNat_true]
            omega
          have hq_vs_e : ∀ c (hc : c < reps.size), e.loIdx ≤ c → c ≤ e.hiIdx →
              (q.testBit bitPos = true → reps[c] < q) ∧
              (q.testBit bitPos = false → q < reps[c]) := by
            intro c hc hc1 hc2
            have hpref_c : reps[c] >>> (bitPos + 1) = q >>> (bitPos + 1) := by
              rw [hbit_succ, (he_int c hc).mpr ⟨hc1, hc2⟩, he_key]
            have hne_c : reps[c] >>> bitPos ≠ q >>> bitPos := by
              rw [← hbit_eq]; exact hmiss hℓ_lt c hc
            have hbit_diff : (reps[c]).testBit bitPos ≠ q.testBit bitPos := by
              intro hsame
              apply hne_c
              apply Nat.eq_of_testBit_eq
              intro t
              rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
              cases t with
              | zero => simpa using hsame
              | succ t' =>
                have := congrArg (fun n => n.testBit t') hpref_c
                simpa [Nat.testBit_shiftRight, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  using this
            refine ⟨fun hqt => ?_, fun hqf => ?_⟩
            · have hrf : (reps[c]).testBit bitPos = false := by
                cases h : (reps[c]).testBit bitPos
                · rfl
                · exact absurd (h.trans hqt.symm) hbit_diff
              exact hdiv reps[c] q hpref_c hrf hqt
            · have hrt : (reps[c]).testBit bitPos = true := by
                cases h : (reps[c]).testBit bitPos
                · exact absurd (h.trans hqf.symm) hbit_diff
                · rfl
              exact hdiv q reps[c] hpref_c.symm hqf hrt
          have hlo_lt : e.loIdx < reps.size := by simp at he_bds; omega
          have hhi_lt : e.hiIdx < reps.size := by simp at he_bds; omega
          have hbefore : ∀ c (hc : c < e.loIdx), reps[c]'(by omega) < q := by
            intro c hc
            have hc_lt : c < reps.size := by omega
            have hlt_rep := hreps_strict c e.loIdx hc hlo_lt
            have hne_pref : reps[c] >>> (W - ℓ) ≠ q >>> (W - ℓ) := fun hEq => by
              have := (he_int c hc_lt).mp (hEq.trans he_key.symm); omega
            have hle_pref : reps[c] >>> (W - ℓ) ≤ q >>> (W - ℓ) := by
              have h1 := Nat.shiftRight_le_shiftRight hlt_rep.le (W - ℓ)
              have h2 := (he_int e.loIdx hlo_lt).mpr ⟨le_rfl, he_bds.2.1⟩
              rwa [h2, he_key] at h1
            exact (Nat.lt_iff_shiftRight_lt_of_ne hne_pref).mpr (lt_of_le_of_ne hle_pref hne_pref)
          have hafter : ∀ c (hc : c < reps.size), e.hiIdx < c → q < reps[c] := by
            intro c hc hgt
            have hlt_rep := hreps_strict e.hiIdx c hgt hc
            have hne_pref : q >>> (W - ℓ) ≠ reps[c] >>> (W - ℓ) := fun hEq => by
              have := (he_int c hc).mp (hEq.symm.trans he_key.symm); omega
            have hle_pref : q >>> (W - ℓ) ≤ reps[c] >>> (W - ℓ) := by
              have h1 := Nat.shiftRight_le_shiftRight hlt_rep.le (W - ℓ)
              have h2 := (he_int e.hiIdx hhi_lt).mpr ⟨he_bds.2.1, le_rfl⟩
              rwa [h2, he_key] at h1
            exact (Nat.lt_iff_shiftRight_lt_of_ne hne_pref).mpr (lt_of_le_of_ne hle_pref hne_pref)
          by_cases hqt : q.testBit bitPos = true
          · have htc : targetChunk = e.hiIdx := by simp [targetChunk, hℓW, bitPos, hqt]
            obtain ⟨hmaxW, hrep_max⟩ := hreps_get e.hiIdx hhi_lt
            have hrep_lt : (runs[e.hiIdx * W]'hmaxW).key < q := by
              rw [← hrep_max]; exact (hq_vs_e e.hiIdx hhi_lt he_bds.2.1 le_rfl).1 hqt
            refine ⟨fun j hj => ?_, fun j hj hge => ?_⟩
            · rw [htc] at hj
              exact lt_trans (hruns_strict j (e.hiIdx * W) (by omega) hmaxW) hrep_lt
            · rw [htc] at hge
              have hge' : (e.hiIdx + 1) * W ≤ j := by omega
              have hc_next : e.hiIdx + 1 < reps.size := by
                rw [hreps_size]
                refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
                have hmul : (e.hiIdx + 1 + 1) * W = (e.hiIdx + 1) * W + W := by ring
                change (e.hiIdx + 1 + 1) * W ≤ runs.size + W - 1
                rw [hmul]; omega
              obtain ⟨hnextW, hrep_next⟩ := hreps_get (e.hiIdx + 1) hc_next
              have hq_lt_next : q < (runs[(e.hiIdx + 1) * W]'hnextW).key := by
                rw [← hrep_next]; exact hafter (e.hiIdx + 1) hc_next (Nat.lt_succ_self _)
              by_cases hje : j = (e.hiIdx + 1) * W
              · subst hje; exact le_of_lt hq_lt_next
              · exact le_of_lt (lt_trans hq_lt_next
                  (hruns_strict ((e.hiIdx + 1) * W) j (by omega) hj))
          · have hqf : q.testBit bitPos = false := Bool.eq_false_iff.mpr hqt
            have htc : targetChunk = if e.loIdx = 0 then 0 else e.loIdx - 1 := by
              simp [targetChunk, hℓW, bitPos, hqf]
            obtain ⟨hminW, hrep_min⟩ := hreps_get e.loIdx hlo_lt
            have hq_lt_min : q < (runs[e.loIdx * W]'hminW).key := by
              rw [← hrep_min]; exact (hq_vs_e e.loIdx hlo_lt le_rfl he_bds.2.1).2 hqf
            by_cases hmin0 : e.loIdx = 0
            · have htc0 : targetChunk = 0 := by simp [htc, hmin0]
              refine ⟨fun j hj => by rw [htc0] at hj; omega, fun j hj _ => ?_⟩
              have hq_lt0 : q < (runs[0]'hruns_pos).key := by simpa [hmin0] using hq_lt_min
              by_cases hj0 : j = 0
              · subst hj0; exact le_of_lt hq_lt0
              · exact le_of_lt (lt_trans hq_lt0 (hruns_strict 0 j (by omega) hj))
            · have htc1 : targetChunk = e.loIdx - 1 := by simp [htc, hmin0]
              have hlo_sub : e.loIdx - 1 < reps.size := by omega
              obtain ⟨hprevW, hrep_prev⟩ := hreps_get (e.loIdx - 1) hlo_sub
              have hprev_lt : (runs[(e.loIdx - 1) * W]'hprevW).key < q := by
                rw [← hrep_prev]; exact hbefore (e.loIdx - 1) (by omega)
              refine ⟨fun j hj => ?_, fun j hj hge => ?_⟩
              · rw [htc1] at hj
                exact lt_trans (hruns_strict j ((e.loIdx - 1) * W) (by omega) hprevW) hprev_lt
              · rw [htc1, show e.loIdx - 1 + 1 = e.loIdx by omega] at hge
                have hge' : e.loIdx * W ≤ j := by omega
                by_cases hje : j = e.loIdx * W
                · subst hje; exact le_of_lt hq_lt_min
                · exact le_of_lt (lt_trans hq_lt_min
                    (hruns_strict (e.loIdx * W) j (by omega) hj))
      -- Local binary search on `[lo, hi)` inside `runs`.
      have hlb : ∀ fuel l h st, (hh : h ≤ runs.size) → l ≤ h → h - l < 2 ^ fuel →
          let r := runLowerBoundAux runs q fuel l h st
          l ≤ r.1 ∧ r.1 ≤ h ∧
            (∀ j (hj : j < runs.size), l ≤ j → j < r.1 → (runs[j]'hj).key < q) ∧
            (∀ j (hj : j < runs.size), r.1 ≤ j → j < h → q ≤ (runs[j]'hj).key) := by
        intro fuel
        induction fuel with
        | zero =>
          intro l h st _ hl hd
          have heq : l = h := by simp at hd; omega
          subst heq
          dsimp only [runLowerBoundAux]
          exact ⟨le_rfl, le_rfl, fun _ _ a b => by omega, fun _ _ a b => by omega⟩
        | succ fuel ih =>
          intro l h st hh hl hd
          simp only [runLowerBoundAux]
          split_ifs with hlt hmid hkey
          · set mid := (l + h) / 2
            have hr := ih (mid + 1) h (st + 1) hh (by omega) (by rw [pow_succ] at hd; omega)
            refine ⟨by omega, hr.2.1, fun j hj hj1 hj2 => ?_, hr.2.2.2⟩
            by_cases hjm : j ≤ mid
            · by_cases hje : j = mid
              · subst hje; exact hkey
              · exact lt_trans (hruns_strict j mid (by omega) hmid) hkey
            · exact hr.2.2.1 j hj (by omega) hj2
          · set mid := (l + h) / 2
            push Not at hkey
            have hr := ih l mid (st + 1) (by omega) (by omega) (by rw [pow_succ] at hd; omega)
            refine ⟨hr.1, by omega, hr.2.2.1, fun j hj hj1 hj2 => ?_⟩
            by_cases hjm : j < mid
            · exact hr.2.2.2 j hj hj1 hjm
            · by_cases hje : j = mid
              · subst hje; exact hkey
              · exact le_trans hkey (le_of_lt (hruns_strict mid j (by omega) hj))
          · omega
          · have heq : l = h := by omega
            subst heq
            exact ⟨le_rfl, le_rfl, fun _ _ a b => by omega, fun _ _ a b => by omega⟩
      set lo := min (targetChunk * W) runs.size
      set hi := min ((targetChunk + 1) * W) runs.size
      have hdiff_pow : hi - lo < 2 ^ Nat.clog 2 (W + 1) := by
        have h1 : (targetChunk + 1) * W = targetChunk * W + W := by ring
        have h2 : W + 1 ≤ 2 ^ Nat.clog 2 (W + 1) := Nat.le_pow_clog (by norm_num) (W + 1)
        omega
      have hlo_le_hi : lo ≤ hi := by
        have : targetChunk * W ≤ (targetChunk + 1) * W := Nat.mul_le_mul_right W (by omega)
        omega
      have hres_lb := hlb (Nat.clog 2 (W + 1)) lo hi 0 (min_le_right _ _) hlo_le_hi hdiff_pow
      set runIdx := (runLowerBoundAux runs q (Nat.clog 2 (W + 1)) lo hi 0).1
      have hrun_lt : ∀ i (hi' : i < runIdx), (runs[i]'(by omega)).key < q := fun i hi' =>
        if hil : i < lo then hchunk_bracket.1 i hil else hres_lb.2.2.1 i (by omega) (by omega) hi'
      have hrun_ge : ∀ i (hi' : i < runs.size), runIdx ≤ i → q ≤ (runs[i]'hi').key :=
        fun i hi' hge =>
          if hih : i < hi then hres_lb.2.2.2 i hi' hge hih else hchunk_bracket.2 i hi' (by omega)
      -- Convert `runs` intervals back to `sorted`.
      have hruns_mem : ∀ i (hi' : i < runs.size), runs[i] ∈ groupByKey Prod.fst 0 sorted.toList :=
        fun i hi' => by rw [← hruns_toList]; exact Array.getElem_mem_toList hi'
      have hruns_order : ∀ i₁ i₂, (hlt : i₁ < i₂) → (hi₂ : i₂ < runs.size) →
          (runs[i₁]'(by omega)).hiIdx < (runs[i₂]'hi₂).loIdx := by
        intro i₁ i₂ hlt hi₂
        induction i₂ with
        | zero => omega
        | succ i₂ ih =>
          have hi2' : i₂ < runs.size := by omega
          have hi2l : i₂ < (groupByKey Prod.fst 0 sorted.toList).length := by
            rw [← hruns_toList]; simpa using hi2'
          have hi2sl : i₂ + 1 < (groupByKey Prod.fst 0 sorted.toList).length := by
            rw [← hruns_toList]; simpa using hi₂
          have hadj := hgs.2.2.2.2.2.2.1 i₂ hi2sl
          have hget1 : (groupByKey Prod.fst 0 sorted.toList)[i₂]'hi2l = runs[i₂]'hi2' := by
            simp [← hruns_toList]
          have hget2 : (groupByKey Prod.fst 0 sorted.toList)[i₂ + 1]'hi2sl = runs[i₂ + 1]'hi₂ := by
            simp [← hruns_toList]
          have hadj' : (runs[i₂]'hi2').hiIdx + 1 = (runs[i₂ + 1]'hi₂).loIdx := by
            rw [← hget1, ← hget2]; exact hadj
          by_cases heq : i₁ = i₂
          · subst heq; omega
          · have h1 := ih (by omega) hi2'
            have h2 := (hgs.2.2.2.1 _ (hruns_mem i₂ hi2')).2.1
            omega
      have hcover_sorted : ∀ j (hj : j < sorted.size),
          ∃ (i : ℕ) (hi' : i < runs.size), runs[i].loIdx ≤ j ∧ j ≤ runs[i].hiIdx := by
        intro j hj
        obtain ⟨r, hr_mem, hr_key⟩ := hgs.2.2.2.2.2.2.2.2 j (by simpa using hj)
        have hmem_arr : r ∈ runs.toList := by rwa [hruns_toList]
        obtain ⟨i, hi', hri⟩ := List.getElem_of_mem hmem_arr
        have hi_sz : i < runs.size := by simpa using hi'
        have hri' : runs[i]'hi_sz = r := hri
        have hint := (hgs.2.2.2.2.2.2.2.1 r hr_mem j (by simpa using hj)).mp hr_key.symm
        exact ⟨i, hi_sz, by rw [hri']; omega, by rw [hri']; omega⟩
      have hres_tc : (match resX.2.1 with
          | none => 0
          | some e =>
            if resX.1 = W then e.loIdx
            else if q.testBit (W - 1 - resX.1) then e.hiIdx
            else if e.loIdx = 0 then 0 else e.loIdx - 1) = targetChunk := by
        rw [he_eq]
      have hruns_eq : trie.runs = runs := rfl
      have hsorted_eq : trie.sorted = sorted := rfl
      dsimp only [resX] at hres_tc
      simp only [hruns_eq, hsorted_eq, hB_eq, hres_tc]
      change IsSplitRank sorted q (if hidx : runIdx < runs.size then runs[runIdx].loIdx
        else sorted.size)
      split_ifs with hidx
      · have hbd_r := hgs.2.2.2.1 runs[runIdx] (hruns_mem runIdx hidx)
        have hfi_le : runs[runIdx].loIdx ≤ sorted.size := by simp at hbd_r; omega
        refine isSplitRank_intro hfi_le (fun j hj hjlt => ?_) (fun j hj hge => ?_)
        · obtain ⟨i, hi', h1, h2⟩ := hcover_sorted j hj
          have hi_lt : i < runIdx := by
            by_contra hge_i; push Not at hge_i
            by_cases heq_i : i = runIdx
            · subst heq_i; omega
            · have := hruns_order runIdx i (by omega) hi'; omega
          have hkey := (hgs.2.2.2.2.2.2.2.1 runs[i] (hruns_mem i hi') j (by simpa using hj)).mpr
            ⟨by omega, by omega⟩
          have hget : (sorted[j]'hj).1 = runs[i].key := hkey
          rw [hget]; exact hrun_lt i hi_lt
        · obtain ⟨i, hi', h1, h2⟩ := hcover_sorted j hj
          have hi_ge : runIdx ≤ i := by
            by_contra hlt_i; push Not at hlt_i
            have := hruns_order i runIdx hlt_i hidx; omega
          have hkey := (hgs.2.2.2.2.2.2.2.1 runs[i] (hruns_mem i hi') j (by simpa using hj)).mpr
            ⟨by omega, by omega⟩
          have hget : (sorted[j]'hj).1 = runs[i].key := hkey
          rw [hget]; exact hrun_ge i hi' hi_ge
      · have hrun_all : runIdx = runs.size := by omega
        refine isSplitRank_intro le_rfl (fun j hj _ => ?_) (fun _ hj hge => by omega)
        obtain ⟨i, hi', h1, h2⟩ := hcover_sorted j hj
        have hkey := (hgs.2.2.2.2.2.2.2.1 runs[i] (hruns_mem i hi') j (by simpa using hj)).mpr
          ⟨by omega, by omega⟩
        have hget : (sorted[j]'hj).1 = runs[i].key := hkey
        rw [hget]; exact hrun_lt i (by omega)

/-- Seed-independent level-probe sequence of the $x$-fast trie binary search. -/
private def traceXFastLevels (W : ℕ) (reps : Array ℕ) (q : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if (buildLevelEntries W mid reps).any (fun e => e.key == q >>> (W - mid)) then
        mid :: traceXFastLevels W reps q fuel mid hi
      else
        mid :: traceXFastLevels W reps q fuel lo mid
    else []

private theorem traceXFastLevels_len (W : ℕ) (reps : Array ℕ) (q : ℕ) :
    ∀ fuel lo hi, (traceXFastLevels W reps q fuel lo hi).length ≤ fuel
  | 0, _, _ => by simp [traceXFastLevels]
  | fuel + 1, lo, hi => by
    simp only [traceXFastLevels]
    split_ifs <;> simp [traceXFastLevels_len W reps q fuel]

private theorem traceXFastLevels_le (W : ℕ) (reps : Array ℕ) (q : ℕ) :
    ∀ fuel lo hi, hi ≤ W + 1 → ∀ ℓ ∈ traceXFastLevels W reps q fuel lo hi, ℓ ≤ W
  | 0, _, _, _, _, h => by simp [traceXFastLevels] at h
  | fuel + 1, lo, hi, hhi, ℓ, hℓ => by
    simp only [traceXFastLevels] at hℓ
    split_ifs at hℓ
    · rcases List.mem_cons.mp hℓ with rfl | h'
      · omega
      · exact traceXFastLevels_le W reps q fuel ((lo + hi) / 2) hi hhi ℓ h'
    · rcases List.mem_cons.mp hℓ with rfl | h'
      · omega
      · exact traceXFastLevels_le W reps q fuel lo ((lo + hi) / 2) (by omega) ℓ h'
    · simp at hℓ

/-- Expected query cost of `yFastQuerySplit` over a uniform random seed `seed : Fin (2 ^ (W - 1))`
is `O(log W) = O(log log U)` (`≤ 5 * Nat.clog 2 (W + 1) + 6`), proved directly from
`Cslib.Probability.card_filter_multiplyShift_eq_le`. -/
theorem expected_yFastQuerySplit_cost_le {W : ℕ} (hW : 1 ≤ W) (sorted : Array (ℕ × ℕ))
    (hsorted : sorted.toList.Pairwise fun a b => a.1 ≤ b.1)
    (hbound : ∀ i (hi : i < sorted.size), (sorted[i]'hi).1 < 2 ^ W) (q : ℕ) :
    (∑ seed : Fin (2 ^ (W - 1)),
        ((yFastQuerySplit (buildYFastTrie W sorted seed) seed q).2 : ℝ)) /
      ((2 ^ (W - 1) : ℕ) : ℝ) ≤
      5 * (Nat.clog 2 (W + 1) : ℝ) + 6 := by
  have hden_pos : (0 : ℝ) < ((2 ^ (W - 1) : ℕ) : ℝ) := by positivity
  set runs := dedupSortedKeys sorted
  set reps := extractChunkReps runs W
  set M := Nat.clog 2 (max 1 reps.size)
  by_cases hruns0 : runs.size = 0
  · have hstep : ∀ seed : Fin (2 ^ (W - 1)),
        ((yFastQuerySplit (buildYFastTrie W sorted seed) seed q).2 : ℝ) = 1 := fun seed => by
      simp [yFastQuerySplit, buildYFastTrie, runs, hruns0]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hden_pos.ne']
    have hnn : (0 : ℝ) ≤ (Nat.clog 2 (W + 1) : ℝ) := by positivity
    linarith
  · by_cases hq_ge : q ≥ 2 ^ W
    · have hstep : ∀ seed : Fin (2 ^ (W - 1)),
          ((yFastQuerySplit (buildYFastTrie W sorted seed) seed q).2 : ℝ) = 1 := fun seed => by
        simp [yFastQuerySplit, buildYFastTrie, runs, hruns0, hq_ge]
      simp_rw [hstep]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_self hden_pos.ne']
      have hnn : (0 : ℝ) ≤ (Nat.clog 2 (W + 1) : ℝ) := by positivity
      linarith
    · have hq_lt : q < 2 ^ W := by omega
      have ⟨_, _, _, _, hreps_pw, hreps_bound, hM_le⟩ :=
        trie_struct_invariants hW sorted hsorted hbound
      let lvlCost (seed : Fin (2 ^ (W - 1))) (ℓ : ℕ) : ℕ :=
        (lookupChainedTable (buildChainedTable W M seed (buildLevelEntries W ℓ reps))
          seed (q >>> (W - ℓ))).2
      have hlevel_bd_nd : ∀ ℓ ≤ W,
          (∀ e ∈ buildLevelEntries W ℓ reps, e.key < 2 ^ W) ∧
          ((buildLevelEntries W ℓ reps).map KeyRun.key).Nodup ∧
          (buildLevelEntries W ℓ reps).length ≤ 2 ^ M := by
        intro ℓ _
        have hsp := groupByKey_spec (fun k => k >>> (W - ℓ)) reps.toList
          (hreps_pw.imp fun h => Nat.shiftRight_le_shiftRight h (W - ℓ)) 0
        refine ⟨fun x hx => ?_, List.Pairwise.nodup (List.pairwise_map.mpr hsp.1), ?_⟩
        · have hb := hsp.2.2.2.1 x hx
          have hlo : x.loIdx < reps.size := by simp at hb; omega
          have hkey := (hsp.2.2.2.2.2.2.2.1 x hx x.loIdx (by simpa using hlo)).mpr
            ⟨by omega, by omega⟩
          rw [← hkey, Nat.shiftRight_eq_div_pow]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) (hreps_bound x.loIdx hlo)
        · have hlen : (buildLevelEntries W ℓ reps).length ≤ reps.size := by
            simpa [buildLevelEntries] using hsp.2.1
          exact hlen.trans ((le_max_right 1 reps.size).trans (Nat.le_pow_clog (by norm_num) _))
      -- Relate `xFastLevelSearchAux` cost to `traceXFastLevels`.
      have hx_cost : ∀ (seed : Fin (2 ^ (W - 1))) fuel lo hi best cost, hi ≤ W + 1 →
          (xFastLevelSearchAux (buildYFastTrie W sorted seed) seed q fuel lo hi best cost).2.2 =
            cost + ((traceXFastLevels W reps q fuel lo hi).map (lvlCost seed)).sum := by
        intro seed fuel
        induction fuel with
        | zero => intro _ _ _ _ _; simp [xFastLevelSearchAux, traceXFastLevels]
        | succ f ih =>
          intro lo hi best cost hhi
          simp only [xFastLevelSearchAux, traceXFastLevels]
          by_cases hgap : lo + 1 < hi
          · simp only [hgap, ↓reduceIte]
            set mid := (lo + hi) / 2
            have hmid_le : mid ≤ W := by omega
            have hmid_sz : mid < (buildYFastTrie W sorted seed).levels.size := by
              simp [buildYFastTrie]; omega
            simp only [hmid_sz, ↓reduceDIte]
            have htbl_eq : (buildYFastTrie W sorted seed).levels[mid]'hmid_sz =
                buildChainedTable W M seed (buildLevelEntries W mid reps) := by
              simp [buildYFastTrie, Nat.max_eq_right hW, reps, M, runs]
            rw [htbl_eq]
            have ⟨hbd, hnd, _⟩ := hlevel_bd_nd mid hmid_le
            have hqsh : q >>> (W - mid) < 2 ^ W := by
              rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt
            have hsp := (lookupChainedTable_spec hM_le seed (buildLevelEntries W mid reps)
              hbd hnd hqsh).1
            cases hlk : (lookupChainedTable (buildChainedTable W M seed
                (buildLevelEntries W mid reps)) seed (q >>> (W - mid))).1 with
            | some e =>
              have he := (hsp e).mp hlk
              have hany : (buildLevelEntries W mid reps).any
                  (fun x => x.key == q >>> (W - mid)) = true := by
                simp only [List.any_eq_true, beq_iff_eq]; exact ⟨e, he.1, he.2⟩
              simp only [hany, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [ih mid hi (some e) _ hhi]
              dsimp only [lvlCost]; omega
            | none =>
              have hany : (buildLevelEntries W mid reps).any
                  (fun x => x.key == q >>> (W - mid)) = false := by
                rw [Bool.eq_false_iff]; intro ht
                simp only [List.any_eq_true, beq_iff_eq] at ht
                obtain ⟨e, h1, h2⟩ := ht
                have := (hsp e).mpr ⟨h1, h2⟩
                rw [hlk] at this; simp at this
              simp only [hany, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [ih lo mid best _ (by omega)]
              dsimp only [lvlCost]; omega
          · simp [hgap]
      have hlb_steps : ∀ fuel l h st, (runLowerBoundAux runs q fuel l h st).2 ≤ st + fuel := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _; simp [runLowerBoundAux]
        | succ f ih =>
          intro l h st; simp only [runLowerBoundAux]
          split_ifs
          · have := ih ((l + h) / 2 + 1) h (st + 1); omega
          · have := ih l ((l + h) / 2) (st + 1); omega
          · omega
          · omega
      set levelsList := 0 :: traceXFastLevels W reps q (Nat.clog 2 (W + 1)) 0 (W + 1)
      have hlevels_le : ∀ ℓ ∈ levelsList, ℓ ≤ W := fun ℓ hℓ =>
        (List.mem_cons.mp hℓ).elim (fun h => h ▸ Nat.zero_le _)
          (traceXFastLevels_le W reps q _ 0 (W + 1) le_rfl ℓ)
      have hlevels_len : levelsList.length ≤ Nat.clog 2 (W + 1) + 1 := by
        simp only [levelsList, List.length_cons]
        have := traceXFastLevels_len W reps q (Nat.clog 2 (W + 1)) 0 (W + 1); omega
      have hseed_bound : ∀ seed : Fin (2 ^ (W - 1)),
          ((yFastQuerySplit (buildYFastTrie W sorted seed) seed q).2 : ℝ) ≤
            ((levelsList.map (lvlCost seed)).sum : ℝ) + (Nat.clog 2 (W + 1) : ℝ) + 2 := by
        intro seed
        have h0_sz : 0 < (buildYFastTrie W sorted seed).levels.size := by simp [buildYFastTrie]
        have htbl0 : (buildYFastTrie W sorted seed).levels[0]'h0_sz =
            buildChainedTable W M seed (buildLevelEntries W 0 reps) := by
          simp [buildYFastTrie, Nat.max_eq_right hW, reps, M, runs]
        have hqW0 : q >>> W = 0 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hq_lt
        have hcost0 : (lookupChainedTable ((buildYFastTrie W sorted seed).levels[0]'h0_sz)
            seed 0).2 = lvlCost seed 0 := by
          rw [htbl0]; simp [lvlCost, hqW0]
        have hx := hx_cost seed (Nat.clog 2 (W + 1)) 0 (W + 1)
          (lookupChainedTable ((buildYFastTrie W sorted seed).levels[0]'h0_sz) seed 0).1
          (lookupChainedTable ((buildYFastTrie W sorted seed).levels[0]'h0_sz) seed 0).2 le_rfl
        have hruns_ne : (buildYFastTrie W sorted seed).runs.size ≠ 0 := hruns0
        have hB_eq : (buildYFastTrie W sorted seed).chunkSize = W := by
          simp [buildYFastTrie, Nat.max_eq_right hW]
        have hnat : (yFastQuerySplit (buildYFastTrie W sorted seed) seed q).2 ≤
            (levelsList.map (lvlCost seed)).sum + Nat.clog 2 (W + 1) + 2 := by
          dsimp only [yFastQuerySplit]
          simp only [hruns_ne, ↓reduceIte, hq_ge, h0_sz, ↓reduceDIte, hB_eq]
          have hruns_eq : (buildYFastTrie W sorted seed).runs = runs := rfl
          rw [hx, hcost0, hruns_eq]
          simp only [levelsList, List.map_cons, List.sum_cons]
          refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) 2
          simpa only [Nat.zero_add] using hlb_steps (Nat.clog 2 (W + 1)) _ _ 0
        exact_mod_cast hnat
      have havg_lvl : ∀ ℓ ∈ levelsList,
          (∑ seed : Fin (2 ^ (W - 1)), (lvlCost seed ℓ : ℝ)) / ((2 ^ (W - 1) : ℕ) : ℝ) ≤ 4 := by
        intro ℓ hℓ
        have ⟨hbd, hnd, hcard⟩ := hlevel_bd_nd ℓ (hlevels_le ℓ hℓ)
        have hqsh : q >>> (W - ℓ) < 2 ^ W := by
          rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hq_lt
        exact expected_lookupChainedTable_cost_le hW hM_le _ hbd hnd hcard hqsh
      have hsum_swap : ∀ (ls : List ℕ),
          (∑ seed : Fin (2 ^ (W - 1)), ((ls.map (lvlCost seed)).sum : ℝ)) /
            ((2 ^ (W - 1) : ℕ) : ℝ) =
          (ls.map fun ℓ => (∑ seed : Fin (2 ^ (W - 1)), (lvlCost seed ℓ : ℝ)) /
            ((2 ^ (W - 1) : ℕ) : ℝ)).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons ℓ ls ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib, add_div,
            ih]
      have hlist_le : ∀ (ls : List ℕ),
          (∀ ℓ ∈ ls, (∑ seed : Fin (2 ^ (W - 1)), (lvlCost seed ℓ : ℝ)) /
            ((2 ^ (W - 1) : ℕ) : ℝ) ≤ 4) →
          (ls.map fun ℓ => (∑ seed : Fin (2 ^ (W - 1)), (lvlCost seed ℓ : ℝ)) /
            ((2 ^ (W - 1) : ℕ) : ℝ)).sum ≤ 4 * (ls.length : ℝ) := by
        intro ls hls; induction ls with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hls a List.mem_cons_self, ih fun x hx => hls x (List.mem_cons_of_mem _ hx)]
      calc
        (∑ seed : Fin (2 ^ (W - 1)),
            ((yFastQuerySplit (buildYFastTrie W sorted seed) seed q).2 : ℝ)) /
            ((2 ^ (W - 1) : ℕ) : ℝ)
            ≤ (∑ seed : Fin (2 ^ (W - 1)),
                (((levelsList.map (lvlCost seed)).sum : ℝ) + (Nat.clog 2 (W + 1) : ℝ) + 2)) /
                ((2 ^ (W - 1) : ℕ) : ℝ) := by gcongr with seed _; exact hseed_bound seed
        _ = (∑ seed : Fin (2 ^ (W - 1)), ((levelsList.map (lvlCost seed)).sum : ℝ)) /
              ((2 ^ (W - 1) : ℕ) : ℝ) + (Nat.clog 2 (W + 1) : ℝ) + 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, add_div]
              have hne : ((2 ^ (W - 1) : ℕ) : ℝ) ≠ 0 := hden_pos.ne'
              field_simp
        _ ≤ 4 * (levelsList.length : ℝ) + (Nat.clog 2 (W + 1) : ℝ) + 2 := by
              rw [hsum_swap]; linarith [hlist_le levelsList havg_lvl]
        _ ≤ 4 * ((Nat.clog 2 (W + 1) : ℝ) + 1) + (Nat.clog 2 (W + 1) : ℝ) + 2 := by
              have hlenR : (levelsList.length : ℝ) ≤ (Nat.clog 2 (W + 1) : ℝ) + 1 := by
                exact_mod_cast hlevels_len
              linarith
        _ = 5 * (Nat.clog 2 (W + 1) : ℝ) + 6 := by ring

/-- Worst-case linear construction time and word space of `buildYFastTrie` (`main.tex:343-351`):
both `buildSteps` and `wordSpace` are `O(n + W)`. -/
theorem buildYFastTrie_buildSteps_and_space_le {W : ℕ} (hW : 1 ≤ W) (sorted : Array (ℕ × ℕ))
    (hsorted : sorted.toList.Pairwise fun a b => a.1 ≤ b.1) (seed : Fin (2 ^ (W - 1))) :
    let trie := buildYFastTrie W sorted seed
    trie.buildSteps ≤ 28 * sorted.size + 40 * W + 40 ∧
      trie.wordSpace ≤ 20 * sorted.size + 25 * W + 28 := by
  have hgs := groupByKey_spec Prod.fst sorted.toList hsorted 0
  have hruns_le : (dedupSortedKeys sorted).size ≤ sorted.size := by
    simpa [dedupSortedKeys] using hgs.2.1
  set reps := extractChunkReps (dedupSortedKeys sorted) W
  have hW_ne : W ≠ 0 := by omega
  have hreps_le : reps.size ≤ (dedupSortedKeys sorted).size / W + 1 := by
    simp only [reps, extractChunkReps, hW_ne, ↓reduceIte, Array.size_ofFn]
    exact (Nat.div_le_div_right (by omega : (dedupSortedKeys sorted).size + W - 1 ≤
      (dedupSortedKeys sorted).size + W)).trans_eq (Nat.add_div_right _ (by omega))
  have hW_reps : (W + 1) * reps.size ≤ 2 * sorted.size + 2 * W + 2 := by
    have h1 := Nat.mul_div_le (dedupSortedKeys sorted).size W
    have h2 := (Nat.div_le_self (dedupSortedKeys sorted).size W).trans hruns_le
    nlinarith
  have hM_le : 2 ^ Nat.clog 2 (max 1 reps.size) ≤ 2 * (reps.size + 1) := by
    have h1 := Nat.pow_clog_le_mul (b := 2) (n := max 1 reps.size) (by norm_num) (by omega)
    omega
  have hW_slots : (W + 1) * 2 ^ Nat.clog 2 (max 1 reps.size) ≤ 4 * sorted.size + 6 * W + 6 := by
    have h1 := Nat.mul_le_mul_left (W + 1) hM_le; nlinarith
  dsimp only [buildYFastTrie]; rw [Nat.max_eq_right hW]; exact ⟨by nlinarith, by nlinarith⟩

end StaticYFastTrie

end Papers.arxiv_1801_04425
