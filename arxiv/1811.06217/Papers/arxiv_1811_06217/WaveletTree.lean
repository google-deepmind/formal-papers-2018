module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Won Bae, Arpita Baral, Priya Ranjan
   Sinha Mahapatra, "Maximum-Width Empty Square and Rectangular Annulus", arXiv:1811.06217,
   https://arxiv.org/abs/1811.06217. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06217.CostModel

import Mathlib.Tactic.Linarith

/-!
# Bit-Packed Wavelet Tree (`O(n log n)` Build, `O(n)` Word Space, `O(log n)` Queries)

This module implements and verifies an `O(n)`-word-space, `O(n log n)`-build, `O(log n)`-query
2D orthogonal segment-dragging data structure `SegDragStruct` (realizing the segment-dragging
structure `𝒟` of Chazelle 1988 cited in Theorem 1 `thm:L-corridor`, Lemma 3
`lem:decision_with_trees`, and Lemma 4 `lem:correct_opt` of `arXiv:1811.06217`) via bit-packed
wavelet trees over rank space.

## Main definitions

* `PackedBitVec`: bit-packed bitvector storing `wordBits` bits per machine word with `O(1)`
  prefix-rank (`rank1`, `rank0`) queries and `2 * (len / wordBits) + 5` word storage.
* `WaveletNode`: balanced wavelet tree supporting `O(log n)` range-minimum, range-maximum,
  range-successor (`rangeSucc`), and range-predecessor (`rangePred`) queries.
* `SegDragStruct`, `SegDragStruct.build`: horizontal segment-dragging structure on `pts`.
* `SegDragStruct.dragRight`, `SegDragStruct.dragLeft`, `SegDragStruct.quadrantExtremeX`:
  verified `O(log n)` horizontal segment-dragging and quadrant extreme-`x` queries.
* `SegDrag2D`, `SegDrag2D.build`: paired horizontal and vertical segment-dragging structure
  (`SegDragStruct` on `pts` and on `pts.map Prod.swap`) supporting both `quadrantExtremeX`
  and `quadrantExtremeY` in `O(log n)` time and `O(n)` word space.

## Main results

* `PackedBitVec.rank1_ofList`, `PackedBitVec.rank0_ofList`, `PackedBitVec.wordSpace_ofList`.
* `WaveletNode.rangeSucc_spec`, `WaveletNode.rangeSucc_time`, `WaveletNode.rangePred_spec`,
  `WaveletNode.rangePred_time`, `WaveletNode.buildNode_wordSpace`.
* `SegDragStruct.build_wf`, `SegDragStruct.build_time`, `SegDragStruct.build_space`,
  `SegDragStruct.build_wordSpace`.
* `SegDragStruct.dragRight_spec`, `SegDragStruct.dragRight_time`,
  `SegDragStruct.dragLeft_spec`, `SegDragStruct.dragLeft_time`,
  `SegDragStruct.quadrantExtremeX_spec`, `SegDrag2D.quadrantExtremeY_spec`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Helper list lemmas for wavelet-tree slicing and bit packing -/

private theorem list_filter_take {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ), (l.take n).filter p = (l.filter p).take ((l.take n).countP p)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: l, n + 1 => by
    simp only [List.take_succ_cons, List.filter_cons, List.countP_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact list_filter_take p l n
    · simp only [↓reduceIte, List.take_succ_cons]
      congr 1
      exact list_filter_take p l n

private theorem list_filter_drop {α : Type*} (p : α → Bool) (l : List α) (n : ℕ) :
    (l.drop n).filter p = (l.filter p).drop ((l.take n).countP p) := by
  have hsplit : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  have hfilt : l.filter p = (l.take n).filter p ++ (l.drop n).filter p := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append]
  rw [hfilt, List.countP_eq_length_filter, List.drop_left]

private theorem list_filter_slice {α : Type*} (p : α → Bool) (l : List α) (a b : ℕ)
    (hab : a ≤ b) :
    ((l.take b).drop a).filter p =
      ((l.filter p).take ((l.take b).countP p)).drop ((l.take a).countP p) := by
  rw [list_filter_drop, list_filter_take, List.take_take, Nat.min_eq_left hab]

private theorem list_countP_not {α : Type*} (p : α → Bool) (l : List α) :
    l.countP (fun x => !p x) = l.length - l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hle : t.countP p ≤ t.length := List.countP_le_length
    cases hpa : p a <;> simp only [List.countP_cons, List.length_cons, hpa, Bool.not_false,
      Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem list_countP_take_mono {α : Type*} (p : α → Bool) (l : List α) {a b : ℕ}
    (hab : a ≤ b) : (l.take a).countP p ≤ (l.take b).countP p := by
  have h : l.take b = l.take a ++ (l.take b).drop a := by
    conv_lhs => rw [← List.take_append_drop a (l.take b)]
    rw [List.take_take, Nat.min_eq_left hab]
  rw [h, List.countP_append]
  omega

private theorem list_countP_take_le_filter_length {α : Type*} (p : α → Bool) (l : List α) (a : ℕ) :
    (l.take a).countP p ≤ (l.filter p).length := by
  rw [← List.countP_eq_length_filter]
  have h : l = l.take a ++ l.drop a := (List.take_append_drop a l).symm
  conv_rhs => rw [h]
  rw [List.countP_append]
  omega

private theorem list_slice_length {α : Type*} (l : List α) (a b : ℕ) (hb : b ≤ l.length) :
    ((l.take b).drop a).length = b - a := by
  simp [List.length_drop, List.length_take, Nat.min_eq_left hb]

/-- Slice membership characterization by element index. -/
theorem mem_slice_iff_exists_getElem {α : Type*} (l : List α) (a b : ℕ)
    (hb : b ≤ l.length) (x : α) :
    x ∈ (l.take b).drop a ↔ ∃ j, a ≤ j ∧ j < b ∧ ∃ hj : j < l.length, l[j]'hj = x := by
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, hk, hval⟩ := hx
    rw [list_slice_length l a b hb] at hk
    refine ⟨a + k, by omega, by omega, by omega, ?_⟩
    rw [← hval, List.getElem_drop, List.getElem_take]
  · rintro ⟨j, haj, hjb, hj, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨j - a, ?_, ?_⟩
    · rw [list_slice_length l a b hb]; omega
    · rw [List.getElem_drop, List.getElem_take]; congr 1; omega

/-! ### Bit-packed bitvector with `O(1)` word-RAM rank queries -/

/-- Pack a list of booleans into a single natural number word (LSB first). -/
def packWord (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

private theorem testBit_packWord :
    ∀ (bs : List Bool) (j : ℕ), (packWord bs).testBit j = bs.getD j false
  | [], j => by simp [packWord]
  | b :: bs, 0 => by
    simp only [packWord, List.foldr_cons, List.getD_cons_zero]
    cases b <;> simp [Nat.testBit_zero]
  | b :: bs, j + 1 => by
    simp only [packWord, List.foldr_cons, List.getD_cons_succ]
    change (2 * packWord bs + if b then 1 else 0).testBit (j + 1) = bs.getD j false
    have hdiv : (2 * packWord bs + if b then 1 else 0) / 2 = packWord bs := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    rw [Nat.testBit_succ, hdiv]
    exact testBit_packWord bs j

/-- Number of set bits strictly below position `k` in a single machine word `w`. -/
def popcountBelow (w k : ℕ) : ℕ :=
  (List.range k).countP (fun j => w.testBit j)

private theorem popcountBelow_packWord (bs : List Bool) (k : ℕ) (hk : k ≤ bs.length) :
    popcountBelow (packWord bs) k = (bs.take k).countP id := by
  unfold popcountBelow
  induction bs generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons b t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
      simp only [List.take_succ_cons, List.countP_cons, id_eq]
      have h0 : (packWord (b :: t)).testBit 0 = b := by
        simpa using testBit_packWord (b :: t) 0
      have hcomp : (fun j => (packWord (b :: t)).testBit (j + 1)) =
          (fun j => (packWord t).testBit j) := by
        funext j; rw [testBit_packWord, testBit_packWord]; rfl
      rw [h0, show (fun j => (packWord (b :: t)).testBit j) ∘ Nat.succ =
          (fun j => (packWord t).testBit j) from hcomp]
      have ih' := ih k' (by simpa using hk)
      cases b <;> simp [ih']

/-- Bit-packed bitvector storing `wordBits` bits per machine word with precomputed block
prefix sums for `O(1)` rank queries. -/
structure PackedBitVec where
  /-- Bits packed per machine word (at least `1`). -/
  wordBits : ℕ
  /-- Logical bit length. -/
  len : ℕ
  /-- Packed machine words (`⌈(len + 1) / wordBits⌉` words). -/
  words : Array ℕ
  /-- Cumulative 1-bit count before each word block. -/
  blockSums : Array ℕ
  /-- `wordBits` is positive. -/
  wordBits_pos : 0 < wordBits

namespace PackedBitVec

/-- Number of `true` bits strictly before position `pos` (`O(1)` word-RAM query). -/
def rank1 (bv : PackedBitVec) (pos : ℕ) : ℕ :=
  bv.blockSums.getD (pos / bv.wordBits) 0 +
    popcountBelow (bv.words.getD (pos / bv.wordBits) 0) (pos % bv.wordBits)

/-- Number of `false` bits strictly before position `pos`. -/
def rank0 (bv : PackedBitVec) (pos : ℕ) : ℕ :=
  pos - bv.rank1 pos

/-- Concrete word storage of a `PackedBitVec`. -/
def wordSpace (bv : PackedBitVec) : ℕ :=
  bv.words.size + bv.blockSums.size + 3

/-- Construct a `PackedBitVec` from a boolean list `bs` with word size `wordBits`. -/
def ofList (wordBits : ℕ) (hw : 0 < wordBits) (bs : List Bool) : PackedBitVec :=
  let nBlocks := bs.length / wordBits + 1
  { wordBits := wordBits
    len := bs.length
    words := Array.ofFn (fun b : Fin nBlocks =>
      packWord ((bs.drop (b.1 * wordBits)).take wordBits))
    blockSums := Array.ofFn (fun b : Fin nBlocks =>
      (bs.take (b.1 * wordBits)).countP id)
    wordBits_pos := hw }

/-- Exact word-space bound of `PackedBitVec.ofList`. -/
theorem wordSpace_ofList (w : ℕ) (hw : 0 < w) (bs : List Bool) :
    (ofList w hw bs).wordSpace = 2 * (bs.length / w) + 5 := by
  simp only [wordSpace, ofList, Array.size_ofFn]; omega

/-- Exact specification of `rank1` on `PackedBitVec.ofList` for all `pos ≤ bs.length`. -/
theorem rank1_ofList (w : ℕ) (hw : 0 < w) (bs : List Bool) (pos : ℕ) (hpos : pos ≤ bs.length) :
    (ofList w hw bs).rank1 pos = (bs.take pos).countP id := by
  let q := pos / w
  let r := pos % w
  have hq : q < bs.length / w + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hpos)
  have hr : r < w := Nat.mod_lt pos hw
  have hqr : q * w + r = pos := by
    have := Nat.div_add_mod pos w
    simp only [q, r]
    rw [Nat.mul_comm]
    exact this
  have hrLeDrop : r ≤ ((bs.drop (q * w)).take w).length := by
    rw [List.length_take, List.length_drop]; omega
  simp only [rank1, ofList, Array.getD_eq_getD_getElem?]
  have hgetB : (Array.ofFn (fun b : Fin (bs.length / w + 1) =>
      (bs.take (b.1 * w)).countP id))[q]? = some ((bs.take (q * w)).countP id) := by
    rw [Array.getElem?_eq_getElem (by simpa using hq), Array.getElem_ofFn]
  have hgetW : (Array.ofFn (fun b : Fin (bs.length / w + 1) =>
      packWord ((bs.drop (b.1 * w)).take w)))[q]? =
      some (packWord ((bs.drop (q * w)).take w)) := by
    rw [Array.getElem?_eq_getElem (by simpa using hq), Array.getElem_ofFn]
  change ((Array.ofFn (fun b : Fin (bs.length / w + 1) =>
      (bs.take (b.1 * w)).countP id))[q]?.getD 0) +
    popcountBelow ((Array.ofFn (fun b : Fin (bs.length / w + 1) =>
      packWord ((bs.drop (b.1 * w)).take w)))[q]?.getD 0) r = (bs.take pos).countP id
  rw [hgetB, hgetW, Option.getD_some, Option.getD_some,
    popcountBelow_packWord _ r hrLeDrop, List.take_take, Nat.min_eq_left (le_of_lt hr)]
  have htake : bs.take pos = bs.take (q * w) ++ (bs.drop (q * w)).take r := by
    rw [← hqr, List.take_add]
  rw [htake, List.countP_append]

/-- Exact specification of `rank0` on `PackedBitVec.ofList` for all `pos ≤ bs.length`. -/
theorem rank0_ofList (w : ℕ) (hw : 0 < w) (bs : List Bool) (pos : ℕ) (hpos : pos ≤ bs.length) :
    (ofList w hw bs).rank0 pos = (bs.take pos).countP (fun b => !b) := by
  rw [rank0, rank1_ofList w hw bs pos hpos]
  have hlen : (bs.take pos).length = pos := List.length_take_of_le hpos
  have hnot := list_countP_not id (bs.take pos)
  simpa [hlen] using hnot.symm

end PackedBitVec

/-! ### Balanced Wavelet Tree over `[lo, hi]` -/

/-- Balanced wavelet tree over rank range `[lo, hi]`, storing a `PackedBitVec` at each
internal node. -/
inductive WaveletNode
  /-- Leaf representing a single rank value `val` occurring `len` times. -/
  | leaf (val : ℕ) (len : ℕ)
  /-- Internal node splitting `[lo, hi]` at `mid = (lo + hi) / 2`. -/
  | node (lo mid hi : ℕ) (bv : PackedBitVec) (left right : WaveletNode)

namespace WaveletNode

/-- Tree height (`0` for a leaf). -/
def height : WaveletNode → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ _ l r => 1 + max l.height r.height

/-- Number of nodes in the wavelet tree. -/
def numNodes : WaveletNode → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Total raw bits across all internal nodes (before word packing). -/
def totalBits : WaveletNode → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ bv l r => bv.len + l.totalBits + r.totalBits

/-- Concrete total word storage of the wavelet tree. -/
def wordSpace : WaveletNode → ℕ
  | .leaf _ _ => 2
  | .node _ _ _ bv l r => bv.wordSpace + 4 + l.wordSpace + r.wordSpace

/-- Well-formedness invariant coupling a `WaveletNode` to rank bounds `[lo, hi]` and `seq`. -/
def WF (lo hi : ℕ) (seq : List ℕ) : WaveletNode → Prop
  | .leaf v len => lo = hi ∧ v = lo ∧ len = seq.length ∧ ∀ x ∈ seq, x = lo
  | .node lo' mid hi' bv l r =>
    lo' = lo ∧ hi' = hi ∧ lo < hi ∧ mid = (lo + hi) / 2 ∧
    (∀ x ∈ seq, lo ≤ x ∧ x ≤ hi) ∧
    (∀ pos ≤ seq.length, bv.rank1 pos = (seq.take pos).countP (fun v => decide (mid < v))) ∧
    (∀ pos ≤ seq.length, bv.rank0 pos = (seq.take pos).countP (fun v => decide (v ≤ mid))) ∧
    l.WF lo mid (seq.filter (fun v => decide (v ≤ mid))) ∧
    r.WF (mid + 1) hi (seq.filter (fun v => decide (mid < v)))

/-- Build a wavelet tree for `seq` with values in `[lo, hi]` and word size `w`. -/
def buildNode (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) : TimeSpaceM WaveletNode :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    let bs := seq.map (fun v => decide (mid < v))
    let bv := PackedBitVec.ofList w hw bs
    let leftSeq := seq.filter (fun v => decide (v ≤ mid))
    let rightSeq := seq.filter (fun v => decide (mid < v))
    do
      TimeSpaceM.step (seq.length + 1) (bv.wordSpace + seq.length + 4)
      let l ← TimeSpaceM.withSpace (bv.wordSpace + rightSeq.length + 4)
        (buildNode w hw lo mid leftSeq)
      let r ← TimeSpaceM.withSpace (bv.wordSpace + l.wordSpace + 4)
        (buildNode w hw (mid + 1) hi rightSeq)
      return .node lo mid hi bv l r
  else
    ⟨.leaf lo seq.length, 1, 2⟩
termination_by hi - lo

/-- `buildNode` produces a well-formed wavelet tree. -/
theorem buildNode_wf (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (hle : lo ≤ hi) (seq : List ℕ)
    (hseq : ∀ x ∈ seq, lo ≤ x ∧ x ≤ hi) :
    (buildNode w hw lo hi seq).ret.WF lo hi seq := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    by_cases hlt : lo < hi
    · subst hd
      simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
        TimeSpaceM.ret_withSpace, WF, true_and]
      set mid := (lo + hi) / 2
      have hLseq : ∀ x ∈ seq.filter (fun v => decide (v ≤ mid)), lo ≤ x ∧ x ≤ mid := fun x hx => by
        rw [List.mem_filter] at hx; exact ⟨(hseq x hx.1).1, decide_eq_true_eq.mp hx.2⟩
      have hRseq : ∀ x ∈ seq.filter (fun v => decide (mid < v)), mid + 1 ≤ x ∧ x ≤ hi :=
        fun x hx => by
          rw [List.mem_filter] at hx
          have := decide_eq_true_eq.mp hx.2
          exact ⟨by omega, (hseq x hx.1).2⟩
      have hwfL := ih (mid - lo) (by omega) lo mid (by omega) _ hLseq rfl
      have hwfR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) _ hRseq rfl
      refine ⟨hseq, ?_, ?_, hwfL, hwfR⟩
      · intro pos hpos
        rw [PackedBitVec.rank1_ofList w hw _ pos (by simpa using hpos), ← List.map_take,
          List.countP_map]
        rfl
      · intro pos hpos
        rw [PackedBitVec.rank0_ofList w hw _ pos (by simpa using hpos), ← List.map_take,
          List.countP_map]
        congr 1; funext v; simp only [Function.comp_def]
        by_cases hv : mid < v
        · simp [hv, show ¬v ≤ mid by omega]
        · simp [hv, show v ≤ mid by omega]
    · simp only [hlt, ↓reduceDIte, WF, true_and]
      exact ⟨by omega, fun x hx => by have := hseq x hx; omega⟩

private theorem clog_split_bounds {lo hi mid : ℕ} (hlt : lo < hi) (hmid : mid = (lo + hi) / 2) :
    Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 ∧
    Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 ∧
    1 ≤ Nat.clog 2 (hi - lo + 1) := by
  subst hmid
  refine ⟨le_trans (Nat.clog_monotone 2 (by omega)) (Cslib.Algorithms.Lean.TimeM.clog2_half_le _),
    le_trans (Nat.clog_monotone 2 (by omega)) (Cslib.Algorithms.Lean.TimeM.clog2_half_le _), ?_⟩
  have h1 : Nat.clog 2 2 ≤ Nat.clog 2 (hi - lo + 1) := Nat.clog_monotone 2 (by omega)
  have h2 : Nat.clog 2 2 = 1 := by decide
  omega

/-- Height bound: `(buildNode w hw lo hi seq).ret.height ≤ Nat.clog 2 (hi - lo + 1)`. -/
theorem buildNode_height (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).ret.height ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    subst hd; by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, height]
      set mid := (lo + hi) / 2
      have ihL := ih (mid - lo) (by omega) lo mid (seq.filter (fun v => decide (v ≤ mid))) rfl
      have ihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi
        (seq.filter (fun v => decide (mid < v))) rfl
      obtain ⟨hclogL, hclogR, hpos⟩ := clog_split_bounds (mid := mid) hlt rfl
      omega
    · simp [hlt, height]

private theorem buildNode_numNodes_aux (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).ret.numNodes ≤ 2 * (hi - lo + 1) - 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    subst hd; by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, numNodes]
      set mid := (lo + hi) / 2
      have ihL := ih (mid - lo) (by omega) lo mid (seq.filter (fun v => decide (v ≤ mid))) rfl
      have ihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi
        (seq.filter (fun v => decide (mid < v))) rfl
      omega
    · simp only [hlt, ↓reduceDIte, numNodes]; omega

/-- Node count bound: `numNodes ≤ 2 * (hi - lo + 1)`. -/
theorem buildNode_numNodes (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).ret.numNodes ≤ 2 * (hi - lo + 1) := by
  have := buildNode_numNodes_aux w hw lo hi seq; omega

private theorem filter_split_length (mid : ℕ) (seq : List ℕ) :
    (seq.filter (fun v => decide (v ≤ mid))).length +
      (seq.filter (fun v => decide (mid < v))).length = seq.length := by
  induction seq with
  | nil => simp
  | cons a t ih =>
    by_cases h : a ≤ mid
    · simp [h, show ¬mid < a by omega]; omega
    · simp [h, show mid < a by omega]; omega

private theorem packedBitVec_len_map (w : ℕ) (hw : 0 < w) (mid : ℕ) (seq : List ℕ) :
    (PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).len = seq.length := by
  simp [PackedBitVec.ofList]

/-- Total raw bits bound: `totalBits ≤ seq.length * Nat.clog 2 (hi - lo + 1)`. -/
theorem buildNode_totalBits (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).ret.totalBits ≤ seq.length * Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    subst hd; by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, totalBits]
      set mid := (lo + hi) / 2; let leftSeq := seq.filter (fun v => decide (v ≤ mid))
      let rightSeq := seq.filter (fun v => decide (mid < v))
      have ihL := ih (mid - lo) (by omega) lo mid leftSeq rfl
      have ihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rightSeq rfl
      have hbv := packedBitVec_len_map w hw mid seq
      have hsplit : leftSeq.length + rightSeq.length = seq.length := filter_split_length mid seq
      obtain ⟨hclogL, hclogR, hpos⟩ := clog_split_bounds (mid := mid) hlt rfl
      have hL := Nat.mul_le_mul_left leftSeq.length hclogL
      have hR := Nat.mul_le_mul_left rightSeq.length hclogR
      have hsum : seq.length + seq.length * (Nat.clog 2 (hi - lo + 1) - 1) =
          seq.length * Nat.clog 2 (hi - lo + 1) := by
        have h1 : Nat.clog 2 (hi - lo + 1) = (Nat.clog 2 (hi - lo + 1) - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.mul_add, Nat.mul_one]
        omega
      have hdist := Nat.add_mul leftSeq.length rightSeq.length (Nat.clog 2 (hi - lo + 1) - 1)
      rw [hsplit] at hdist
      change (PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).len +
        (buildNode w hw lo mid leftSeq).ret.totalBits +
        (buildNode w hw (mid + 1) hi rightSeq).ret.totalBits ≤ _
      rw [hbv]; omega
    · simp [hlt, totalBits]

private theorem nat_div_add_div_le (a b w : ℕ) : a / w + b / w ≤ (a + b) / w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hw), Nat.add_mul]
    have := Nat.div_mul_le_self a w; have := Nat.div_mul_le_self b w; omega

private theorem buildNode_wordSpace_aux (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).ret.wordSpace ≤
      2 * ((buildNode w hw lo hi seq).ret.totalBits / w) +
      9 * (buildNode w hw lo hi seq).ret.numNodes := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    subst hd; by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, wordSpace, totalBits, numNodes]
      set mid := (lo + hi) / 2; let leftSeq := seq.filter (fun v => decide (v ≤ mid))
      let rightSeq := seq.filter (fun v => decide (mid < v))
      have ihL := ih (mid - lo) (by omega) lo mid leftSeq rfl
      have ihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rightSeq rfl
      have hbvLen := packedBitVec_len_map w hw mid seq
      have hbvSp : (PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).wordSpace =
          2 * (seq.length / w) + 5 := by
        simpa using PackedBitVec.wordSpace_ofList w hw (seq.map (fun v => decide (mid < v)))
      have hd1 := nat_div_add_div_le seq.length (buildNode w hw lo mid leftSeq).ret.totalBits w
      have hd2 := nat_div_add_div_le (seq.length + (buildNode w hw lo mid leftSeq).ret.totalBits)
        (buildNode w hw (mid + 1) hi rightSeq).ret.totalBits w
      change (PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).wordSpace + 4 +
        (buildNode w hw lo mid leftSeq).ret.wordSpace +
        (buildNode w hw (mid + 1) hi rightSeq).ret.wordSpace ≤
        2 * (((PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).len +
          (buildNode w hw lo mid leftSeq).ret.totalBits +
          (buildNode w hw (mid + 1) hi rightSeq).ret.totalBits) / w) +
        9 * (1 + (buildNode w hw lo mid leftSeq).ret.numNodes +
          (buildNode w hw (mid + 1) hi rightSeq).ret.numNodes)
      rw [hbvLen, hbvSp]; omega
    · simp [hlt, wordSpace, totalBits, numNodes]

/-- Combined `O(n)` word-space bound for `buildNode`. -/
theorem buildNode_wordSpace (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).ret.wordSpace ≤
      2 * (seq.length * Nat.clog 2 (hi - lo + 1) / w) + 18 * (hi - lo + 1) := by
  have h1 := buildNode_wordSpace_aux w hw lo hi seq
  have h2 := buildNode_totalBits w hw lo hi seq
  have h3 := buildNode_numNodes w hw lo hi seq
  have hdiv := Nat.div_le_div_right (c := w) h2
  omega

private theorem buildNode_time_aux (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).time ≤
      seq.length * Nat.clog 2 (hi - lo + 1) + 2 * (hi - lo + 1) - 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    subst hd; by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.time_bind,
      TimeSpaceM.time_pure, TimeSpaceM.time_step, TimeSpaceM.ret_withSpace,
      TimeSpaceM.time_withSpace]
      set mid := (lo + hi) / 2; let leftSeq := seq.filter (fun v => decide (v ≤ mid))
      let rightSeq := seq.filter (fun v => decide (mid < v))
      have ihL := ih (mid - lo) (by omega) lo mid leftSeq rfl
      have ihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rightSeq rfl
      have hsplit : leftSeq.length + rightSeq.length = seq.length := filter_split_length mid seq
      obtain ⟨hclogL, hclogR, hpos⟩ := clog_split_bounds (mid := mid) hlt rfl
      have hL := Nat.mul_le_mul_left leftSeq.length hclogL
      have hR := Nat.mul_le_mul_left rightSeq.length hclogR
      have hsum : seq.length + seq.length * (Nat.clog 2 (hi - lo + 1) - 1) =
          seq.length * Nat.clog 2 (hi - lo + 1) := by
        have h1 : Nat.clog 2 (hi - lo + 1) = (Nat.clog 2 (hi - lo + 1) - 1) + 1 := by omega
        conv_rhs => rw [h1, Nat.mul_add, Nat.mul_one]
        omega
      have hdist := Nat.add_mul leftSeq.length rightSeq.length (Nat.clog 2 (hi - lo + 1) - 1)
      rw [hsplit] at hdist
      change (seq.length + 1) + ((buildNode w hw lo mid leftSeq).time +
        ((buildNode w hw (mid + 1) hi rightSeq).time + 0)) ≤ _
      omega
    · simp only [hlt, ↓reduceDIte]; omega

/-- Build time bound: `≤ seq.length * ⌈log₂ (hi - lo + 1)⌉ + 2 * (hi - lo + 1)`. -/
theorem buildNode_time (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).time ≤
      seq.length * Nat.clog 2 (hi - lo + 1) + 2 * (hi - lo + 1) := by
  have := buildNode_time_aux w hw lo hi seq; omega

/-- Peak working space during `buildNode`. -/
theorem buildNode_space (w : ℕ) (hw : 0 < w) (lo hi : ℕ) (seq : List ℕ) :
    (buildNode w hw lo hi seq).space ≤
      (buildNode w hw lo hi seq).ret.wordSpace + seq.length + 4 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi seq with
  | ind d ih =>
    rw [buildNode]
    subst hd; by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.space_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, TimeSpaceM.ret_withSpace,
      TimeSpaceM.space_withSpace, wordSpace]
      set mid := (lo + hi) / 2; let leftSeq := seq.filter (fun v => decide (v ≤ mid))
      let rightSeq := seq.filter (fun v => decide (mid < v))
      have ihL := ih (mid - lo) (by omega) lo mid leftSeq rfl
      have ihR := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rightSeq rfl
      have hsplit : leftSeq.length + rightSeq.length = seq.length := filter_split_length mid seq
      change max ((PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).wordSpace +
        seq.length + 4)
        (max ((PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).wordSpace +
          rightSeq.length + 4 + (buildNode w hw lo mid leftSeq).space)
        (max ((PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).wordSpace +
          (buildNode w hw lo mid leftSeq).ret.wordSpace + 4 +
          (buildNode w hw (mid + 1) hi rightSeq).space) 0)) ≤
        (PackedBitVec.ofList w hw (seq.map (fun v => decide (mid < v)))).wordSpace + 4 +
        (buildNode w hw lo mid leftSeq).ret.wordSpace +
        (buildNode w hw (mid + 1) hi rightSeq).ret.wordSpace + seq.length + 4
      omega
    · simp [hlt, wordSpace]

/-! ### Wavelet-tree `O(log n)` queries -/

/-- Minimum value in slice `seq[a..b)`. -/
def minInRange : WaveletNode → ℕ → ℕ → TimeSpaceM (Option ℕ)
  | .leaf v _, a, b => if a < b then ⟨some v, 1, 1⟩ else ⟨none, 1, 1⟩
  | .node _ _ _ bv l r, a, b =>
    if a < b then
      let aL := bv.rank0 a; let bL := bv.rank0 b
      if aL < bL then do TimeSpaceM.step 1 1; minInRange l aL bL
      else do TimeSpaceM.step 1 1; minInRange r (bv.rank1 a) (bv.rank1 b)
    else ⟨none, 1, 1⟩

/-- Maximum value in slice `seq[a..b)`. -/
def maxInRange : WaveletNode → ℕ → ℕ → TimeSpaceM (Option ℕ)
  | .leaf v _, a, b => if a < b then ⟨some v, 1, 1⟩ else ⟨none, 1, 1⟩
  | .node _ _ _ bv l r, a, b =>
    if a < b then
      let aR := bv.rank1 a; let bR := bv.rank1 b
      if aR < bR then do TimeSpaceM.step 1 1; maxInRange r aR bR
      else do TimeSpaceM.step 1 1; maxInRange l (bv.rank0 a) (bv.rank0 b)
    else ⟨none, 1, 1⟩

/-- Minimum value `v ≥ k` occurring in slice `seq[a..b)`. -/
def rangeSucc : WaveletNode → ℕ → ℕ → ℕ → TimeSpaceM (Option ℕ)
  | .leaf v _, k, a, b => if a < b ∧ k ≤ v then ⟨some v, 1, 1⟩ else ⟨none, 1, 1⟩
  | .node _ mid _ bv l r, k, a, b =>
    if a < b then
      let aL := bv.rank0 a; let bL := bv.rank0 b
      let aR := bv.rank1 a; let bR := bv.rank1 b
      if k ≤ mid then do
        TimeSpaceM.step 1 1
        match ← rangeSucc l k aL bL with
        | some v => return some v
        | none => if aR < bR then minInRange r aR bR else return none
      else do TimeSpaceM.step 1 1; rangeSucc r k aR bR
    else ⟨none, 1, 1⟩

/-- Maximum value `v ≤ k` occurring in slice `seq[a..b)`. -/
def rangePred : WaveletNode → ℕ → ℕ → ℕ → TimeSpaceM (Option ℕ)
  | .leaf v _, k, a, b => if a < b ∧ v ≤ k then ⟨some v, 1, 1⟩ else ⟨none, 1, 1⟩
  | .node _ mid _ bv l r, k, a, b =>
    if a < b then
      let aL := bv.rank0 a; let bL := bv.rank0 b
      let aR := bv.rank1 a; let bR := bv.rank1 b
      if mid < k then do
        TimeSpaceM.step 1 1
        match ← rangePred r k aR bR with
        | some v => return some v
        | none => if aL < bL then maxInRange l aL bL else return none
      else do TimeSpaceM.step 1 1; rangePred l k aL bL
    else ⟨none, 1, 1⟩

/-- Time bound for `minInRange`. -/
theorem minInRange_time (t : WaveletNode) (a b : ℕ) : (minInRange t a b).time ≤ t.height + 1 := by
  induction t generalizing a b with
  | leaf => unfold minInRange; split_ifs <;> simp [height]
  | node _ _ _ bv l r ihL ihR =>
    unfold minInRange; dsimp only; split_ifs
    · simp only [TimeSpaceM.time_bind,
      TimeSpaceM.time_step, height]
      have := ihL (bv.rank0 a) (bv.rank0 b); omega
    · simp only [TimeSpaceM.time_bind,
      TimeSpaceM.time_step, height]
      have := ihR (bv.rank1 a) (bv.rank1 b); omega
    · simp [height]

/-- Space bound for `minInRange`. -/
theorem minInRange_space (t : WaveletNode) (a b : ℕ) : (minInRange t a b).space = 1 := by
  induction t generalizing a b with
  | leaf => unfold minInRange; split_ifs <;> rfl
  | node _ _ _ _ _ _ ihL ihR =>
    unfold minInRange; dsimp only
    split_ifs <;> simp [ihL, ihR]

/-- Time bound for `maxInRange`. -/
theorem maxInRange_time (t : WaveletNode) (a b : ℕ) : (maxInRange t a b).time ≤ t.height + 1 := by
  induction t generalizing a b with
  | leaf => unfold maxInRange; split_ifs <;> simp [height]
  | node _ _ _ bv l r ihL ihR =>
    unfold maxInRange; dsimp only; split_ifs
    · simp only [TimeSpaceM.time_bind,
      TimeSpaceM.time_step, height]
      have := ihR (bv.rank1 a) (bv.rank1 b); omega
    · simp only [TimeSpaceM.time_bind,
      TimeSpaceM.time_step, height]
      have := ihL (bv.rank0 a) (bv.rank0 b); omega
    · simp [height]

/-- Space bound for `maxInRange`. -/
theorem maxInRange_space (t : WaveletNode) (a b : ℕ) : (maxInRange t a b).space = 1 := by
  induction t generalizing a b with
  | leaf => unfold maxInRange; split_ifs <;> rfl
  | node _ _ _ _ _ _ ihL ihR =>
    unfold maxInRange; dsimp only
    split_ifs <;> simp [ihL, ihR]

private theorem rank0_add_rank1_eq {bv : PackedBitVec} {mid : ℕ} {seq : List ℕ} {pos : ℕ}
    (hpos : pos ≤ seq.length)
    (hr1 : bv.rank1 pos = (seq.take pos).countP (fun v => decide (mid < v)))
    (hr0 : bv.rank0 pos = (seq.take pos).countP (fun v => decide (v ≤ mid))) :
    bv.rank0 pos + bv.rank1 pos = pos := by
  have hnot := list_countP_not (fun v => decide (mid < v)) (seq.take pos)
  have hlen : (seq.take pos).length = pos := List.length_take_of_le hpos
  have hle : (seq.take pos).countP (fun v => decide (mid < v)) ≤ (seq.take pos).length :=
    List.countP_le_length
  rw [hlen] at hle hnot
  have heq : (seq.take pos).countP (fun v => !decide (mid < v)) = bv.rank0 pos := by
    rw [hr0]; congr 1; funext v; by_cases hv : mid < v
    · simp [hv, show ¬v ≤ mid by omega]
    · simp [hv, show v ≤ mid by omega]
  rw [hr1]; omega

private theorem rank01_bounds {bv : PackedBitVec} {seq : List ℕ} {mid a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ seq.length)
    (hr1 : ∀ pos ≤ seq.length, bv.rank1 pos = (seq.take pos).countP (fun v => decide (mid < v)))
    (hr0 : ∀ pos ≤ seq.length, bv.rank0 pos = (seq.take pos).countP (fun v => decide (v ≤ mid))) :
    bv.rank0 a ≤ bv.rank0 b ∧ bv.rank1 a ≤ bv.rank1 b ∧
    bv.rank0 b ≤ (seq.filter (fun v => decide (v ≤ mid))).length ∧
    bv.rank1 b ≤ (seq.filter (fun v => decide (mid < v))).length := by
  have ha : a ≤ seq.length := le_trans hab hb
  exact ⟨by rw [hr0 a ha, hr0 b hb]; exact list_countP_take_mono _ seq hab,
    by rw [hr1 a ha, hr1 b hb]; exact list_countP_take_mono _ seq hab,
    by rw [hr0 b hb]; exact list_countP_take_le_filter_length _ seq b,
    by rw [hr1 b hb]; exact list_countP_take_le_filter_length _ seq b⟩

private theorem not_mem_left_of_rank0_ge {bv : PackedBitVec} {seq : List ℕ} {mid a b x : ℕ}
    (hab : a ≤ b) (hb : b ≤ seq.length)
    (hr0 : ∀ pos ≤ seq.length, bv.rank0 pos = (seq.take pos).countP (fun v => decide (v ≤ mid)))
    (hge : bv.rank0 b ≤ bv.rank0 a) (hx : x ∈ (seq.take b).drop a) (hxm : x ≤ mid) : False := by
  have ha : a ≤ seq.length := le_trans hab hb
  have hsliceL := list_filter_slice (fun v => decide (v ≤ mid)) seq a b hab
  have hbL : bv.rank0 b ≤ (seq.filter (fun v => decide (v ≤ mid))).length := by
    rw [hr0 b hb]; exact list_countP_take_le_filter_length _ seq b
  have hxL : x ∈ ((seq.filter (fun v => decide (v ≤ mid))).take
      (bv.rank0 b)).drop (bv.rank0 a) := by
    rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx, decide_eq_true hxm⟩
  have hlen0 : (((seq.filter (fun v => decide (v ≤ mid))).take
      (bv.rank0 b)).drop (bv.rank0 a)).length = 0 := by
    rw [list_slice_length _ _ _ hbL]; omega
  rw [List.length_eq_zero_iff.mp hlen0] at hxL; exact List.not_mem_nil hxL

private theorem not_mem_right_of_rank1_ge {bv : PackedBitVec} {seq : List ℕ} {mid a b x : ℕ}
    (hab : a ≤ b) (hb : b ≤ seq.length)
    (hr1 : ∀ pos ≤ seq.length, bv.rank1 pos = (seq.take pos).countP (fun v => decide (mid < v)))
    (hge : bv.rank1 b ≤ bv.rank1 a) (hx : x ∈ (seq.take b).drop a) (hxm : mid < x) : False := by
  have ha : a ≤ seq.length := le_trans hab hb
  have hsliceR := list_filter_slice (fun v => decide (mid < v)) seq a b hab
  have hbR : bv.rank1 b ≤ (seq.filter (fun v => decide (mid < v))).length := by
    rw [hr1 b hb]; exact list_countP_take_le_filter_length _ seq b
  have hxR : x ∈ ((seq.filter (fun v => decide (mid < v))).take
      (bv.rank1 b)).drop (bv.rank1 a) := by
    rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx, decide_eq_true hxm⟩
  have hlen0 : (((seq.filter (fun v => decide (mid < v))).take
      (bv.rank1 b)).drop (bv.rank1 a)).length = 0 := by
    rw [list_slice_length _ _ _ hbR]; omega
  rw [List.length_eq_zero_iff.mp hlen0] at hxR; exact List.not_mem_nil hxR

/-- Correctness of `minInRange`. -/
theorem minInRange_spec {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length) :
    (∀ v, (minInRange t a b).ret = some v →
      v ∈ (seq.take b).drop a ∧ ∀ x ∈ (seq.take b).drop a, v ≤ x) ∧
    ((minInRange t a b).ret = none ↔ b ≤ a) := by
  induction t generalizing lo hi seq a b with
  | leaf v len =>
    obtain ⟨rfl, rfl, _, hall⟩ := hwf
    unfold minInRange; by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff, not_le]
      refine ⟨fun w hw => ?_, trivial⟩
      subst hw
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by rw [list_slice_length seq a b hb]; omega)
      have hxEq : x = v := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
      exact ⟨hxEq ▸ hx, fun y hy => by
        have := hall y (List.mem_of_mem_take (List.mem_of_mem_drop hy)); omega⟩
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and,
      true_iff]; omega
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, hltLH, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    have hsliceL := list_filter_slice (fun v => decide (v ≤ (lo' + hi') / 2)) seq a b hab
    have hsliceR := list_filter_slice (fun v => decide ((lo' + hi') / 2 < v)) seq a b hab
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    have hsumA := rank0_add_rank1_eq ha (hr1 a ha) (hr0 a ha)
    have hsumB := rank0_add_rank1_eq hb (hr1 b hb) (hr0 b hb)
    unfold minInRange; dsimp only; by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
      by_cases hLlt : bv.rank0 a < bv.rank0 b
      · simp only [hLlt, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hL1, hL2⟩ := ihL hwfL hmonoL hbL
        refine ⟨fun v hv => ?_, by rw [hL2]; omega⟩
        have ⟨hvMem, hvMin⟩ := hL1 v hv
        rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hvMem
        refine ⟨hvMem.1, fun x hx => ?_⟩
        by_cases hxm : x ≤ (lo' + hi') / 2
        · exact hvMin x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
          decide_eq_true hxm⟩)
        · have := decide_eq_true_eq.mp hvMem.2; omega
      · simp only [hLlt, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hR1, hR2⟩ := ihR hwfR hmonoR hbR
        refine ⟨fun v hv => ?_, by rw [hR2]; omega⟩
        have ⟨hvMem, hvMin⟩ := hR1 v hv
        rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hvMem
        refine ⟨hvMem.1, fun x hx => ?_⟩
        by_cases hxm : (lo' + hi') / 2 < x
        · exact hvMin x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
          decide_eq_true hxm⟩)
        · exact False.elim (not_mem_left_of_rank0_ge hab hb hr0 (by omega) hx (by omega))
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and,
      true_iff]; omega

/-- Correctness of `maxInRange`. -/
theorem maxInRange_spec {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length) :
    (∀ v, (maxInRange t a b).ret = some v →
      v ∈ (seq.take b).drop a ∧ ∀ x ∈ (seq.take b).drop a, x ≤ v) ∧
    ((maxInRange t a b).ret = none ↔ b ≤ a) := by
  induction t generalizing lo hi seq a b with
  | leaf v len =>
    obtain ⟨rfl, rfl, _, hall⟩ := hwf
    unfold maxInRange; by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff, not_le]
      refine ⟨fun w hw => ?_, trivial⟩
      subst hw
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by rw [list_slice_length seq a b hb]; omega)
      have hxEq : x = v := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
      exact ⟨hxEq ▸ hx, fun y hy => by
        have := hall y (List.mem_of_mem_take (List.mem_of_mem_drop hy)); omega⟩
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and,
      true_iff]; omega
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, hltLH, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    have hsliceL := list_filter_slice (fun v => decide (v ≤ (lo' + hi') / 2)) seq a b hab
    have hsliceR := list_filter_slice (fun v => decide ((lo' + hi') / 2 < v)) seq a b hab
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    have hsumA := rank0_add_rank1_eq ha (hr1 a ha) (hr0 a ha)
    have hsumB := rank0_add_rank1_eq hb (hr1 b hb) (hr0 b hb)
    unfold maxInRange; dsimp only; by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
      by_cases hRlt : bv.rank1 a < bv.rank1 b
      · simp only [hRlt, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hR1, hR2⟩ := ihR hwfR hmonoR hbR
        refine ⟨fun v hv => ?_, by rw [hR2]; omega⟩
        have ⟨hvMem, hvMax⟩ := hR1 v hv
        rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hvMem
        refine ⟨hvMem.1, fun x hx => ?_⟩
        by_cases hxm : (lo' + hi') / 2 < x
        · exact hvMax x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
          decide_eq_true hxm⟩)
        · have := decide_eq_true_eq.mp hvMem.2; omega
      · simp only [hRlt, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hL1, hL2⟩ := ihL hwfL hmonoL hbL
        refine ⟨fun v hv => ?_, by rw [hL2]; omega⟩
        have ⟨hvMem, hvMax⟩ := hL1 v hv
        rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hvMem
        refine ⟨hvMem.1, fun x hx => ?_⟩
        by_cases hxm : x ≤ (lo' + hi') / 2
        · exact hvMax x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
          decide_eq_true hxm⟩)
        · exact False.elim (not_mem_right_of_rank1_ge hab hb hr1 (by omega) hx (by omega))
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and,
      true_iff]; omega

private theorem rangeSucc_time_none {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length)
    (hnone : (rangeSucc t k a b).ret = none) :
    (rangeSucc t k a b).time ≤ t.height + 1 := by
  induction t generalizing lo hi seq k a b with
  | leaf => unfold rangeSucc; split_ifs <;> simp [height]
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, _, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    unfold rangeSucc at hnone ⊢; dsimp only at hnone ⊢
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte] at hnone ⊢
      by_cases h2 : k ≤ (lo' + hi') / 2
      · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height] at hnone ⊢
        cases hres : (rangeSucc l k (bv.rank0 a) (bv.rank0 b)).ret with
        | some v => simp [hres] at hnone
        | none =>
          have hih := ihL hwfL hmonoL hbL hres
          dsimp only at hnone ⊢
          by_cases hR : bv.rank1 a < bv.rank1 b
          · simp only [hR, ↓reduceIte] at hnone ⊢
            rw [hres] at hnone; dsimp only at hnone
            exfalso; have := (minInRange_spec hwfR hmonoR hbR).2.mp hnone; omega
          · simp only [hR, ↓reduceIte, TimeSpaceM.time_pure]; omega
      · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height] at hnone ⊢
        have := ihR hwfR hmonoR hbR hnone; omega
    · simp [h1, height]

/-- Time bound for `rangeSucc`: `≤ 2 * height + 2`. -/
theorem rangeSucc_time {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length) :
    (rangeSucc t k a b).time ≤ 2 * t.height + 2 := by
  induction t generalizing lo hi seq k a b with
  | leaf => unfold rangeSucc; split_ifs <;> simp [height]
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, _, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    unfold rangeSucc; dsimp only
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k ≤ (lo' + hi') / 2
      · simp only [h2, ↓reduceIte, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height]
        cases hres : (rangeSucc l k (bv.rank0 a) (bv.rank0 b)).ret with
        | some v =>
          have := ihL hwfL hmonoL hbL (k := k)
          simp only [TimeSpaceM.time_pure]; omega
        | none =>
          have hnoneT := rangeSucc_time_none hwfL hmonoL hbL hres
          dsimp only
          by_cases hR : bv.rank1 a < bv.rank1 b
          · simp only [hR, ↓reduceIte]
            have := minInRange_time r (bv.rank1 a) (bv.rank1 b); omega
          · simp only [hR, ↓reduceIte, TimeSpaceM.time_pure]; omega
      · simp only [h2, ↓reduceIte, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height]
        have := ihR hwfR hmonoR hbR (k := k); omega
    · simp [h1, height]

/-- Space bound for `rangeSucc`: `1`. -/
theorem rangeSucc_space (t : WaveletNode) (k a b : ℕ) : (rangeSucc t k a b).space = 1 := by
  induction t generalizing k a b with
  | leaf => unfold rangeSucc; split_ifs <;> rfl
  | node _ mid _ bv l r ihL ihR =>
    unfold rangeSucc; dsimp only
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k ≤ mid
      · simp only [h2, ↓reduceIte, TimeSpaceM.space_bind,
        TimeSpaceM.space_step, ihL]
        cases (rangeSucc l k (bv.rank0 a) (bv.rank0 b)).ret with
        | some _ => simp
        | none =>
          dsimp only
          by_cases hR : bv.rank1 a < bv.rank1 b
          · simp [hR, minInRange_space]
          · simp [hR]
      · simp [h2, ihR]
    · simp [h1]

/-- Correctness of `rangeSucc`. -/
theorem rangeSucc_spec {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length) :
    (∀ v, (rangeSucc t k a b).ret = some v →
      v ∈ (seq.take b).drop a ∧ k ≤ v ∧ ∀ x ∈ (seq.take b).drop a, k ≤ x → v ≤ x) ∧
    ((rangeSucc t k a b).ret = none ↔ ∀ x ∈ (seq.take b).drop a, x < k) := by
  induction t generalizing lo hi seq k a b with
  | leaf v len =>
    obtain ⟨rfl, rfl, _, hall⟩ := hwf
    unfold rangeSucc; split_ifs with hcond
    · simp only [Option.some.injEq, false_iff]
      refine ⟨fun w hw => ?_, fun hlt => ?_⟩
      · subst hw
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos
          (by rw [list_slice_length seq a b hb]; omega)
        have hxEq : x = v := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
        exact ⟨hxEq ▸ hx, hcond.2, fun y hy _ => by
          have := hall y (List.mem_of_mem_take (List.mem_of_mem_drop hy)); omega⟩
      · obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos
          (by rw [list_slice_length seq a b hb]; omega)
        have := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
        have := hlt x hx; omega
    · refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
      intro x hx
      have := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
      have hlen : 0 < ((seq.take b).drop a).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
      rw [list_slice_length seq a b hb] at hlen; omega
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, _, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    have hsliceL := list_filter_slice (fun v => decide (v ≤ (lo' + hi') / 2)) seq a b hab
    have hsliceR := list_filter_slice (fun v => decide ((lo' + hi') / 2 < v)) seq a b hab
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    unfold rangeSucc; dsimp only; by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]; by_cases hkm : k ≤ (lo' + hi') / 2
      · simp only [hkm, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hL1, hL2⟩ := ihL hwfL hmonoL hbL (k := k)
        cases hres : (rangeSucc l k (bv.rank0 a) (bv.rank0 b)).ret with
        | some v =>
          simp only [TimeSpaceM.ret_pure, Option.some.injEq, reduceCtorEq, false_iff]
          have ⟨hvMem, hkv, hvMin⟩ := hL1 v hres
          rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hvMem
          have hvLeMid : v ≤ (lo' + hi') / 2 := decide_eq_true_eq.mp hvMem.2
          refine ⟨fun w hw => ?_, fun hall => by have := hall v hvMem.1; omega⟩
          subst hw; refine ⟨hvMem.1, hkv, fun x hx hkx => ?_⟩
          by_cases hxm : x ≤ (lo' + hi') / 2
          · exact hvMin x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
            decide_eq_true hxm⟩) hkx
          · omega
        | none =>
          have hLall := hL2.mp hres
          by_cases hRlt : bv.rank1 a < bv.rank1 b
          · simp only [hRlt, ↓reduceIte]
            have ⟨hR1, hR2⟩ := minInRange_spec hwfR hmonoR hbR
            have hRne : (minInRange r (bv.rank1 a) (bv.rank1 b)).ret ≠ none := fun h => by
              have := hR2.mp h; omega
            refine ⟨fun v hv => ?_, ⟨fun h => absurd h hRne, fun hall => ?_⟩⟩
            · have ⟨hvMem, hvMin⟩ := hR1 v hv
              rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hvMem
              have hvGt : (lo' + hi') / 2 < v := decide_eq_true_eq.mp hvMem.2
              refine ⟨hvMem.1, by omega, fun x hx hkx => ?_⟩
              by_cases hxm : (lo' + hi') / 2 < x
              · exact hvMin x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
                decide_eq_true hxm⟩)
              · exfalso
                have hxL : x ∈ ((seq.filter (fun v => decide (v ≤ (lo' + hi') / 2))).take
                    (bv.rank0 b)).drop (bv.rank0 a) := by
                  rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
                    decide_eq_true (by omega)⟩
                have := hLall x hxL; omega
            · exfalso
              obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hRne
              have ⟨hvMem, _⟩ := hR1 v hv
              rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hvMem
              have := decide_eq_true_eq.mp hvMem.2; have := hall v hvMem.1; omega
          · simp only [hRlt, ↓reduceIte, TimeSpaceM.ret_pure]
            refine ⟨fun _ h => by simp at h, iff_of_true trivial ?_⟩
            intro x hx; by_cases hxm : x ≤ (lo' + hi') / 2
            · exact hLall x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
              decide_eq_true hxm⟩)
            · exfalso
              have hxR : x ∈ ((seq.filter (fun v => decide ((lo' + hi') / 2 < v))).take
                  (bv.rank1 b)).drop (bv.rank1 a) := by
                rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
                  decide_eq_true (by omega)⟩
              have hlen0 : (((seq.filter (fun v => decide ((lo' + hi') / 2 < v))).take
                  (bv.rank1 b)).drop (bv.rank1 a)).length = 0 := by
                rw [list_slice_length _ _ _ hbR]; omega
              rw [List.length_eq_zero_iff.mp hlen0] at hxR; exact List.not_mem_nil hxR
      · simp only [hkm, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hR1, hR2⟩ := ihR hwfR hmonoR hbR (k := k)
        refine ⟨fun v hv => ?_, ?_⟩
        · have ⟨hvMem, hkv, hvMin⟩ := hR1 v hv
          rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hvMem
          exact ⟨hvMem.1, hkv, fun x hx hkx =>
            hvMin x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
              decide_eq_true (by omega)⟩) hkx⟩
        · rw [hR2]; constructor
          · intro hRall x hx; by_cases hxm : (lo' + hi') / 2 < x
            · exact hRall x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
              decide_eq_true hxm⟩)
            · omega
          · intro hall x hx
            rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hx; exact hall x hx.1
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, true_iff]
      intro x hx
      have hlen0 : ((seq.take b).drop a).length = 0 := by rw [list_slice_length seq a b hb]; omega
      rw [List.length_eq_zero_iff.mp hlen0] at hx; exact False.elim (List.not_mem_nil hx)

private theorem rangePred_time_none {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length)
    (hnone : (rangePred t k a b).ret = none) :
    (rangePred t k a b).time ≤ t.height + 1 := by
  induction t generalizing lo hi seq k a b with
  | leaf => unfold rangePred; split_ifs <;> simp [height]
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, _, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    unfold rangePred at hnone ⊢; dsimp only at hnone ⊢
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte] at hnone ⊢
      by_cases h2 : (lo' + hi') / 2 < k
      · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height] at hnone ⊢
        cases hres : (rangePred r k (bv.rank1 a) (bv.rank1 b)).ret with
        | some v => simp [hres] at hnone
        | none =>
          have hih := ihR hwfR hmonoR hbR hres
          dsimp only at hnone ⊢
          by_cases hL : bv.rank0 a < bv.rank0 b
          · simp only [hL, ↓reduceIte] at hnone ⊢
            rw [hres] at hnone; dsimp only at hnone
            exfalso; have := (maxInRange_spec hwfL hmonoL hbL).2.mp hnone; omega
          · simp only [hL, ↓reduceIte, TimeSpaceM.time_pure]; omega
      · simp only [h2, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height] at hnone ⊢
        have := ihL hwfL hmonoL hbL hnone; omega
    · simp [h1, height]

/-- Time bound for `rangePred`: `≤ 2 * height + 2`. -/
theorem rangePred_time {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length) :
    (rangePred t k a b).time ≤ 2 * t.height + 2 := by
  induction t generalizing lo hi seq k a b with
  | leaf => unfold rangePred; split_ifs <;> simp [height]
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, _, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    unfold rangePred; dsimp only
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (lo' + hi') / 2 < k
      · simp only [h2, ↓reduceIte, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height]
        cases hres : (rangePred r k (bv.rank1 a) (bv.rank1 b)).ret with
        | some v =>
          have := ihR hwfR hmonoR hbR (k := k)
          simp only [TimeSpaceM.time_pure]; omega
        | none =>
          have hnoneT := rangePred_time_none hwfR hmonoR hbR hres
          dsimp only
          by_cases hL : bv.rank0 a < bv.rank0 b
          · simp only [hL, ↓reduceIte]
            have := maxInRange_time l (bv.rank0 a) (bv.rank0 b); omega
          · simp only [hL, ↓reduceIte, TimeSpaceM.time_pure]; omega
      · simp only [h2, ↓reduceIte, TimeSpaceM.time_bind,
        TimeSpaceM.time_step, height]
        have := ihL hwfL hmonoL hbL (k := k); omega
    · simp [h1, height]

/-- Space bound for `rangePred`: `1`. -/
theorem rangePred_space (t : WaveletNode) (k a b : ℕ) : (rangePred t k a b).space = 1 := by
  induction t generalizing k a b with
  | leaf => unfold rangePred; split_ifs <;> rfl
  | node _ mid _ bv l r ihL ihR =>
    unfold rangePred; dsimp only
    by_cases h1 : a < b
    · simp only [h1, ↓reduceIte]
      by_cases h2 : mid < k
      · simp only [h2, ↓reduceIte, TimeSpaceM.space_bind,
        TimeSpaceM.space_step, ihR]
        cases (rangePred r k (bv.rank1 a) (bv.rank1 b)).ret with
        | some _ => simp
        | none =>
          dsimp only
          by_cases hL : bv.rank0 a < bv.rank0 b
          · simp [hL, maxInRange_space]
          · simp [hL]
      · simp [h2, ihL]
    · simp [h1]

/-- Correctness of `rangePred`. -/
theorem rangePred_spec {t : WaveletNode} {lo hi : ℕ} {seq : List ℕ}
    (hwf : t.WF lo hi seq) {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ seq.length) :
    (∀ v, (rangePred t k a b).ret = some v →
      v ∈ (seq.take b).drop a ∧ v ≤ k ∧ ∀ x ∈ (seq.take b).drop a, x ≤ k → x ≤ v) ∧
    ((rangePred t k a b).ret = none ↔ ∀ x ∈ (seq.take b).drop a, k < x) := by
  induction t generalizing lo hi seq k a b with
  | leaf v len =>
    obtain ⟨rfl, rfl, _, hall⟩ := hwf
    unfold rangePred; split_ifs with hcond
    · simp only [Option.some.injEq, false_iff]
      refine ⟨fun w hw => ?_, fun hlt => ?_⟩
      · subst hw
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos
          (by rw [list_slice_length seq a b hb]; omega)
        have hxEq : x = v := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
        exact ⟨hxEq ▸ hx, hcond.2, fun y hy _ => by
          have := hall y (List.mem_of_mem_take (List.mem_of_mem_drop hy)); omega⟩
      · obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos
          (by rw [list_slice_length seq a b hb]; omega)
        have := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
        have := hlt x hx; omega
    · refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
      intro x hx
      have := hall x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
      have hlen : 0 < ((seq.take b).drop a).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
      rw [list_slice_length seq a b hb] at hlen; omega
  | node lo' mid hi' bv l r ihL ihR =>
    obtain ⟨rfl, rfl, _, rfl, _, hr1, hr0, hwfL, hwfR⟩ := hwf
    have ha : a ≤ seq.length := le_trans hab hb
    have hsliceL := list_filter_slice (fun v => decide (v ≤ (lo' + hi') / 2)) seq a b hab
    have hsliceR := list_filter_slice (fun v => decide ((lo' + hi') / 2 < v)) seq a b hab
    obtain ⟨hmonoL, hmonoR, hbL, hbR⟩ := rank01_bounds hab hb hr1 hr0
    unfold rangePred; dsimp only; by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]; by_cases hkm : (lo' + hi') / 2 < k
      · simp only [hkm, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hR1, hR2⟩ := ihR hwfR hmonoR hbR (k := k)
        cases hres : (rangePred r k (bv.rank1 a) (bv.rank1 b)).ret with
        | some v =>
          simp only [TimeSpaceM.ret_pure, Option.some.injEq, reduceCtorEq, false_iff]
          have ⟨hvMem, hvk, hvMax⟩ := hR1 v hres
          rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter] at hvMem
          have hvGtMid : (lo' + hi') / 2 < v := decide_eq_true_eq.mp hvMem.2
          refine ⟨fun w hw => ?_, fun hall => by have := hall v hvMem.1; omega⟩
          subst hw; refine ⟨hvMem.1, hvk, fun x hx hxk => ?_⟩
          by_cases hxm : (lo' + hi') / 2 < x
          · exact hvMax x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
            decide_eq_true hxm⟩) hxk
          · omega
        | none =>
          have hRall := hR2.mp hres
          by_cases hLlt : bv.rank0 a < bv.rank0 b
          · simp only [hLlt, ↓reduceIte]
            have ⟨hL1, hL2⟩ := maxInRange_spec hwfL hmonoL hbL
            have hLne : (maxInRange l (bv.rank0 a) (bv.rank0 b)).ret ≠ none := fun h => by
              have := hL2.mp h; omega
            refine ⟨fun v hv => ?_, ⟨fun h => absurd h hLne, fun hall => ?_⟩⟩
            · have ⟨hvMem, hvMax⟩ := hL1 v hv
              rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hvMem
              have hvLe : v ≤ (lo' + hi') / 2 := decide_eq_true_eq.mp hvMem.2
              refine ⟨hvMem.1, by omega, fun x hx hxk => ?_⟩
              by_cases hxm : x ≤ (lo' + hi') / 2
              · exact hvMax x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
                decide_eq_true hxm⟩)
              · exfalso
                have hxR : x ∈ ((seq.filter (fun v => decide ((lo' + hi') / 2 < v))).take
                    (bv.rank1 b)).drop (bv.rank1 a) := by
                  rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
                    decide_eq_true (by omega)⟩
                have := hRall x hxR; omega
            · exfalso
              obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hLne
              have ⟨hvMem, _⟩ := hL1 v hv
              rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hvMem
              have := decide_eq_true_eq.mp hvMem.2; have := hall v hvMem.1; omega
          · simp only [hLlt, ↓reduceIte, TimeSpaceM.ret_pure]
            refine ⟨fun _ h => by simp at h, iff_of_true trivial ?_⟩
            intro x hx; by_cases hxm : (lo' + hi') / 2 < x
            · exact hRall x (by rw [hr1 a ha, hr1 b hb, ← hsliceR, List.mem_filter]; exact ⟨hx,
              decide_eq_true hxm⟩)
            · exfalso
              have hxL : x ∈ ((seq.filter (fun v => decide (v ≤ (lo' + hi') / 2))).take
                  (bv.rank0 b)).drop (bv.rank0 a) := by
                rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
                  decide_eq_true (by omega)⟩
              have hlen0 : (((seq.filter (fun v => decide (v ≤ (lo' + hi') / 2))).take
                  (bv.rank0 b)).drop (bv.rank0 a)).length = 0 := by
                rw [list_slice_length _ _ _ hbL]; omega
              rw [List.length_eq_zero_iff.mp hlen0] at hxL; exact List.not_mem_nil hxL
      · simp only [hkm, ↓reduceIte, TimeSpaceM.ret_bind]
        have ⟨hL1, hL2⟩ := ihL hwfL hmonoL hbL (k := k)
        refine ⟨fun v hv => ?_, ?_⟩
        · have ⟨hvMem, hvk, hvMax⟩ := hL1 v hv
          rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hvMem
          exact ⟨hvMem.1, hvk, fun x hx hxk =>
            hvMax x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
              decide_eq_true (by omega)⟩) hxk⟩
        · rw [hL2]; constructor
          · intro hLall x hx; by_cases hxm : x ≤ (lo' + hi') / 2
            · exact hLall x (by rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter]; exact ⟨hx,
              decide_eq_true hxm⟩)
            · omega
          · intro hall x hx
            rw [hr0 a ha, hr0 b hb, ← hsliceL, List.mem_filter] at hx; exact hall x hx.1
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_implies, implies_true, true_and, true_iff]
      intro x hx
      have hlen0 : ((seq.take b).drop a).length = 0 := by rw [list_slice_length seq a b hb]; omega
      rw [List.length_eq_zero_iff.mp hlen0] at hx; exact False.elim (List.not_mem_nil hx)

/-- On an empty slice `b ≤ a`, `rangeSucc` returns `none`. -/
theorem rangeSucc_ret_of_ge (t : WaveletNode) (k : ℕ) {a b : ℕ} (h : b ≤ a) :
    (rangeSucc t k a b).ret = none := by
  cases t with
  | leaf v _ => unfold rangeSucc; simp [show ¬(a < b ∧ k ≤ v) by omega]
  | node => unfold rangeSucc; simp [show ¬a < b by omega]

/-- On an empty slice `b ≤ a`, `rangeSucc` takes `1` step. -/
theorem rangeSucc_time_of_ge (t : WaveletNode) (k : ℕ) {a b : ℕ} (h : b ≤ a) :
    (rangeSucc t k a b).time = 1 := by
  cases t with
  | leaf v _ => unfold rangeSucc; simp [show ¬(a < b ∧ k ≤ v) by omega]
  | node => unfold rangeSucc; simp [show ¬a < b by omega]

/-- On an empty slice `b ≤ a`, `rangePred` returns `none`. -/
theorem rangePred_ret_of_ge (t : WaveletNode) (k : ℕ) {a b : ℕ} (h : b ≤ a) :
    (rangePred t k a b).ret = none := by
  cases t with
  | leaf v _ => unfold rangePred; simp [show ¬(a < b ∧ v ≤ k) by omega]
  | node => unfold rangePred; simp [show ¬a < b by omega]

/-- On an empty slice `b ≤ a`, `rangePred` takes `1` step. -/
theorem rangePred_time_of_ge (t : WaveletNode) (k : ℕ) {a b : ℕ} (h : b ≤ a) :
    (rangePred t k a b).time = 1 := by
  cases t with
  | leaf v _ => unfold rangePred; simp [show ¬(a < b ∧ v ≤ k) by omega]
  | node => unfold rangePred; simp [show ¬a < b by omega]

end WaveletNode

end Papers.arxiv_1811_06217
