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

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Subset Ranking and Chunked Doubly-Linked Choice Dictionary

This module provides two self-contained building blocks used in Section 3.2 (Theorem 3) of
Kammer and Sajenko (`arXiv:1803.09675`):
1. Exact computable combinatorial ranking/unranking (`rankSubset`, `unrankSubset`, `weightVecEquiv`)
   bijecting weight-`k` Boolean vectors of length `N` with `Fin (N.choose k)`.
2. A doubly-linked chunked choice dictionary (`ChoiceDict`) on `len` bits grouped into
   `chunkBits`-bit words, supporting worst-case `O(1)` `setBit`/`clearBit`/`testBit`,
   `O(popcount + 1)` `iterateOnes`, and `len + O((len / chunkBits) * log(len / chunkBits))` bits.

## Main definitions

* `weightVec`, `rankSubset`, `unrankSubset`, `weightVecEquiv`: combinatorial subset encoding.
* `ChoiceDict`, `ChoiceDict.empty`, `ChoiceDict.testBit`, `ChoiceDict.setBit`,
  `ChoiceDict.clearBit`, `ChoiceDict.iterateOnes`, `ChoiceDict.bitSize`, `ChoiceDict.Inv`.

## Main results

* `rankSubset_lt`, `unrankSubset_rankSubset`, `unrankSubset_spec`, `card_weightVec`.
* `ChoiceDict.inv_empty`, `ChoiceDict.setBit_inv`, `ChoiceDict.clearBit_inv`,
  `ChoiceDict.iterateOnes_spec`, `ChoiceDict.active_length_le_popcount`, `ChoiceDict.bitSize_le`.
-/

public section

namespace Papers.arxiv_1803_09675

/-! ## Section 1: Exact Combinatorial Subset Ranking and Unranking -/

/-- Hamming weight of a Boolean vector `f : Fin N → Bool`. -/
def weightVec : {N : ℕ} → (Fin N → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + weightVec (f ∘ Fin.succ)

/-- Lexicographic combinatorial rank of `f : Fin N → Bool` among all length-`N` vectors of the
same Hamming weight `weightVec f`. -/
def rankSubset : {N : ℕ} → (Fin N → Bool) → ℕ
  | 0, _ => 0
  | N + 1, f =>
    if f 0 then
      rankSubset (f ∘ Fin.succ)
    else
      let k := weightVec (f ∘ Fin.succ)
      if k = 0 then 0 else N.choose (k - 1) + rankSubset (f ∘ Fin.succ)

/-- Inverse of `rankSubset`: decodes `r < N.choose k` into the unique weight-`k` vector. -/
def unrankSubset : (N k r : ℕ) → Fin N → Bool
  | 0, _, _ => fun i => Fin.elim0 i
  | N + 1, k, r =>
    if k = 0 then
      fun _ => false
    else if r < N.choose (k - 1) then
      Fin.cases true (unrankSubset N (k - 1) r)
    else
      Fin.cases false (unrankSubset N k (r - N.choose (k - 1)))

/-- `weightVec f` equals the cardinality of `{i : Fin N | f i = true}`. -/
theorem weightVec_eq_card_filter : ∀ {N : ℕ} (f : Fin N → Bool),
    weightVec f = (Finset.univ.filter fun i : Fin N => f i = true).card
  | 0, _ => by simp [weightVec]
  | N + 1, f => by
    unfold weightVec
    rw [weightVec_eq_card_filter (f ∘ Fin.succ)]
    have hdisj : Finset.univ.filter (fun i : Fin (N + 1) => f i = true) =
        (if f 0 then {(0 : Fin (N + 1))} else ∅) ∪
          (Finset.univ.filter (fun j : Fin N => f j.succ = true)).map
            ⟨Fin.succ, Fin.succ_injective N⟩ := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · cases h0 : f 0 <;> simp [h0]
      · cases f 0 <;> simp [Fin.succ_ne_zero]
    rw [hdisj, Finset.card_union_of_disjoint, Finset.card_map]
    · cases f 0 <;> simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      cases h0 : f 0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty] at hx1
      · simp only [h0, ↓reduceIte, Finset.mem_singleton] at hx1
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx2
        obtain ⟨j, _, hEq⟩ := hx2
        exact Fin.succ_ne_zero j (hEq.trans hx1)

/-- `weightVec f` never exceeds `N`. -/
theorem weightVec_le : ∀ {N : ℕ} (f : Fin N → Bool), weightVec f ≤ N
  | 0, _ => le_rfl
  | _ + 1, f => by
    have ih := weightVec_le (f ∘ Fin.succ)
    unfold weightVec; cases f 0 <;> simp <;> omega

/-- `rankSubset f < N.choose (weightVec f)`. -/
theorem rankSubset_lt : ∀ {N : ℕ} (f : Fin N → Bool), rankSubset f < N.choose (weightVec f)
  | 0, _ => by simp [rankSubset, weightVec]
  | N + 1, f => by
    have ih := rankSubset_lt (f ∘ Fin.succ)
    rw [rankSubset, weightVec]
    dsimp only
    cases h0 : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      set k := weightVec (f ∘ Fin.succ)
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, Nat.choose_zero_right]; omega
      · simp only [hk, ↓reduceIte]
        have hk1 : k = (k - 1) + 1 := by omega
        have hch : (N + 1).choose k = N.choose (k - 1) + N.choose k := by
          conv_lhs => rw [hk1]
          rw [Nat.choose_succ_succ', ← hk1]
        omega
    · simp only [↓reduceIte]
      set k := weightVec (f ∘ Fin.succ)
      have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [h1, Nat.choose_succ_succ']
      omega

private theorem weightVec_eq_zero_iff : ∀ {M : ℕ} (g : Fin M → Bool),
    weightVec g = 0 → ∀ x, g x = false
  | 0, _, _, x => Fin.elim0 x
  | M + 1, g, hg, x => by
    unfold weightVec at hg
    cases hg0 : g 0 with
    | true => simp [hg0] at hg
    | false =>
      simp only [hg0, Bool.false_eq_true, ↓reduceIte, zero_add] at hg
      exact Fin.cases hg0 (weightVec_eq_zero_iff (g ∘ Fin.succ) hg) x

/-- `unrankSubset` is a left inverse to `rankSubset`. -/
theorem unrankSubset_rankSubset : ∀ {N : ℕ} (f : Fin N → Bool),
    unrankSubset N (weightVec f) (rankSubset f) = f
  | 0, f => by funext i; exact Fin.elim0 i
  | N + 1, f => by
    have ih := unrankSubset_rankSubset (f ∘ Fin.succ)
    have hlt := rankSubset_lt (f ∘ Fin.succ)
    rw [unrankSubset, rankSubset, weightVec]
    dsimp only
    cases h0 : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      set k := weightVec (f ∘ Fin.succ)
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        funext i
        exact Fin.cases (by simpa using h0.symm)
          (fun j => (weightVec_eq_zero_iff (f ∘ Fin.succ) hk j).symm) i
      · simp only [hk, ↓reduceIte]
        have hge : ¬ (N.choose (k - 1) + rankSubset (f ∘ Fin.succ) < N.choose (k - 1)) := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [ih]
        funext i
        exact Fin.cases (by simpa using h0.symm) (fun _ => rfl) i
    · simp only [↓reduceIte]
      have hne : 1 + weightVec (f ∘ Fin.succ) ≠ 0 := by omega
      have hsub : 1 + weightVec (f ∘ Fin.succ) - 1 = weightVec (f ∘ Fin.succ) := by omega
      simp only [hne, ↓reduceIte, hsub, hlt]
      rw [ih]
      funext i
      exact Fin.cases (by simpa using h0.symm) (fun _ => rfl) i

/-- `weightVec` of the all-false vector is `0`. -/
theorem weightVec_false : ∀ N, weightVec (fun _ : Fin N => false) = 0
  | 0 => rfl
  | N + 1 => by unfold weightVec; simp [Function.comp_def, weightVec_false N]

/-- `rankSubset` of the all-false vector is `0`. -/
theorem rankSubset_false : ∀ N, rankSubset (fun _ : Fin N => false) = 0
  | 0 => rfl
  | N + 1 => by unfold rankSubset; simp [Function.comp_def, weightVec_false]

/-- `unrankSubset N k r` has Hamming weight `k` and rank `r` whenever `r < N.choose k`. -/
theorem unrankSubset_spec : ∀ {N k r : ℕ}, r < N.choose k →
    weightVec (unrankSubset N k r) = k ∧ rankSubset (unrankSubset N k r) = r
  | 0, k, r, hr => by
    cases k with
    | zero => simp only [Nat.choose_zero_right] at hr; exact ⟨rfl, by unfold rankSubset; omega⟩
    | succ k' => simp at hr
  | N + 1, k, r, hr => by
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      unfold unrankSubset; simp only [↓reduceIte]
      exact ⟨weightVec_false (N + 1), rankSubset_false (N + 1)⟩
    | succ k' =>
      rw [Nat.choose_succ_succ'] at hr
      unfold unrankSubset
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hlt : r < N.choose k'
      · simp only [hlt, ↓reduceIte]
        have ⟨hw, hrk⟩ := unrankSubset_spec hlt
        have hc : Fin.cases true (unrankSubset N k' r) ∘ Fin.succ = unrankSubset N k' r := by
          funext j; rfl
        exact ⟨by unfold weightVec; simp only [Fin.cases_zero, ↓reduceIte, hc, hw]; omega,
          by unfold rankSubset; simp only [Fin.cases_zero, ↓reduceIte, hc, hrk]⟩
      · simp only [hlt, ↓reduceIte]
        have hr' : r - N.choose k' < N.choose (k' + 1) := by omega
        have ⟨hw, hrk⟩ := unrankSubset_spec hr'
        have hc : Fin.cases false (unrankSubset N (k' + 1) (r - N.choose k')) ∘ Fin.succ =
            unrankSubset N (k' + 1) (r - N.choose k') := by funext j; rfl
        constructor
        · unfold weightVec
          simp only [Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, zero_add, hc, hw]
        · unfold rankSubset
          simp only [Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, hc, hw, Nat.succ_ne_zero,
            Nat.add_sub_cancel, hrk]
          exact Nat.add_sub_of_le (Nat.le_of_not_lt hlt)

/-- Explicit computable equivalence between weight-`k` vectors of length `N` and
`Fin (N.choose k)`. -/
def weightVecEquiv (N k : ℕ) : { f : Fin N → Bool // weightVec f = k } ≃ Fin (N.choose k) where
  toFun p := ⟨rankSubset p.1, by have h := rankSubset_lt p.1; rw [p.2] at h; exact h⟩
  invFun r := ⟨unrankSubset N k r.val, (unrankSubset_spec r.isLt).1⟩
  left_inv p := by
    rcases p with ⟨f, hf⟩
    apply Subtype.ext
    dsimp only
    rw [← hf]
    exact unrankSubset_rankSubset f
  right_inv r := Fin.ext (unrankSubset_spec r.isLt).2

/-- The number of length-`N` Boolean vectors of Hamming weight `k` is `N.choose k`. -/
theorem card_weightVec (N k : ℕ) :
    Fintype.card { f : Fin N → Bool // weightVec f = k } = N.choose k := by
  rw [Fintype.card_congr (weightVecEquiv N k), Fintype.card_fin]

/-! ## Section 2: Doubly-Linked Chunked Choice Dictionary -/

/-- Number of `chunkBits`-bit chunks covering `len` bits (`chunkBits ≥ 1`). -/
@[expose] def cdNumChunks (len chunkBits : ℕ) : ℕ :=
  (len + chunkBits - 1) / chunkBits

/-- Doubly-linked chunked choice dictionary on `len` bits grouped into `chunkBits`-bit words.
Nonzero chunks are linked in a doubly-linked list via `head`, `prev`, `next` (`0` = null,
`c + 1` = chunk index `c`), giving worst-case `O(1)` `setBit`/`clearBit`/`testBit` and
`O(popcount + 1)` `iterateOnes`. -/
@[ext]
structure ChoiceDict (len chunkBits : ℕ) where
  /-- Bitmask stored in chunk `c` (`< 2 ^ chunkBits`). -/
  chunks : ℕ → ℕ
  /-- Head of the doubly-linked nonzero-chunk list (`0` = empty, `c + 1` = chunk `c`). -/
  head : ℕ
  /-- Predecessor pointer for chunk `c` (`0` = null, `p + 1` = chunk `p`). -/
  prev : ℕ → ℕ
  /-- Successor pointer for chunk `c` (`0` = null, `q + 1` = chunk `q`). -/
  next : ℕ → ℕ
  /-- Total number of `1`-bits across all chunks. -/
  popcount : ℕ

/-- Bit footprint of `ChoiceDict len chunkBits`: `len` data bits plus doubly-linked pointers
(`2 * ptrBits` bits per chunk plus `ptrBits` for `head`, where `ptrBits = clog 2 (numChunks + 1)`).
-/
@[expose] def ChoiceDict.bitSize (len chunkBits : ℕ) : ℕ :=
  let numC := cdNumChunks len chunkBits
  let ptrBits := Nat.clog 2 (numC + 1)
  len + (2 * ptrBits + 1) * numC + ptrBits

/-- Empty choice dictionary (`O(1)` initializable via Katoh–Goto / Theorem 2). -/
def ChoiceDict.empty (len chunkBits : ℕ) : ChoiceDict len chunkBits :=
  ⟨fun _ => 0, 0, fun _ => 0, fun _ => 0, 0⟩

/-- Test bit `i < len` in `O(1)` (1 chunk lookup). -/
@[expose] def ChoiceDict.testBit {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) (i : ℕ) :
    Bool :=
  (cd.chunks (i / chunkBits)).testBit (i % chunkBits)

/-- Prepend chunk `c` to the doubly-linked list of nonzero chunks (`O(1)`). -/
def ChoiceDict.linkChunk {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) (c : ℕ) :
    ChoiceDict len chunkBits :=
  let oldH := cd.head
  let prev1 := Function.update cd.prev c 0
  let prev2 := if oldH = 0 then prev1 else Function.update prev1 (oldH - 1) (c + 1)
  let next1 := Function.update cd.next c oldH
  { cd with head := c + 1, prev := prev2, next := next1 }

/-- Unlink chunk `c` from the doubly-linked list of nonzero chunks (`O(1)`). -/
def ChoiceDict.unlinkChunk {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) (c : ℕ) :
    ChoiceDict len chunkBits :=
  let p := cd.prev c
  let nx := cd.next c
  let head' := if p = 0 then nx else cd.head
  let next' := if p = 0 then cd.next else Function.update cd.next (p - 1) nx
  let prev' := if nx = 0 then cd.prev else Function.update cd.prev (nx - 1) p
  { cd with head := head', prev := prev', next := next' }

/-- Set bit `i < len` to `1` in worst-case `O(1)`. -/
def ChoiceDict.setBit {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) (i : ℕ) :
    ChoiceDict len chunkBits :=
  let c := i / chunkBits
  let o := i % chunkBits
  let w := cd.chunks c
  if w.testBit o then cd
  else
    let w' := w ||| (1 <<< o)
    let cd1 := { cd with chunks := Function.update cd.chunks c w', popcount := cd.popcount + 1 }
    if w = 0 then cd1.linkChunk c else cd1

/-- Clear bit `i < len` to `0` in worst-case `O(1)`. -/
def ChoiceDict.clearBit {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) (i : ℕ) :
    ChoiceDict len chunkBits :=
  let c := i / chunkBits
  let o := i % chunkBits
  let w := cd.chunks c
  if !w.testBit o then cd
  else
    let w' := w &&& (w ^^^ (1 <<< o))
    let cd1 := { cd with chunks := Function.update cd.chunks c w', popcount := cd.popcount - 1 }
    if w' = 0 then cd1.unlinkChunk c else cd1

/-- Extract all set bit positions from a single nonzero chunk `w` (`O(popcount(w))` steps via
repeated lowest-set-bit extraction `x &&& (x - 1)`). -/
def extractChunkBits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, w =>
    if w = 0 then []
    else
      let lsb := w &&& (w - 1)
      let bitVal := w - lsb
      (base + bitVal.log2) :: extractChunkBits base fuel lsb

/-- Walk the doubly-linked list of nonzero chunks (`O(#nonzero chunks)` steps). -/
def ChoiceDict.walkChunks {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) :
    ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, cur + 1 => cur :: cd.walkChunks fuel (cd.next cur)

/-- Iterate over all set bits of `cd` by walking ONLY nonzero chunks and extracting set bits from
each (`O(popcount + 1)` total Word-RAM steps). -/
def ChoiceDict.iterateOnes {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) : List ℕ :=
  (cd.walkChunks (cdNumChunks len chunkBits) cd.head).flatMap fun c =>
    extractChunkBits (c * chunkBits) chunkBits (cd.chunks c)

/-- Number of set bits in the low `B` bits of `w`. -/
def chunkPopcount (B w : ℕ) : ℕ :=
  ((Finset.range B).filter (fun o => w.testBit o)).card

/-- Representation invariant for `ChoiceDict` faithfully modeling `bits : Fin len → Bool` with
exact active-chunk doubly-linked list `activeList`. -/
def ChoiceDict.Inv {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits)
    (bits : Fin len → Bool) (activeList : List ℕ) : Prop :=
  (∀ c < cdNumChunks len chunkBits, cd.chunks c < 2 ^ chunkBits) ∧
  (∀ i : Fin len, cd.testBit i.val = bits i) ∧
  (∀ c < cdNumChunks len chunkBits, ∀ o < chunkBits, len ≤ c * chunkBits + o →
    (cd.chunks c).testBit o = false) ∧
  cd.popcount = weightVec bits ∧
  activeList.Nodup ∧
  (∀ c ∈ activeList, c < cdNumChunks len chunkBits) ∧
  (∀ c < cdNumChunks len chunkBits, c ∈ activeList ↔ cd.chunks c ≠ 0) ∧
  (match activeList with
   | [] => cd.head = 0
   | h :: _ => cd.head = h + 1 ∧ cd.prev h = 0) ∧
  (∀ i (hi : i + 1 < activeList.length),
    let a := activeList[i]'(by omega)
    let b := activeList[i + 1]'hi
    cd.next a = b + 1 ∧ cd.prev b = a + 1) ∧
  (∀ hne : activeList ≠ [], cd.next (activeList.getLast hne) = 0)

private theorem testBit_log2_self {w : ℕ} (hw : w ≠ 0) : w.testBit w.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ w.log2 ≤ w := Nat.log2_self_le hw
  have h2 : w < 2 ^ (w.log2 + 1) := (Nat.log2_lt hw).mp (Nat.lt_succ_self _)
  have hdiv : w / 2 ^ w.log2 = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ] at h2; linarith)
  simp [hdiv]

private theorem testBit_false_of_lt_two_pow {w k : ℕ} (h : w < 2 ^ k) : w.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; decide

private theorem testBit_or_one_shift {w o j : ℕ} :
    (w ||| (1 <<< o)).testBit j = (w.testBit j || decide (j = o)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : j = o
  · subst h; simp
  · have hne : o ≠ j := fun e => h e.symm
    simp [h, hne]

private theorem testBit_clear_bit {w o j : ℕ} (hset : w.testBit o = true) :
    (w &&& (w ^^^ (1 <<< o))).testBit j = (if j = o then false else w.testBit j) := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : j = o
  · subst h; simp [hset]
  · have hne : o ≠ j := fun e => h e.symm
    simp [h, hne]

private theorem two_pow_or_lt {w o B : ℕ} (hw : w < 2 ^ B) (ho : o < B) :
    (w ||| (1 <<< o)) < 2 ^ B := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.or_lt_two_pow hw (Nat.pow_lt_pow_right (by decide) ho)

private theorem clear_bit_lt {w o B : ℕ} (hw : w < 2 ^ B) :
    (w &&& (w ^^^ (1 <<< o))) < 2 ^ B :=
  lt_of_le_of_lt Nat.and_le_left hw

private theorem testBit_eq_true_of_ne_zero {w B : ℕ} (hw : w < 2 ^ B) (hne : w ≠ 0) :
    ∃ o < B, w.testBit o = true :=
  ⟨w.log2, (Nat.log2_lt hne).mpr hw, testBit_log2_self hne⟩

private theorem lsb_clear_spec {w : ℕ} (hw : w ≠ 0) :
    let lsb := w &&& (w - 1)
    let b := (w - lsb).log2
    lsb < w ∧
    w.testBit b = true ∧
    (∀ j, lsb.testBit j = (if j = b then false else w.testBit j)) := by
  have hex : ∃ b, w.testBit b = true := ⟨w.log2, testBit_log2_self hw⟩
  classical
  let b := Nat.find hex
  have hb_set : w.testBit b = true := Nat.find_spec hex
  have hb_min : ∀ j < b, w.testBit j = false := fun j hj => by
    cases h : w.testBit j
    · rfl
    · exact absurd h (by simpa using Nat.find_min hex hj)
  have hdiv : 2 ^ b ∣ w := by
    have hmod : w % 2 ^ b = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < b
      · simp [hj, hb_min j hj]
      · simp [hj]
    exact Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨q, hq⟩ := hdiv
  have hq_odd : q % 2 = 1 := by
    have := hb_set
    rw [hq, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)] at this
    simpa using this
  have hq_pos : 0 < q := by omega
  have hwm1 : w - 1 = 2 ^ b * (q - 1) + (2 ^ b - 1) := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 2 ^ b ≤ 2 ^ b * q := Nat.le_mul_of_pos_right _ hq_pos
    have hmul : 2 ^ b * (q - 1) = 2 ^ b * q - 2 ^ b := by rw [Nat.mul_sub, Nat.mul_one]
    rw [hq, hmul]; omega
  have hsub_bit : ∀ j, (w - 1).testBit j =
      if j < b then true else if j = b then false else w.testBit j := fun j => by
    by_cases hj : j < b
    · simp only [hj, ↓reduceIte]
      have h2 : (w - 1) % 2 ^ b = 2 ^ b - 1 := by
        rw [hwm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos)]
      have htb := congrArg (fun x : ℕ => x.testBit j) h2
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
        Nat.testBit_two_pow_sub_one] at htb
      simpa [hj] using htb
    · have hj_ge : b ≤ j := by omega
      have hdiv_eq : (w - 1) / 2 ^ b = q - 1 := by
        rw [hwm1, Nat.mul_add_div (Nat.two_pow_pos b),
          Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos), add_zero]
      have hw_div : w / 2 ^ b = q := by
        rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
      have hbit_shift : ∀ x, x.testBit j = (x / 2 ^ b).testBit (j - b) := fun x => by
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hj_ge]
      rw [hbit_shift (w - 1), hdiv_eq, hbit_shift w, hw_div]
      by_cases hjb : j = b
      · subst hjb; simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
        have : (q - 1) % 2 = 0 := by omega
        simp [this]
      · simp only [hj, hjb, ↓reduceIte]
        have hstep : ∀ x, x.testBit (j - b) = (x / 2).testBit (j - b - 1) := fun x => by
          rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.testBit_div_two_pow,
            show j - b - 1 + 1 = j - b by omega]
        have hq_even : (q - 1) / 2 = q / 2 := by omega
        rw [hstep (q - 1), hq_even, ← hstep q]
  have hand_bit : ∀ j, (w &&& (w - 1)).testBit j = if j = b then false else w.testBit j := by
    intro j
    rw [Nat.testBit_and, hsub_bit j]
    by_cases hj : j < b
    · simp only [hj, ↓reduceIte, Bool.and_true]
      have hne : j ≠ b := by omega
      simp [hne]
    · by_cases hjb : j = b
      · subst hjb; simp
      · simp [hj, hjb]
  have hand_eq : w &&& (w - 1) = 2 ^ b * (q - 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [hand_bit j]
    by_cases hj : j < b
    · have hne : j ≠ b := by omega
      simp only [hne, ↓reduceIte, hb_min j hj]
      have hmod : (2 ^ b * (q - 1)) % 2 ^ b = 0 := Nat.mul_mod_right _ _
      have := congrArg (fun x : ℕ => x.testBit j) hmod
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.zero_testBit] at this
      exact this.symm
    · have hj_ge : b ≤ j := by omega
      have hbit_shift : ∀ x, x.testBit j = (x / 2 ^ b).testBit (j - b) := fun x => by
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hj_ge]
      rw [hbit_shift (2 ^ b * (q - 1)), Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
      by_cases hjb : j = b
      · subst hjb; simp only [↓reduceIte, Nat.sub_self, Nat.testBit_zero]
        have : (q - 1) % 2 = 0 := by omega
        simp [this]
      · simp only [hjb, ↓reduceIte]
        rw [hbit_shift w, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
        have hstep : ∀ x, x.testBit (j - b) = (x / 2).testBit (j - b - 1) := fun x => by
          rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.testBit_div_two_pow,
            show j - b - 1 + 1 = j - b by omega]
        have hq_even : (q - 1) / 2 = q / 2 := by omega
        rw [hstep (q - 1), hq_even, ← hstep q]
  have hdiff : w - (w &&& (w - 1)) = 2 ^ b := by
    rw [hand_eq, hq, ← Nat.mul_sub]
    have : q - (q - 1) = 1 := by omega
    rw [this, Nat.mul_one]
  have hlt : w &&& (w - 1) < w := by
    rw [hand_eq, hq]
    have hmul : 2 ^ b * (q - 1) + 2 ^ b = 2 ^ b * q := by
      rw [Nat.mul_sub, Nat.mul_one]
      have : 2 ^ b ≤ 2 ^ b * q := Nat.le_mul_of_pos_right _ hq_pos
      omega
    have := Nat.two_pow_pos b
    omega
  dsimp only
  rw [hdiff, Nat.log2_two_pow]
  exact ⟨hlt, hb_set, hand_bit⟩

private theorem chunkPopcount_le (B w : ℕ) : chunkPopcount B w ≤ B :=
  (Finset.card_filter_le _ _).trans (by simp)

private theorem extractChunkBits_spec_aux (base B : ℕ) :
    ∀ (fuel w : ℕ), w < 2 ^ B → chunkPopcount B w ≤ fuel →
      (extractChunkBits base fuel w).Nodup ∧
      (extractChunkBits base fuel w).length = chunkPopcount B w ∧
      (∀ x, x ∈ extractChunkBits base fuel w ↔ ∃ o < B, x = base + o ∧ w.testBit o = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw hpop
    have hw0 : w = 0 := by
      by_contra hne
      obtain ⟨o, ho, hset⟩ := testBit_eq_true_of_ne_zero hw hne
      have hpos : 0 < chunkPopcount B w :=
        Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ho, hset⟩⟩
      omega
    subst hw0
    have hpc0 : chunkPopcount B 0 = 0 := by unfold chunkPopcount; simp
    exact ⟨List.nodup_nil, hpc0.symm, by simp [extractChunkBits]⟩
  | succ fuel ih =>
    intro w hw hpop
    unfold extractChunkBits
    by_cases hw0 : w = 0
    · subst hw0; simp only [↓reduceIte]
      have hpc0 : chunkPopcount B 0 = 0 := by unfold chunkPopcount; simp
      exact ⟨List.nodup_nil, hpc0.symm, by simp⟩
    · simp only [hw0, ↓reduceIte]
      have ⟨hlt_w, hb_set, hlsb_bit⟩ := lsb_clear_spec hw0
      set lsb := w &&& (w - 1)
      set b := (w - lsb).log2
      have hb_lt : b < B := by
        by_contra hge
        have hfl := testBit_false_of_lt_two_pow
          (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega : B ≤ b)))
        rw [hb_set] at hfl; simp at hfl
      have hlsb_lt : lsb < 2 ^ B := lt_trans hlt_w hw
      have hfilt_eq : (Finset.range B).filter (fun o => lsb.testBit o) =
          ((Finset.range B).filter (fun o => w.testBit o)).erase b := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hlsb_bit]
        by_cases h : o = b
        · subst h; simp
        · simp [h]
      have hb_mem : b ∈ (Finset.range B).filter (fun o => w.testBit o) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_set⟩
      have hpc_lsb : chunkPopcount B lsb + 1 = chunkPopcount B w := by
        unfold chunkPopcount; rw [hfilt_eq, Finset.card_erase_add_one hb_mem]
      have ⟨hnd, hlen, hmem⟩ := ih lsb hlsb_lt (by omega)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, by simp [hlen]; omega, fun x => ?_⟩
      · intro hcontr
        obtain ⟨o, _, hEq, ho_set⟩ := (hmem _).mp hcontr
        have hob : o = b := by omega
        subst hob
        rw [hlsb_bit b] at ho_set; simp at ho_set
      · simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨o, ho, rfl, hset⟩)
          · exact ⟨b, hb_lt, rfl, hb_set⟩
          · rw [hlsb_bit o] at hset
            by_cases hob : o = b
            · subst hob; simp at hset
            · simp only [hob, ↓reduceIte] at hset; exact ⟨o, ho, rfl, hset⟩
        · rintro ⟨o, ho, rfl, hset⟩
          by_cases hob : o = b
          · left; omega
          · right; exact ⟨o, ho, rfl, by rw [hlsb_bit o]; simp [hob, hset]⟩

/-- `ChoiceDict.empty` satisfies `ChoiceDict.Inv` for the all-false vector. -/
theorem ChoiceDict.inv_empty (len chunkBits : ℕ) :
    (ChoiceDict.empty len chunkBits).Inv (fun _ => false) [] :=
  ⟨fun _ _ => Nat.two_pow_pos _, fun _ => by simp [ChoiceDict.empty, ChoiceDict.testBit],
   fun _ _ _ _ _ => by simp [ChoiceDict.empty], (weightVec_false len).symm, List.nodup_nil,
   fun _ h => by simp at h, fun _ _ => by simp [ChoiceDict.empty], rfl,
   fun _ hi => by simp at hi, fun hne => absurd rfl hne⟩

private theorem walkChunks_eq {len chunkBits : ℕ} (cd : ChoiceDict len chunkBits) :
    ∀ (L : List ℕ) (fuel hd : ℕ), L.length ≤ fuel →
      (match L with | [] => hd = 0 | h :: _ => hd = h + 1) →
      (∀ i (hi : i + 1 < L.length), cd.next (L[i]'(by omega)) = L[i + 1]'hi + 1) →
      (∀ hne : L ≠ [], cd.next (L.getLast hne) = 0) →
      cd.walkChunks fuel hd = L := by
  intro L
  induction L with
  | nil => intro fuel hd _ hhd _ _; subst hhd; cases fuel <;> rfl
  | cons h t ih =>
    intro fuel hd hfuel hhd hnext hlast
    subst hhd
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      simp only [ChoiceDict.walkChunks]
      congr 1
      cases t with
      | nil =>
        have h0 := hlast (List.cons_ne_nil h [])
        simp only [List.getLast_singleton] at h0
        rw [h0]; cases fuel' <;> rfl
      | cons h₂ t₂ =>
        have h1 := hnext 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
        exact ih fuel' (cd.next h) (by simp at hfuel ⊢; omega) h1
          (fun i hi => by have := hnext (i + 1) (by simp at hi ⊢; omega); simpa using this)
          (fun _ => by have := hlast (List.cons_ne_nil h (h₂ :: t₂)); simpa using this)

private theorem cd_div_lt {len chunkBits i : ℕ} (hB : 0 < chunkBits) (hi : i < len) :
    i / chunkBits < cdNumChunks len chunkBits := by
  unfold cdNumChunks
  exact (Nat.div_lt_iff_lt_mul hB).mpr (by
    have h1 : len ≤ ((len + chunkBits - 1) / chunkBits) * chunkBits := by
      have := Nat.div_add_mod (len + chunkBits - 1) chunkBits
      have := Nat.mod_lt (len + chunkBits - 1) hB
      rw [Nat.mul_comm]; omega
    omega)

/-- `ChoiceDict.iterateOnes` returns a `Nodup` list containing EXACTLY the set bit indices
`{i < len | bits i = true}`, with length equal to `cd.popcount`. -/
theorem ChoiceDict.iterateOnes_spec {len chunkBits : ℕ} (hB : 0 < chunkBits)
    {cd : ChoiceDict len chunkBits} {bits : Fin len → Bool} {active : List ℕ}
    (hinv : cd.Inv bits active) :
    cd.iterateOnes.Nodup ∧
    (∀ i : ℕ, i ∈ cd.iterateOnes ↔ ∃ hi : i < len, bits ⟨i, hi⟩ = true) ∧
    cd.iterateOnes.length = cd.popcount := by
  obtain ⟨hlt, htest, hpad, hpop, hnd, hac_lt, hac_iff, hhead, hlink, hlast⟩ := hinv
  have hlen_ac : active.length ≤ cdNumChunks len chunkBits := by
    have hsub : active.toFinset ⊆ Finset.range (cdNumChunks len chunkBits) := fun c hc => by
      simp only [List.mem_toFinset, Finset.mem_range] at hc ⊢; exact hac_lt c hc
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  have hwalk : cd.walkChunks (cdNumChunks len chunkBits) cd.head = active :=
    walkChunks_eq cd active (cdNumChunks len chunkBits) cd.head hlen_ac
      (by cases active with | nil => exact hhead | cons h t => exact hhead.1)
      (fun i hi => (hlink i hi).1) hlast
  have hspec : ∀ c ∈ active,
      (extractChunkBits (c * chunkBits) chunkBits (cd.chunks c)).Nodup ∧
      (∀ x, x ∈ extractChunkBits (c * chunkBits) chunkBits (cd.chunks c) ↔
        ∃ o < chunkBits, x = c * chunkBits + o ∧ (cd.chunks c).testBit o = true) := fun c hc => by
    have h := extractChunkBits_spec_aux (c * chunkBits) chunkBits chunkBits (cd.chunks c)
      (hlt c (hac_lt c hc)) (chunkPopcount_le _ _)
    exact ⟨h.1, h.2.2⟩
  have hnd_iter : cd.iterateOnes.Nodup := by
    unfold ChoiceDict.iterateOnes
    rw [hwalk, List.nodup_flatMap]
    refine ⟨fun c hc => (hspec c hc).1, ?_⟩
    exact hnd.pairwise_of_forall_ne fun c₁ hc₁ c₂ hc₂ hne x hx₁ hx₂ => by
      obtain ⟨o₁, ho₁, rfl, _⟩ := ((hspec c₁ hc₁).2 x).mp hx₁
      obtain ⟨o₂, ho₂, hEq, _⟩ := ((hspec c₂ hc₂).2 _).mp hx₂
      have hd1 : (c₁ * chunkBits + o₁) / chunkBits = c₁ := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt ho₁, add_zero]
      have hd2 : (c₂ * chunkBits + o₂) / chunkBits = c₂ := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt ho₂, add_zero]
      exact hne (by rw [← hd1, hEq, hd2])
  have hmem_iter : ∀ i : ℕ, i ∈ cd.iterateOnes ↔ ∃ hi : i < len, bits ⟨i, hi⟩ = true := by
    intro i
    unfold ChoiceDict.iterateOnes
    rw [hwalk, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hi_in⟩
      obtain ⟨o, ho, rfl, hset⟩ := ((hspec c hc).2 i).mp hi_in
      have hi_lt : c * chunkBits + o < len := by
        by_contra hge
        have hfl := hpad c (hac_lt c hc) o ho (by omega)
        rw [hset] at hfl; simp at hfl
      refine ⟨hi_lt, ?_⟩
      rw [← htest ⟨c * chunkBits + o, hi_lt⟩]
      unfold ChoiceDict.testBit
      have hd : (c * chunkBits + o) / chunkBits = c := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt ho, add_zero]
      have hm : (c * chunkBits + o) % chunkBits = o := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]
      rw [hd, hm]; exact hset
    · rintro ⟨hi, hbit⟩
      have htb : (cd.chunks (i / chunkBits)).testBit (i % chunkBits) = true := by
        simpa [ChoiceDict.testBit] using (htest ⟨i, hi⟩).trans hbit
      have hc_lt := cd_div_lt hB hi
      have hc_ne : cd.chunks (i / chunkBits) ≠ 0 := fun h0 => by
        rw [h0, Nat.zero_testBit] at htb; simp at htb
      have hc_mem : i / chunkBits ∈ active := (hac_iff _ hc_lt).mpr hc_ne
      refine ⟨i / chunkBits, hc_mem, ((hspec _ hc_mem).2 i).mpr ⟨i % chunkBits, Nat.mod_lt i hB,
        ?_, htb⟩⟩
      have := Nat.div_add_mod i chunkBits; rw [Nat.mul_comm]; omega
  have hlen_eq : cd.iterateOnes.length = cd.popcount := by
    rw [hpop, weightVec_eq_card_filter bits]
    have hbij : cd.iterateOnes.toFinset =
        (Finset.univ.filter (fun i : Fin len => bits i = true)).map
          ⟨Fin.val, Fin.val_injective⟩ := by
      ext i
      simp only [List.mem_toFinset, hmem_iter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hi, hb⟩ => ⟨⟨i, hi⟩, hb, rfl⟩, fun ⟨⟨j, hj⟩, hb, hEq⟩ => ⟨hEq ▸ hj, hEq ▸ hb⟩⟩
    have hc := congrArg Finset.card hbij
    rw [List.toFinset_card_of_nodup hnd_iter, Finset.card_map] at hc
    exact hc
  exact ⟨hnd_iter, hmem_iter, hlen_eq⟩

private theorem list_len_le_sum_map {α : Type*} (L : List α) (f : α → ℕ)
    (h : ∀ x ∈ L, 1 ≤ f x) : L.length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- Every active chunk in `ChoiceDict` contributes at least `1` to `popcount`, so
`active.length ≤ cd.popcount` (giving `O(popcount + 1)` chunk-list traversal cost). -/
theorem ChoiceDict.active_length_le_popcount {len chunkBits : ℕ} (hB : 0 < chunkBits)
    {cd : ChoiceDict len chunkBits} {bits : Fin len → Bool} {active : List ℕ}
    (hinv : cd.Inv bits active) : active.length ≤ cd.popcount := by
  have ⟨_, _, hlen⟩ := cd.iterateOnes_spec hB hinv
  obtain ⟨hlt, _, _, _, hnd, hac_lt, hac_iff, hhead, hlink, hlast⟩ := hinv
  have hlen_ac : active.length ≤ cdNumChunks len chunkBits := by
    have hsub : active.toFinset ⊆ Finset.range (cdNumChunks len chunkBits) := fun c hc => by
      simp only [List.mem_toFinset, Finset.mem_range] at hc ⊢; exact hac_lt c hc
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  have hwalk : cd.walkChunks (cdNumChunks len chunkBits) cd.head = active :=
    walkChunks_eq cd active (cdNumChunks len chunkBits) cd.head hlen_ac
      (by cases active with | nil => exact hhead | cons h t => exact hhead.1)
      (fun i hi => (hlink i hi).1) hlast
  rw [← hlen]
  unfold ChoiceDict.iterateOnes
  rw [hwalk, List.length_flatMap]
  refine list_len_le_sum_map active _ fun c hc => ?_
  have hne := (hac_iff c (hac_lt c hc)).mp hc
  have ⟨_, hpc_eq, _⟩ := extractChunkBits_spec_aux (c * chunkBits) chunkBits chunkBits
    (cd.chunks c) (hlt c (hac_lt c hc)) (chunkPopcount_le _ _)
  rw [hpc_eq]
  obtain ⟨o, ho, hset⟩ := testBit_eq_true_of_ne_zero (hlt c (hac_lt c hc)) hne
  exact Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ho, hset⟩⟩

/-- Bit-size upper bound for `ChoiceDict len chunkBits` when `len ≤ 2 ^ chunkBits`. -/
theorem ChoiceDict.bitSize_le {len chunkBits : ℕ} (hB : 0 < chunkBits)
    (hlen : len ≤ 2 ^ chunkBits) :
    ChoiceDict.bitSize len chunkBits ≤
      len + (2 * chunkBits + 3) * (len / chunkBits + 1) + (chunkBits + 1) := by
  unfold ChoiceDict.bitSize cdNumChunks
  dsimp only
  set nc := (len + chunkBits - 1) / chunkBits
  have hnc_le : nc ≤ len / chunkBits + 1 := by
    have hle : len + chunkBits - 1 ≤ len + 1 * chunkBits := by omega
    calc (len + chunkBits - 1) / chunkBits
        ≤ (len + 1 * chunkBits) / chunkBits := Nat.div_le_div_right hle
      _ = len / chunkBits + 1 := Nat.add_mul_div_right len 1 hB
  have hptr_le : Nat.clog 2 (nc + 1) ≤ chunkBits + 1 := by
    apply Nat.clog_le_of_le_pow
    have hdiv : nc ≤ len := by
      have : len + chunkBits - 1 ≤ len * chunkBits + (chunkBits - 1) := by
        have : len ≤ len * chunkBits := Nat.le_mul_of_pos_right len hB; omega
      calc (len + chunkBits - 1) / chunkBits
          ≤ (len * chunkBits + (chunkBits - 1)) / chunkBits := Nat.div_le_div_right this
        _ = len + (chunkBits - 1) / chunkBits := by rw [Nat.mul_comm, Nat.mul_add_div hB]
        _ = len := by rw [Nat.div_eq_of_lt (by omega)]; omega
    have h2 : 2 ^ chunkBits + 1 ≤ 2 ^ (chunkBits + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := chunkBits); omega
    omega
  have hmul : (2 * Nat.clog 2 (nc + 1) + 1) * nc ≤ (2 * chunkBits + 3) * (len / chunkBits + 1) :=
    Nat.mul_le_mul (by omega) hnc_le
  omega

/-- `ChoiceDict.setBit` preserves `ChoiceDict.Inv` and updates bit `idx` to `true`. -/
theorem ChoiceDict.setBit_inv {len chunkBits : ℕ} (hB : 0 < chunkBits)
    {cd : ChoiceDict len chunkBits} {bits : Fin len → Bool} {active : List ℕ}
    (hinv : cd.Inv bits active) (idx : Fin len) :
    ∃ active', (cd.setBit idx.val).Inv (Function.update bits idx true) active' := by
  obtain ⟨hlt, htest, hpad, hpop, hnd, hac_lt, hac_iff, hhead, hlink, hlast⟩ := hinv
  unfold ChoiceDict.setBit
  dsimp only
  set c := idx.val / chunkBits
  set o := idx.val % chunkBits
  set w := cd.chunks c
  have ho_lt : o < chunkBits := Nat.mod_lt _ hB
  have hc_lt : c < cdNumChunks len chunkBits := cd_div_lt hB idx.isLt
  have hw_eq : w.testBit o = bits idx := htest idx
  by_cases hset : w.testBit o = true
  · simp only [hset, ↓reduceIte]
    have hupd : Function.update bits idx true = bits := by
      funext j; by_cases h : j = idx
      · subst h; simp [← hw_eq, hset]
      · simp [h]
    rw [hupd]
    exact ⟨active, hlt, htest, hpad, hpop, hnd, hac_lt, hac_iff, hhead, hlink, hlast⟩
  · have hwf : w.testBit o = false := by cases h : w.testBit o <;> [rfl; exact absurd h hset]
    simp only [hwf, Bool.false_eq_true, ↓reduceIte]
    have hbits_f : bits idx = false := by
      cases hb : bits idx
      · rfl
      · rw [hb] at hw_eq; exact absurd hw_eq hset
    set w' := w ||| (1 <<< o)
    have hw'_lt : w' < 2 ^ chunkBits := two_pow_or_lt (hlt c hc_lt) ho_lt
    have hw'_ne : w' ≠ 0 := fun h0 => by
      have := congrArg (fun x : ℕ => x.testBit o) h0
      rw [testBit_or_one_shift, Nat.zero_testBit] at this; simp at this
    have hpop_upd : cd.popcount + 1 = weightVec (Function.update bits idx true) := by
      rw [hpop, weightVec_eq_card_filter bits, weightVec_eq_card_filter]
      have hfilt : Finset.univ.filter (fun i : Fin len => Function.update bits idx true i = true) =
          insert idx (Finset.univ.filter fun i : Fin len => bits i = true) := by
        ext i; by_cases h : i = idx
        · subst h; simp
        · simp [h]
      rw [hfilt, Finset.card_insert_of_notMem (by simp [hbits_f])]
    have htest_common : ∀ cd1 : ChoiceDict len chunkBits,
        cd1.chunks = Function.update cd.chunks c w' →
        (∀ c' < cdNumChunks len chunkBits, cd1.chunks c' < 2 ^ chunkBits) ∧
        (∀ i : Fin len, cd1.testBit i.val = Function.update bits idx true i) ∧
        (∀ c' < cdNumChunks len chunkBits, ∀ o' < chunkBits, len ≤ c' * chunkBits + o' →
          (cd1.chunks c').testBit o' = false) := fun cd1 hch => by
      refine ⟨fun c' hc' => ?_, fun i => ?_, fun c' hc' o' ho' hge => ?_⟩
      · rw [hch]; by_cases h : c' = c
        · subst h; simpa using hw'_lt
        · simp [Function.update_of_ne h, hlt c' hc']
      · unfold ChoiceDict.testBit; rw [hch]
        by_cases hci : i.val / chunkBits = c
        · rw [hci, Function.update_self, testBit_or_one_shift]
          by_cases hEq : i = idx
          · rw [hEq, Function.update_self]; simp [o]
          · have hmo : i.val % chunkBits ≠ o := fun hm => hEq (Fin.ext (by
              have d1 := Nat.div_add_mod i.val chunkBits
              have d2 := Nat.div_add_mod idx.val chunkBits
              have hq1 : i.val / chunkBits = idx.val / chunkBits := hci
              have hm1 : i.val % chunkBits = idx.val % chunkBits := hm
              rw [hq1, hm1] at d1; omega))
            simp only [hmo, decide_false, Bool.or_false, Function.update_of_ne hEq]
            have := htest i; unfold ChoiceDict.testBit at this; rwa [hci] at this
        · have hne : i ≠ idx := fun h => hci (by subst h; rfl)
          rw [Function.update_of_ne hci, Function.update_of_ne hne]
          exact htest i
      · rw [hch]; by_cases h : c' = c
        · rw [h, Function.update_self, testBit_or_one_shift]
          have hne : o' ≠ o := fun hEq => by
            have hd := Nat.div_add_mod idx.val chunkBits
            have hc'eq : c' * chunkBits = chunkBits * (idx.val / chunkBits) := by
              rw [h, Nat.mul_comm]
            have hi := idx.isLt
            omega
          simp only [hne, decide_false, Bool.or_false]
          rw [h] at hc' hge
          exact hpad c hc' o' ho' hge
        · rw [Function.update_of_ne h]; exact hpad c' hc' o' ho' hge
    by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte]
      refine ⟨c :: active, ?_⟩
      have hnotmem : c ∉ active := fun hm => absurd hw0 ((hac_iff c hc_lt).mp hm)
      let cd1 : ChoiceDict len chunkBits :=
        { cd with chunks := Function.update cd.chunks c w', popcount := cd.popcount + 1 }
      have ⟨h1, h2, h3⟩ := htest_common (cd1.linkChunk c) rfl
      refine ⟨h1, h2, h3, hpop_upd, List.nodup_cons.mpr ⟨hnotmem, hnd⟩,
        fun c' hc' => by
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact hc_lt
          · exact hac_lt c' hc'',
        fun c' hc' => by
          simp only [ChoiceDict.linkChunk, List.mem_cons]
          by_cases h : c' = c
          · subst h; simp [hw'_ne]
          · simp [hac_iff c' hc', h],
        ?_, ?_, ?_⟩
      · simp only [ChoiceDict.linkChunk]
        refine ⟨trivial, ?_⟩
        by_cases hh0 : cd.head = 0
        · simp [hh0]
        · have hne : c ≠ cd.head - 1 := by
            cases hact : active with
            | nil => rw [hact] at hhead; exact absurd hhead hh0
            | cons h t =>
              rw [hact] at hhead
              have : cd.head = h + 1 := hhead.1
              intro hEq; apply hnotmem; rw [hact, List.mem_cons]; left; omega
          simp [hh0, Function.update_of_ne hne]
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, ChoiceDict.linkChunk]
          have hcases : active = [] ∨ ∃ h₀ t₀, active = h₀ :: t₀ := by cases active <;> simp
          rcases hcases with hact | ⟨h₀, t₀, hact⟩
          · simp [hact] at hi
          · rw [hact] at hhead
            have h0eq : active[0]'(by simp at hi; omega) = h₀ := by simp [hact]
            rw [h0eq]
            refine ⟨by simp [hhead.1], ?_⟩
            have hhne : cd.head ≠ 0 := by omega
            have hsub : cd.head - 1 = h₀ := by omega
            simp [hhne, hsub]
        | succ j =>
          have hj : j + 1 < active.length := by simp at hi; omega
          have ⟨hl1, hl2⟩ := hlink j hj
          have ha_ne : active[j]'(by omega) ≠ c := fun h => hnotmem (h ▸ List.getElem_mem _)
          have hb_ne : active[j + 1]'hj ≠ c := fun h => hnotmem (h ▸ List.getElem_mem _)
          have hb_ne_hd : cd.head ≠ 0 → active[j + 1]'hj ≠ cd.head - 1 := fun hh0 hEq => by
            cases hact : active with
            | nil => rw [hact] at hhead; exact absurd hhead hh0
            | cons h₀ t₀ =>
              rw [hact] at hhead hnd
              have hsub : active[j + 1]'hj = h₀ := by omega
              have hmem : active[j + 1]'hj ∈ t₀ := by
                have := List.getElem_mem (l := t₀) (n := j) (by rw [hact] at hj; simp at hj; omega)
                simp [hact]
              exact (List.nodup_cons.mp hnd).1 (hsub ▸ hmem)
          dsimp only [ChoiceDict.linkChunk]
          simp only [List.getElem_cons_succ]
          refine ⟨by rw [Function.update_of_ne ha_ne]; exact hl1, ?_⟩
          by_cases hh0 : cd.head = 0
          · simp [hh0, Function.update_of_ne hb_ne, hl2]
          · simp [hh0, Function.update_of_ne (hb_ne_hd hh0), Function.update_of_ne hb_ne, hl2]
      · intro hne
        dsimp only [ChoiceDict.linkChunk]
        have hcases : active = [] ∨ ∃ h₀ t₀, active = h₀ :: t₀ := by cases active <;> simp
        rcases hcases with hact | ⟨h₀, t₀, hact⟩
        · have hl : (c :: active).getLast hne = c := by simp [hact]
          rw [hl, Function.update_self]; rw [hact] at hhead; exact hhead
        · have hne0 : active ≠ [] := by rw [hact]; exact List.cons_ne_nil _ _
          rw [List.getLast_cons hne0]
          have hne_c : active.getLast hne0 ≠ c := fun h => hnotmem (h ▸ List.getLast_mem hne0)
          rw [Function.update_of_ne hne_c]; exact hlast hne0
    · simp only [hw0, ↓reduceIte]
      refine ⟨active, ?_⟩
      have ⟨h1, h2, h3⟩ := htest_common
        { cd with chunks := Function.update cd.chunks c w', popcount := cd.popcount + 1 } rfl
      refine ⟨h1, h2, h3, hpop_upd, hnd, hac_lt, fun c' hc' => ?_, hhead, hlink, hlast⟩
      by_cases h : c' = c
      · subst h; simp [hw'_ne, (hac_iff c hc').mpr hw0]
      · simp [Function.update_of_ne h, hac_iff c' hc']

/-- `ChoiceDict.clearBit` preserves `ChoiceDict.Inv` and updates bit `idx` to `false`. -/
theorem ChoiceDict.clearBit_inv {len chunkBits : ℕ} (hB : 0 < chunkBits)
    {cd : ChoiceDict len chunkBits} {bits : Fin len → Bool} {active : List ℕ}
    (hinv : cd.Inv bits active) (idx : Fin len) :
    ∃ active', (cd.clearBit idx.val).Inv (Function.update bits idx false) active' := by
  obtain ⟨hlt, htest, hpad, hpop, hnd, hac_lt, hac_iff, hhead, hlink, hlast⟩ := hinv
  unfold ChoiceDict.clearBit
  dsimp only
  set c := idx.val / chunkBits
  set o := idx.val % chunkBits
  set w := cd.chunks c
  have ho_lt : o < chunkBits := Nat.mod_lt _ hB
  have hc_lt : c < cdNumChunks len chunkBits := cd_div_lt hB idx.isLt
  have hw_eq : w.testBit o = bits idx := htest idx
  by_cases hset : w.testBit o = true
  · have hnot : (!w.testBit o) = false := by simp [hset]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    have hbits_t : bits idx = true := by rw [← hw_eq, hset]
    set w' := w &&& (w ^^^ (1 <<< o))
    have hw'_lt : w' < 2 ^ chunkBits := clear_bit_lt (hlt c hc_lt)
    have hpop_upd : cd.popcount - 1 = weightVec (Function.update bits idx false) := by
      rw [hpop, weightVec_eq_card_filter bits, weightVec_eq_card_filter]
      have hfilt : Finset.univ.filter (fun i : Fin len => Function.update bits idx false i = true) =
          (Finset.univ.filter fun i : Fin len => bits i = true).erase idx := by
        ext i; by_cases h : i = idx
        · subst h; simp
        · simp [h]
      rw [hfilt, Finset.card_erase_of_mem (by simp [hbits_t])]
    have htest_common : ∀ cd1 : ChoiceDict len chunkBits,
        cd1.chunks = Function.update cd.chunks c w' →
        (∀ c' < cdNumChunks len chunkBits, cd1.chunks c' < 2 ^ chunkBits) ∧
        (∀ i : Fin len, cd1.testBit i.val = Function.update bits idx false i) ∧
        (∀ c' < cdNumChunks len chunkBits, ∀ o' < chunkBits, len ≤ c' * chunkBits + o' →
          (cd1.chunks c').testBit o' = false) := fun cd1 hch => by
      refine ⟨fun c' hc' => ?_, fun i => ?_, fun c' hc' o' ho' hge => ?_⟩
      · rw [hch]; by_cases h : c' = c
        · subst h; simpa using hw'_lt
        · simp [Function.update_of_ne h, hlt c' hc']
      · unfold ChoiceDict.testBit; rw [hch]
        by_cases hci : i.val / chunkBits = c
        · rw [hci, Function.update_self, testBit_clear_bit hset]
          by_cases hEq : i = idx
          · rw [hEq, Function.update_self]; simp [o]
          · have hmo : i.val % chunkBits ≠ o := fun hm => hEq (Fin.ext (by
              have d1 := Nat.div_add_mod i.val chunkBits
              have d2 := Nat.div_add_mod idx.val chunkBits
              have hq1 : i.val / chunkBits = idx.val / chunkBits := hci
              have hm1 : i.val % chunkBits = idx.val % chunkBits := hm
              rw [hq1, hm1] at d1; omega))
            simp only [hmo, ↓reduceIte, Function.update_of_ne hEq]
            have := htest i; unfold ChoiceDict.testBit at this; rwa [hci] at this
        · have hne : i ≠ idx := fun h => hci (by subst h; rfl)
          rw [Function.update_of_ne hci, Function.update_of_ne hne]
          exact htest i
      · rw [hch]; by_cases h : c' = c
        · rw [h, Function.update_self, testBit_clear_bit hset]
          by_cases ho'o : o' = o
          · simp [ho'o]
          · simp only [ho'o, ↓reduceIte]
            rw [h] at hc' hge
            exact hpad c hc' o' ho' hge
        · rw [Function.update_of_ne h]; exact hpad c' hc' o' ho' hge
    by_cases hw'0 : w' = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw'0)]
      have hw_ne : w ≠ 0 := fun h0 => by
        rw [h0, Nat.zero_testBit] at hset; simp at hset
      have hc_mem : c ∈ active := (hac_iff c hc_lt).mpr hw_ne
      obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hc_mem
      refine ⟨L₁ ++ L₂, ?_⟩
      let cd1 : ChoiceDict len chunkBits :=
        { cd with chunks := Function.update cd.chunks c w', popcount := cd.popcount - 1 }
      have ⟨h1, h2, h3⟩ := htest_common (cd1.unlinkChunk c) rfl
      have hnd_sp : (L₁ ++ c :: L₂).Nodup := hsplit ▸ hnd
      have hnd_L1L2 : (L₁ ++ L₂).Nodup := by
        rw [List.nodup_append] at hnd_sp ⊢
        exact ⟨hnd_sp.1, (List.nodup_cons.mp hnd_sp.2.1).2, fun a ha b hb =>
          hnd_sp.2.2 a ha b (List.mem_cons_of_mem c hb)⟩
      have hc_notin_L1 : c ∉ L₁ := fun hm =>
        (List.nodup_append.mp hnd_sp).2.2 c hm c (List.mem_cons_self ..) rfl
      have hc_notin_L2 : c ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).1
      have hprev_nil : L₁ = [] → cd.prev c = 0 := fun hL1 => by
        rw [hL1, List.nil_append] at hsplit; rw [hsplit] at hhead; exact hhead.2
      have hprev_ne : ∀ hne1 : L₁ ≠ [], cd.prev c = L₁.getLast hne1 + 1 := fun hne1 => by
        have hlen1 : 0 < L₁.length := List.length_pos_iff.mpr hne1
        have hidx_lt : L₁.length - 1 + 1 < active.length := by rw [hsplit]; simp; omega
        have hl := (hlink (L₁.length - 1) hidx_lt).2
        have ha_eq : active[L₁.length - 1]'(by omega) = L₁.getLast hne1 := by
          have h1 : active[L₁.length - 1]'(by omega) = (L₁ ++ c :: L₂)[L₁.length - 1]'(by
              simp; omega) := by simp [hsplit]
          rw [h1, List.getElem_append_left (by omega), List.getLast_eq_getElem]
        have hb_eq : active[L₁.length - 1 + 1]'hidx_lt = c := by
          have h1 : active[L₁.length - 1 + 1]'hidx_lt = (L₁ ++ c :: L₂)[L₁.length]'(by simp) := by
            simp [hsplit, show L₁.length - 1 + 1 = L₁.length by omega]
          rw [h1, List.getElem_append_right le_rfl]; simp
        rw [ha_eq, hb_eq] at hl; exact hl
      have hnext_nil : L₂ = [] → cd.next c = 0 := fun hL2 => by
        have hne : active ≠ [] := by rw [hsplit]; simp
        have hl := hlast hne
        have hgl : active.getLast hne = c := by simp [hsplit, hL2]
        rw [hgl] at hl; exact hl
      have hnext_cons : ∀ nx t₂, L₂ = nx :: t₂ → cd.next c = nx + 1 := fun nx t₂ hL2 => by
        have hidx_lt : L₁.length + 1 < active.length := by rw [hsplit, hL2]; simp
        have hl := (hlink L₁.length hidx_lt).1
        have ha_eq : active[L₁.length]'(by omega) = c := by
          have h1 : active[L₁.length]'(by omega) = (L₁ ++ c :: L₂)[L₁.length]'(by simp) := by
            simp [hsplit]
          rw [h1, List.getElem_append_right le_rfl]; simp
        have hb_eq : active[L₁.length + 1]'hidx_lt = nx := by
          have h1 : active[L₁.length + 1]'hidx_lt =
              (L₁ ++ c :: nx :: t₂)[L₁.length + 1]'(by simp) := by simp [hsplit, hL2]
          rw [h1, List.getElem_append_right (by omega)]; simp
        rw [ha_eq, hb_eq] at hl; exact hl
      have hlink_orig : ∀ i (hi : i + 1 < (L₁ ++ c :: L₂).length),
          cd.next ((L₁ ++ c :: L₂)[i]'(by omega)) = (L₁ ++ c :: L₂)[i + 1]'hi + 1 ∧
          cd.prev ((L₁ ++ c :: L₂)[i + 1]'hi) = (L₁ ++ c :: L₂)[i]'(by omega) + 1 := fun i hi => by
        simpa [hsplit] using hlink i (hsplit ▸ hi)
      have hL1_cases : L₁ = [] ∨ ∃ a t, L₁ = a :: t := by cases L₁ <;> simp
      have hL2_cases : L₂ = [] ∨ ∃ nx t₂, L₂ = nx :: t₂ := by cases L₂ <;> simp
      refine ⟨h1, h2, h3, hpop_upd, hnd_L1L2,
        fun c' hc' => hac_lt c' (by
          rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hc' ⊢; tauto),
        fun c' hc' => by
          by_cases h : c' = c
          · subst h; simp [ChoiceDict.unlinkChunk, hw'0, hc_notin_L1, hc_notin_L2]
          · simp only [ChoiceDict.unlinkChunk, Function.update_of_ne h]
            rw [← hac_iff c' hc', hsplit]; simp [h],
        ?_, ?_, ?_⟩
      · rcases hL1_cases with hL1 | ⟨a, t, hL1⟩
        · have hp0 := hprev_nil hL1
          rcases hL2_cases with hL2 | ⟨nx, t₂, hL2⟩
          · rw [hL1, hL2]; dsimp only [ChoiceDict.unlinkChunk]
            simp [hp0, hnext_nil hL2]
          · rw [hL1, hL2]; dsimp only [ChoiceDict.unlinkChunk]
            simp [hp0, hnext_cons nx t₂ hL2]
        · have hne1 : L₁ ≠ [] := by rw [hL1]; exact List.cons_ne_nil _ _
          have hpn := hprev_ne hne1
          rw [hL1, List.cons_append] at hsplit ⊢
          rw [hsplit] at hhead
          dsimp only [ChoiceDict.unlinkChunk]
          rw [hpn]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          refine ⟨hhead.1, ?_⟩
          rcases hL2_cases with hL2 | ⟨nx, t₂, hL2⟩
          · simp [hnext_nil hL2, hhead.2]
          · rw [hnext_cons nx t₂ hL2]
            have ha_ne_nx : a ≠ nx := by
              rw [hL1, hL2, List.nodup_append] at hnd_sp
              exact fun e => hnd_sp.2.2 a (List.mem_cons_self ..) nx
                (List.mem_cons_of_mem c (List.mem_cons_self ..)) e
            simp [Function.update_of_ne ha_ne_nx, hhead.2]
      · intro i hi
        dsimp only [ChoiceDict.unlinkChunk]
        by_cases hi1 : i + 1 < L₁.length
        · have hne1 : L₁ ≠ [] := fun e => by simp [e] at hi1
          have hpn := hprev_ne hne1
          have ha_eq : (L₁ ++ L₂)[i]'(by omega) = L₁[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have hb_eq : (L₁ ++ L₂)[i + 1]'hi = L₁[i + 1]'hi1 := List.getElem_append_left hi1
          have hl := hlink_orig i (by simp at hi ⊢; omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_left hi1] at hl
          rw [ha_eq, hb_eq, hpn]
          have ha_ne_last : L₁[i]'(by omega) ≠ L₁.getLast hne1 := by
            rw [List.getLast_eq_getElem]
            intro hEq
            have := (List.Nodup.getElem_inj_iff (List.nodup_append.mp hnd_sp).1).mp hEq
            omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            Function.update_of_ne ha_ne_last]
          refine ⟨hl.1, ?_⟩
          rcases hL2_cases with hL2 | ⟨nx, t₂, hL2⟩
          · simp [hnext_nil hL2, hl.2]
          · rw [hnext_cons nx t₂ hL2]
            have hb_ne_nx : L₁[i + 1]'hi1 ≠ nx := by
              rw [hL2, List.nodup_append] at hnd_sp
              exact fun e => hnd_sp.2.2 _ (List.getElem_mem _) nx
                (List.mem_cons_of_mem c (List.mem_cons_self ..)) e
            simp [Function.update_of_ne hb_ne_nx, hl.2]
        · by_cases hi_eq : i + 1 = L₁.length
          · have hne1 : L₁ ≠ [] := fun e => by simp [e] at hi_eq
            have hpn := hprev_ne hne1
            have ha_eq : (L₁ ++ L₂)[i]'(by omega) = L₁.getLast hne1 := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]; congr 1; omega
            rcases hL2_cases with hL2 | ⟨nx, t₂, hL2⟩
            · simp [hL2] at hi; omega
            · have hb_eq : (L₁ ++ L₂)[i + 1]'hi = nx := by
                rw [List.getElem_append_right (by omega)]
                have h0 : i + 1 - L₁.length = 0 := by omega
                simp [h0, hL2]
              rw [ha_eq, hb_eq, hpn, hnext_cons nx t₂ hL2]; simp
          · have hi_ge : L₁.length ≤ i := by omega
            have hj_lt : (i - L₁.length) + 1 < L₂.length := by simp at hi; omega
            have ha_eq : (L₁ ++ L₂)[i]'(by omega) = L₂[i - L₁.length]'(by omega) :=
              List.getElem_append_right hi_ge
            have hb_eq : (L₁ ++ L₂)[i + 1]'hi = L₂[i - L₁.length + 1]'hj_lt := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            have hl := hlink_orig (i + 1) (by simp at hi ⊢; omega)
            have hl_a : (L₁ ++ c :: L₂)[i + 1]'(by simp at hi ⊢; omega) =
                L₂[i - L₁.length]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
              simp [hsub]
            have hl_b : (L₁ ++ c :: L₂)[i + 1 + 1]'(by simp at hi ⊢; omega) =
                L₂[i - L₁.length + 1]'hj_lt := by
              rw [List.getElem_append_right (by omega)]
              have hsub : i + 1 + 1 - L₁.length = (i - L₁.length + 1) + 1 := by omega
              simp [hsub]
            rw [hl_a, hl_b] at hl
            rw [ha_eq, hb_eq]
            refine ⟨?_, ?_⟩
            · rcases hL1_cases with hL1 | ⟨a, t, hL1⟩
              · simp [hprev_nil hL1, hl.1]
              · have hne1 : L₁ ≠ [] := by rw [hL1]; exact List.cons_ne_nil _ _
                rw [hprev_ne hne1]
                have ha_ne_last : L₂[i - L₁.length]'(by omega) ≠ L₁.getLast hne1 := by
                  rw [List.nodup_append] at hnd_sp
                  exact fun e => hnd_sp.2.2 _ (List.getLast_mem hne1) _
                    (List.mem_cons_of_mem c (List.getElem_mem _)) e.symm
                simp [Function.update_of_ne ha_ne_last, hl.1]
            · rcases hL2_cases with hL2 | ⟨nx, t₂, hL2⟩
              · simp [hL2] at hj_lt
              · rw [hnext_cons nx t₂ hL2]
                have hb_ne_nx : L₂[i - L₁.length + 1]'hj_lt ≠ nx := by
                  have hnd2 := (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).2
                  have h0eq : L₂[0]'(by omega) = nx := by simp [hL2]
                  rw [← h0eq]
                  intro hEq
                  have := (List.Nodup.getElem_inj_iff hnd2).mp hEq
                  omega
                simp [Function.update_of_ne hb_ne_nx, hl.2]
      · intro hne
        dsimp only [ChoiceDict.unlinkChunk]
        rcases hL2_cases with hL2 | ⟨nx, t₂, hL2⟩
        · have hne1 : L₁ ≠ [] := fun e => hne (by simp [e, hL2])
          have hgl : (L₁ ++ L₂).getLast hne = L₁.getLast hne1 := by simp [hL2]
          rw [hgl, hprev_ne hne1, hnext_nil hL2]; simp
        · have hne2 : L₂ ≠ [] := by rw [hL2]; exact List.cons_ne_nil _ _
          have hgl : (L₁ ++ L₂).getLast hne = L₂.getLast hne2 :=
            List.getLast_append_of_ne_nil _ hne2
          have hgl_orig : active.getLast (by rw [hsplit]; simp) = L₂.getLast hne2 := by
            have hne2' : c :: L₂ ≠ [] := List.cons_ne_nil _ _
            have h1 : (L₁ ++ c :: L₂).getLast (by simp) = (c :: L₂).getLast hne2' :=
              List.getLast_append_of_ne_nil _ hne2'
            rw [List.getLast_cons hne2] at h1
            simpa [hsplit] using h1
          have hl := hlast (by rw [hsplit]; simp)
          rw [hgl_orig] at hl; rw [hgl]
          rcases hL1_cases with hL1 | ⟨a, t, hL1⟩
          · simp [hprev_nil hL1, hl]
          · have hne1 : L₁ ≠ [] := by rw [hL1]; exact List.cons_ne_nil _ _
            rw [hprev_ne hne1]
            have hne_l : L₂.getLast hne2 ≠ L₁.getLast hne1 := by
              rw [List.nodup_append] at hnd_sp
              exact fun e => hnd_sp.2.2 _ (List.getLast_mem hne1) _
                (List.mem_cons_of_mem c (List.getLast_mem hne2)) e.symm
            simp [Function.update_of_ne hne_l, hl]
    · simp only [hw'0, ↓reduceIte]
      refine ⟨active, ?_⟩
      have ⟨h1, h2, h3⟩ := htest_common
        { cd with chunks := Function.update cd.chunks c w', popcount := cd.popcount - 1 } rfl
      refine ⟨h1, h2, h3, hpop_upd, hnd, hac_lt, fun c' hc' => ?_, hhead, hlink, hlast⟩
      by_cases h : c' = c
      · subst h
        have hw_ne : w ≠ 0 := fun h0 => by
          rw [h0, Nat.zero_testBit] at hset; simp at hset
        simp [hw'0, (hac_iff c hc').mpr hw_ne]
      · simp [Function.update_of_ne h, hac_iff c' hc']
  · have hfalse : w.testBit o = false := by cases h : w.testBit o <;> [rfl; exact absurd h hset]
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    have hupd : Function.update bits idx false = bits := by
      funext j; by_cases h : j = idx
      · subst h; simp [← hw_eq, hfalse]
      · simp [h]
    rw [hupd]
    exact ⟨active, hlt, htest, hpad, hpop, hnd, hac_lt, hac_iff, hhead, hlink, hlast⟩

end Papers.arxiv_1803_09675
