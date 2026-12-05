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

public import Papers.arxiv_1803_09675.BlockChaining
public import Papers.arxiv_1803_09675.DynamicFusionSubgroup
public import Papers.arxiv_1803_09675.VersionDictionary
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Initializable Array Specification, Tail Wrapper, and Subgroup Store

This module provides the foundational building blocks for Theorem 11 (`\label{thm:dynArr}`,
Section 5 of Kammer and Sajenko, `arXiv:1803.09675`):

1. **Abstract specification** (`dynInitArraySpec w`): dynamic initializable array over `w`-bit
   words supporting `initialize`, `read`, `write`, `increase` (with adversarial arbitrary garbage
   on newly allocated memory), and `shrink`.
2. **Block-aligned reduction** (`dynBlockSpec w` and `TailWrappedState`): handles the `< b`
   trailing words outside `⌊n / b⌋ * b` directly in `O(b) = O(1)` worst-case time (matching
   `main.tex`, Section 5.3).
3. **Block layout** (`dynBlockLayout`): `b = 4096`, `cW = 2` (storing verification pointer
   `(sgId, slot)` inside each chained written-area block via Fact 6), `cU = 4092` free words
   per unwritten block.
4. **`SubgroupEntry w`**: `O(1)`-time `w`-slot subgroup combining `DynamicSubgroup w` with
   `partner` back-pointers and an `O(1)` free-slot allocator (`nextFresh` + `freeStack`).

## Main definitions

* `DynInitArrayModel`, `DynInitArrayOp`, `dynInitArraySpec`: abstract specification of a dynamic
  initializable array over `w`-bit words.
* `DynBlockModel`, `DynBlockOp`, `dynBlockSpec`: block-aligned (`N * b`) dynamic array spec.
* `dynBlockLayout`: constant-size block layout (`b = 4096`, `cW = 2`, `cU = 4092`).
* `SubgroupEntry`: `w`-slot dynamic subgroup entry with `O(1)` `insertChain`, `deleteChain`,
  `updatePartner`, `findMax`, and `findInvalid`.

## Main results

* `SubgroupEntry.inv_empty`, `SubgroupEntry.insertChain_spec`, `SubgroupEntry.deleteChain_spec`,
  `SubgroupEntry.updatePartner_spec`: full invariant and operational specifications for
  `SubgroupEntry w`.
* `purify_threshold_exists`: guarantees existence of the purification cut-point `v' ≤ 2 * w - 2`
  with `c_{v'} ≤ 2 * ∑_{j > v'} c_j` whenever `totalChains < 2 ^ w` and `c_{2*w - 1} > 0`.
* `bv_shiftRight_testBit`, `bv_trunc_testBit`: shared bitvector-window shift and truncation laws.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.DataStructure
open Cslib.WordRAM

/-! ## Section 1: Block Layout `dynBlockLayout` (`b = 4096`, `cW = 2`, `cU = 4092`) -/

/-- Constant block size `b = 4096` for Theorem 11 (`cW = 2` verification-pointer words in each
chained written block, `cU = 4092` free words in each unwritten block). -/
@[expose] def dynBlockLayout : BlockLayout where
  b := 4096
  cW := 2
  cU := 4092
  hfit := by decide

/-- `dynBlockLayout` has block size `4096`. -/
theorem dynBlockLayout_b : dynBlockLayout.b = 4096 := rfl

/-- `dynBlockLayout` reserves `2` extra words in each chained written block. -/
theorem dynBlockLayout_cW : dynBlockLayout.cW = 2 := rfl

/-- `dynBlockLayout` reserves `4092` extra words in each unwritten block. -/
theorem dynBlockLayout_cU : dynBlockLayout.cU = 4092 := rfl

/-- `dynBlockLayout` stores `4093` user words in the written-area partner block. -/
theorem dynBlockLayout_userInWritten : dynBlockLayout.userInWritten = 4093 := rfl

/-- `dynBlockLayout` stores `3` user words in the unwritten-area block. -/
theorem dynBlockLayout_userInUnwritten : dynBlockLayout.userInUnwritten = 3 := rfl

/-- Address of the subgroup-ID verification word inside chained written block `B_w`. -/
@[expose] def dynSgIdAddr (B_w : ℕ) : ℕ :=
  dynBlockLayout.writtenExtraAddr B_w 0

/-- Formula for `dynSgIdAddr`. -/
theorem dynSgIdAddr_eq (B_w : ℕ) : dynSgIdAddr B_w = dynBlockLayout.writtenExtraAddr B_w 0 := rfl

/-- Address of the slot-index verification word inside chained written block `B_w`. -/
@[expose] def dynSlotAddr (B_w : ℕ) : ℕ :=
  dynBlockLayout.writtenExtraAddr B_w 1

/-- Formula for `dynSlotAddr`. -/
theorem dynSlotAddr_eq (B_w : ℕ) : dynSlotAddr B_w = dynBlockLayout.writtenExtraAddr B_w 1 := rfl

theorem dynSgIdAddr_ne_dynSlotAddr (B_w : ℕ) : dynSgIdAddr B_w ≠ dynSlotAddr B_w := by
  unfold dynSgIdAddr dynSlotAddr
  simp only [BlockLayout.writtenExtraAddr_eq, BlockLayout.cell_eq, dynBlockLayout_b]
  omega

theorem dynSgIdAddr_ne_ptrAddr (B_w : ℕ) :
    dynSgIdAddr B_w ≠ dynBlockLayout.ptrAddr B_w := by
  unfold dynSgIdAddr
  simp only [BlockLayout.writtenExtraAddr_eq, BlockLayout.ptrAddr_eq, BlockLayout.cell_eq,
    dynBlockLayout_b]
  omega

theorem dynSlotAddr_ne_ptrAddr (B_w : ℕ) :
    dynSlotAddr B_w ≠ dynBlockLayout.ptrAddr B_w := by
  unfold dynSlotAddr
  simp only [BlockLayout.writtenExtraAddr_eq, BlockLayout.ptrAddr_eq, BlockLayout.cell_eq,
    dynBlockLayout_b]
  omega

theorem dynSgIdAddr_div (B_w : ℕ) : dynSgIdAddr B_w / dynBlockLayout.b = B_w := by
  unfold dynSgIdAddr
  simp only [BlockLayout.writtenExtraAddr_eq, BlockLayout.cell_eq, dynBlockLayout_b]
  rw [Nat.mul_comm B_w 4096, Nat.mul_add_div (by decide)]
  omega

theorem dynSlotAddr_div (B_w : ℕ) : dynSlotAddr B_w / dynBlockLayout.b = B_w := by
  unfold dynSlotAddr
  simp only [BlockLayout.writtenExtraAddr_eq, BlockLayout.cell_eq, dynBlockLayout_b]
  rw [Nat.mul_comm B_w 4096, Nat.mul_add_div (by decide)]
  omega

theorem dynChainedDataAddr_ne_sgId {B_w B_u : ℕ} (hne : B_w ≠ B_u) (o : ℕ)
    (ho : o < dynBlockLayout.b) :
    dynBlockLayout.chainedDataAddr B_w B_u o ≠ dynSgIdAddr B_w :=
  (dynBlockLayout.chained_rearrangement hne).2.2.2.1 ⟨o, ho⟩ 0 (by decide)

theorem dynChainedDataAddr_ne_slot {B_w B_u : ℕ} (hne : B_w ≠ B_u) (o : ℕ)
    (ho : o < dynBlockLayout.b) :
    dynBlockLayout.chainedDataAddr B_w B_u o ≠ dynSlotAddr B_w :=
  (dynBlockLayout.chained_rearrangement hne).2.2.2.1 ⟨o, ho⟩ 1 (by decide)

/-! ## Section 2: Abstract Specification of Dynamical Initializable Arrays -/

/-- Logical state of a dynamical initializable array over `w`-bit words. -/
@[ext]
structure DynInitArrayModel where
  /-- Current logical length `n`. -/
  size : ℕ
  /-- Default initial value set by the last `initialize` call. -/
  initVal : ℕ
  /-- Logical contents (defined at indices `i < size`). -/
  val : ℕ → ℕ

/-- Operations of a dynamical initializable array (Section 5, Theorem 11).
`initialize` and `increase` accept an explicit adversarial `garbage : ℕ → ℕ` memory oracle
filling newly allocated addresses so no zero-initialization assumption is made. -/
inductive DynInitArrayOp where
  | init (n initv : ℕ) (garbage : ℕ → ℕ)
  | read (i : ℕ)
  | write (i x : ℕ)
  | increase (nNew : ℕ) (garbage : ℕ → ℕ)
  | shrink (nNew : ℕ)

/-- Return type of each dynamic initializable array operation. -/
abbrev DynInitArrayOp.Result : DynInitArrayOp → Type
  | .init _ _ _ => Unit
  | .read _ => ℕ
  | .write _ _ => Unit
  | .increase _ _ => Unit
  | .shrink _ => Unit

/-- Abstract transition function for `DynInitArrayModel`. -/
@[expose] def dynInitArrayStep (m : DynInitArrayModel) :
    (o : DynInitArrayOp) → DynInitArrayModel × o.Result
  | .init n initv _ => (⟨n, initv, fun _ => initv⟩, ())
  | .read i => (m, if i < m.size then m.val i else 0)
  | .write i x => (⟨m.size, m.initVal, Function.update m.val i x⟩, ())
  | .increase nNew _ =>
    (⟨nNew, m.initVal, fun i => if i < m.size then m.val i else m.initVal⟩, ())
  | .shrink nNew => (⟨nNew, m.initVal, m.val⟩, ())

/-- Equation lemma for `dynInitArrayStep` on `.init`. -/
@[simp] theorem dynInitArrayStep_init (m : DynInitArrayModel) (n initv : ℕ) (g : ℕ → ℕ) :
    dynInitArrayStep m (.init n initv g) = (⟨n, initv, fun _ => initv⟩, ()) := rfl

/-- Equation lemma for `dynInitArrayStep` on `.read`. -/
@[simp] theorem dynInitArrayStep_read (m : DynInitArrayModel) (i : ℕ) :
    dynInitArrayStep m (.read i) = (m, if i < m.size then m.val i else 0) := rfl

/-- Equation lemma for `dynInitArrayStep` on `.write`. -/
@[simp] theorem dynInitArrayStep_write (m : DynInitArrayModel) (i x : ℕ) :
    dynInitArrayStep m (.write i x) = (⟨m.size, m.initVal, Function.update m.val i x⟩, ()) := rfl

/-- Equation lemma for `dynInitArrayStep` on `.increase`. -/
@[simp] theorem dynInitArrayStep_increase (m : DynInitArrayModel) (nNew : ℕ) (g : ℕ → ℕ) :
    dynInitArrayStep m (.increase nNew g) =
      (⟨nNew, m.initVal, fun i => if i < m.size then m.val i else m.initVal⟩, ()) := rfl

/-- Equation lemma for `dynInitArrayStep` on `.shrink`. -/
@[simp] theorem dynInitArrayStep_shrink (m : DynInitArrayModel) (nNew : ℕ) :
    dynInitArrayStep m (.shrink nNew) = (⟨nNew, m.initVal, m.val⟩, ()) := rfl

/-- Admissibility of operations on `w`-bit words (`n < 2 ^ w`, `x < 2 ^ w`, adversarial garbage
word-bounded). -/
@[expose] def dynInitArrayValid (w : ℕ) (m : DynInitArrayModel) : DynInitArrayOp → Prop
  | .init n initv garbage => n < 2 ^ w ∧ initv < 2 ^ w ∧ ∀ a, garbage a < 2 ^ w
  | .read i => i < m.size
  | .write i x => i < m.size ∧ x < 2 ^ w
  | .increase nNew garbage => m.size ≤ nNew ∧ nNew < 2 ^ w ∧ ∀ a, garbage a < 2 ^ w
  | .shrink nNew => nNew ≤ m.size

/-- Equation lemma for `dynInitArrayValid` on `.read`. -/
@[simp] theorem dynInitArrayValid_read (w : ℕ) (m : DynInitArrayModel) (i : ℕ) :
    dynInitArrayValid w m (.read i) ↔ i < m.size := Iff.rfl

/-- Equation lemma for `dynInitArrayValid` on `.shrink`. -/
@[simp] theorem dynInitArrayValid_shrink (w : ℕ) (m : DynInitArrayModel) (nNew : ℕ) :
    dynInitArrayValid w m (.shrink nNew) ↔ nNew ≤ m.size := Iff.rfl

/-- Abstract state-transition specification of a dynamical initializable array over `w`-bit
words (Section 5, Theorem 11). -/
abbrev dynInitArraySpec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := DynInitArrayModel) (Op := DynInitArrayOp)
    (Result := DynInitArrayOp.Result) dynInitArrayStep (dynInitArrayValid w)

/-! ### Section 2.1: Block-Aligned Dynamic Array Specification -/

/-- Logical state of a block-aligned dynamical initializable array (`numBlocks * b` words). -/
@[ext]
structure DynBlockModel where
  /-- Current number of allocated `b`-word blocks (`numBlocks * b < 2 ^ w`). -/
  numBlocks : ℕ
  /-- Current default initialization value `initv`. -/
  initVal : ℕ
  /-- Logical array contents at word index `i < numBlocks * b`. -/
  val : ℕ → ℕ

/-- Operations on a block-aligned dynamical initializable array (`b = 4096`). -/
inductive DynBlockOp where
  | init (numBlocks initv : ℕ) (garbage : ℕ → ℕ)
  | read (i : ℕ)
  | write (i x : ℕ)
  | increase (nBlocksNew : ℕ) (garbage : ℕ → ℕ)
  | shrink (nBlocksNew : ℕ)

/-- Return type of each block-aligned operation. -/
abbrev DynBlockOp.Result : DynBlockOp → Type
  | .init _ _ _ => Unit
  | .read _ => ℕ
  | .write _ _ => Unit
  | .increase _ _ => Unit
  | .shrink _ => Unit

/-- Abstract transition function for `DynBlockModel`. -/
@[expose] def dynBlockStep (m : DynBlockModel) : (o : DynBlockOp) → DynBlockModel × o.Result
  | .init N initv _ => (⟨N, initv, fun _ => initv⟩, ())
  | .read i => (m, if i < m.numBlocks * dynBlockLayout.b then m.val i else 0)
  | .write i x => (⟨m.numBlocks, m.initVal, Function.update m.val i x⟩, ())
  | .increase Nnew _ =>
    (⟨Nnew, m.initVal, fun i => if i < m.numBlocks * dynBlockLayout.b then m.val i else m.initVal⟩,
      ())
  | .shrink Nnew => (⟨Nnew, m.initVal, m.val⟩, ())

/-- Equation lemma for `dynBlockStep` on `.init`. -/
@[simp] theorem dynBlockStep_init (m : DynBlockModel) (N initv : ℕ) (g : ℕ → ℕ) :
    dynBlockStep m (.init N initv g) = (⟨N, initv, fun _ => initv⟩, ()) := rfl

/-- Equation lemma for `dynBlockStep` on `.read`. -/
@[simp] theorem dynBlockStep_read (m : DynBlockModel) (i : ℕ) :
    dynBlockStep m (.read i) = (m, if i < m.numBlocks * dynBlockLayout.b then m.val i else 0) := rfl

/-- Equation lemma for `dynBlockStep` on `.write`. -/
@[simp] theorem dynBlockStep_write (m : DynBlockModel) (i x : ℕ) :
    dynBlockStep m (.write i x) =
      (⟨m.numBlocks, m.initVal, Function.update m.val i x⟩, ()) := rfl

/-- Equation lemma for `dynBlockStep` on `.increase`. -/
@[simp] theorem dynBlockStep_increase (m : DynBlockModel) (Nnew : ℕ) (g : ℕ → ℕ) :
    dynBlockStep m (.increase Nnew g) =
      (⟨Nnew, m.initVal,
        fun i => if i < m.numBlocks * dynBlockLayout.b then m.val i else m.initVal⟩, ()) := rfl

/-- Equation lemma for `dynBlockStep` on `.shrink`. -/
@[simp] theorem dynBlockStep_shrink (m : DynBlockModel) (Nnew : ℕ) :
    dynBlockStep m (.shrink Nnew) = (⟨Nnew, m.initVal, m.val⟩, ()) := rfl

/-- Admissibility of block-aligned operations (`N * b < 2 ^ w`). -/
@[expose] def dynBlockValid (w : ℕ) (m : DynBlockModel) : DynBlockOp → Prop
  | .init N initv garbage =>
    N * dynBlockLayout.b < 2 ^ w ∧ initv < 2 ^ w ∧ ∀ a, garbage a < 2 ^ w
  | .read i => i < m.numBlocks * dynBlockLayout.b
  | .write i x => i < m.numBlocks * dynBlockLayout.b ∧ x < 2 ^ w
  | .increase Nnew garbage =>
    m.numBlocks ≤ Nnew ∧ Nnew * dynBlockLayout.b < 2 ^ w ∧ ∀ a, garbage a < 2 ^ w
  | .shrink Nnew => Nnew ≤ m.numBlocks

/-- Block-aligned state-transition specification (`b = 4096`). -/
abbrev dynBlockSpec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := DynBlockModel) (Op := DynBlockOp)
    (Result := DynBlockOp.Result) dynBlockStep (dynBlockValid w)

/-! ## Section 3: Generic Tail-Word Wrapper (`n % b < b` Direct Tail) -/

/-- State wrapping any block-aligned dynamic array `S` with `< b` directly initialized tail words
at indices `[N * b, n)`. Matches `main.tex` Section 5.3 ("If `n` is not a multiple of `b`,
initialize less than `b` words and treat them separately"). -/
structure TailWrapped (S : Type) where
  /-- Current total logical size `n`. -/
  size : ℕ
  /-- Current initial value `initv`. -/
  initVal : ℕ
  /-- Underlying block-aligned state storing `[0, (size / b) * b)`. -/
  blocks : S
  /-- Direct storage for the `< b` trailing words `[ (size / b) * b, size )`. -/
  tailMem : ℕ → ℕ

/-- Write `k` consecutive words starting at `base` using function `f : ℕ → ℕ` in a block-aligned
array. Used to flush `< b` tail words into a newly completed block during `increase`. -/
def writeRange {S : Type} (stepW : S → ℕ → ℕ → S × ℕ) (base : ℕ) (f : ℕ → ℕ) :
    ℕ → S → S × ℕ
  | 0, st => (st, 0)
  | k + 1, st =>
    let r1 := writeRange stepW base f k st
    let r2 := stepW r1.1 (base + k) (f (base + k))
    (r2.1, r1.2 + r2.2)

/-- Read `k` consecutive words starting at `base` from a block-aligned array into `tailMem`.
Used when `shrink` cuts into a block so its surviving `< b` prefix becomes the new tail. -/
def readRange {S : Type} (stepR : S → ℕ → ℕ × ℕ) (base : ℕ) :
    ℕ → S → (ℕ → ℕ) → (ℕ → ℕ) × ℕ
  | 0, _, tm => (tm, 0)
  | k + 1, st, tm =>
    let r1 := readRange stepR base k st tm
    let r2 := stepR st (base + k)
    (Function.update r1.1 (base + k) r2.1, r1.2 + r2.2)

/-- Deterministic step wrapper turning a block-aligned dynamic array implementation into an
arbitrary-size `dynInitArraySpec w` implementation with `O(b) = O(1)` worst-case overhead. -/
@[expose] def tailWrappedStep {S : Type}
    (stepB : S → (o : DynBlockOp) → S × o.Result × ℕ)
    (st : TailWrapped S) : (o : DynInitArrayOp) → TailWrapped S × o.Result × ℕ
  | .init n initv garbage =>
    let N := n / dynBlockLayout.b
    let r := stepB st.blocks (.init N initv garbage)
    let tm' : ℕ → ℕ := fun a =>
      if N * dynBlockLayout.b ≤ a ∧ a < n then initv else garbage a
    (⟨n, initv, r.1, tm'⟩, (), r.2.2 + (n % dynBlockLayout.b) + 1)
  | .read i =>
    let N := st.size / dynBlockLayout.b
    if i < N * dynBlockLayout.b then
      let r := stepB st.blocks (.read i)
      (st, r.2.1, r.2.2 + 1)
    else
      (st, st.tailMem i, 1)
  | .write i x =>
    let N := st.size / dynBlockLayout.b
    if i < N * dynBlockLayout.b then
      let r := stepB st.blocks (.write i x)
      (⟨st.size, st.initVal, r.1, st.tailMem⟩, (), r.2.2 + 1)
    else
      (⟨st.size, st.initVal, st.blocks, Function.update st.tailMem i x⟩, (), 1)
  | .increase nNew garbage =>
    let Nold := st.size / dynBlockLayout.b
    let Nnew := nNew / dynBlockLayout.b
    if Nnew = Nold then
      let tm' : ℕ → ℕ := fun a =>
        if st.size ≤ a ∧ a < nNew then st.initVal
        else if a < st.size then st.tailMem a else garbage a
      (⟨nNew, st.initVal, st.blocks, tm'⟩, (), (nNew - st.size) + 1)
    else
      let r1 := stepB st.blocks (.increase Nnew garbage)
      let tailCnt := st.size - Nold * dynBlockLayout.b
      let r2 := writeRange (fun s a v => ((stepB s (.write a v)).1, (stepB s (.write a v)).2.2))
        (Nold * dynBlockLayout.b) st.tailMem tailCnt r1.1
      let tm' : ℕ → ℕ := fun a =>
        if Nnew * dynBlockLayout.b ≤ a ∧ a < nNew then st.initVal else garbage a
      (⟨nNew, st.initVal, r2.1, tm'⟩, (), r1.2.2 + r2.2 + (nNew % dynBlockLayout.b) + 1)
  | .shrink nNew =>
    let Nold := st.size / dynBlockLayout.b
    let Nnew := nNew / dynBlockLayout.b
    if Nnew = Nold then
      (⟨nNew, st.initVal, st.blocks, st.tailMem⟩, (), 1)
    else
      let newTail := nNew - Nnew * dynBlockLayout.b
      let r1 := readRange (fun s a => ((stepB s (.read a)).2.1, (stepB s (.read a)).2.2))
        (Nnew * dynBlockLayout.b) newTail st.blocks st.tailMem
      let r2 := stepB st.blocks (.shrink Nnew)
      (⟨nNew, st.initVal, r2.1, r1.1⟩, (), r1.2 + r2.2.2 + 1)

/-- Representation invariant lifting a block-aligned invariant `repB` to `TailWrapped S`. -/
@[expose] def TailWrappedRep {S : Type} (w : ℕ) (repB : DynBlockModel → S → Prop)
    (m : DynInitArrayModel) (st : TailWrapped S) : Prop :=
  st.size = m.size ∧
  st.initVal = m.initVal ∧
  m.initVal < 2 ^ w ∧
  (∀ i < m.size, m.val i < 2 ^ w) ∧
  (∀ a, st.tailMem a < 2 ^ w) ∧
  (∃ mb : DynBlockModel,
    mb.numBlocks = m.size / dynBlockLayout.b ∧
    mb.initVal = m.initVal ∧
    (∀ i < m.size / dynBlockLayout.b * dynBlockLayout.b, mb.val i = m.val i) ∧
    repB mb st.blocks) ∧
  (∀ i, m.size / dynBlockLayout.b * dynBlockLayout.b ≤ i → i < m.size →
    st.tailMem i = m.val i)

private theorem lt_div_succ_mul (n b : ℕ) (hb : 0 < b) : n < (n / b + 1) * b := by
  have h1 := Nat.div_add_mod n b
  have h2 := Nat.mod_lt n hb
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / b) b]
  omega

private theorem sub_div_mul_lt (n b : ℕ) (hb : 0 < b) : n - n / b * b < b := by
  have h1 := Nat.div_add_mod n b
  have h2 := Nat.mod_lt n hb
  rw [Nat.mul_comm (n / b) b]
  omega

private theorem writeRange_correct {w Cw : ℕ} {S : Type}
    {stepB : S → (o : DynBlockOp) → S × o.Result × ℕ}
    {repB : DynBlockModel → S → Prop}
    (hstep : ∀ mb s (o : DynBlockOp), repB mb s → dynBlockValid w mb o →
      repB (dynBlockStep mb o).1 (stepB s o).1 ∧ (stepB s o).2.1 = (dynBlockStep mb o).2)
    (hcostW : ∀ mb s i x, repB mb s → dynBlockValid w mb (.write i x) →
      (stepB s (.write i x)).2.2 ≤ Cw)
    (base : ℕ) (f : ℕ → ℕ) (hf : ∀ a, f a < 2 ^ w) :
    ∀ (k : ℕ) (mb : DynBlockModel) (s : S),
      repB mb s → base + k ≤ mb.numBlocks * dynBlockLayout.b →
      let r := writeRange (fun st a v => ((stepB st (.write a v)).1, (stepB st (.write a v)).2.2))
        base f k s
      ∃ mb' : DynBlockModel,
        mb'.numBlocks = mb.numBlocks ∧
        mb'.initVal = mb.initVal ∧
        (∀ i, mb'.val i = if base ≤ i ∧ i < base + k then f i else mb.val i) ∧
        repB mb' r.1 ∧
        r.2 ≤ k * Cw := by
  intro k
  induction k with
  | zero =>
    intro mb s hrep _
    refine ⟨mb, rfl, rfl, fun i => by simp, hrep, by simp [writeRange]⟩
  | succ k ih =>
    intro mb s hrep hle
    obtain ⟨mb1, hN1, hi1, hval1, hrep1, hc1⟩ := ih mb s hrep (by omega)
    have hvalid : dynBlockValid w mb1 (.write (base + k) (f (base + k))) := by
      unfold dynBlockValid; exact ⟨by rw [hN1]; omega, hf (base + k)⟩
    have hstep1 := hstep mb1 _ (.write (base + k) (f (base + k))) hrep1 hvalid
    have hc2 := hcostW mb1 _ (base + k) (f (base + k)) hrep1 hvalid
    refine ⟨(dynBlockStep mb1 (.write (base + k) (f (base + k)))).1, hN1, hi1, fun i => ?_,
      hstep1.1, ?_⟩
    · dsimp only [dynBlockStep]
      by_cases hik : i = base + k
      · subst hik; simp
      · rw [Function.update_of_ne hik, hval1 i]
        by_cases hlt : base ≤ i ∧ i < base + k
        · have hlt' : base ≤ i ∧ i < base + (k + 1) := ⟨hlt.1, by omega⟩
          simp [hlt, hlt']
        · have hlt' : ¬(base ≤ i ∧ i < base + (k + 1)) := by omega
          simp [hlt, hlt']
    · dsimp only [writeRange]
      have hmul : (k + 1) * Cw = k * Cw + Cw := by ring
      omega

private theorem readRange_correct {w Cr : ℕ} {S : Type}
    {stepB : S → (o : DynBlockOp) → S × o.Result × ℕ}
    {repB : DynBlockModel → S → Prop}
    (hstep : ∀ mb s (o : DynBlockOp), repB mb s → dynBlockValid w mb o →
      repB (dynBlockStep mb o).1 (stepB s o).1 ∧ (stepB s o).2.1 = (dynBlockStep mb o).2)
    (hcostR : ∀ mb s i, repB mb s → dynBlockValid w mb (.read i) →
      (stepB s (.read i)).2.2 ≤ Cr)
    (base : ℕ) :
    ∀ (k : ℕ) (mb : DynBlockModel) (s : S) (tm : ℕ → ℕ),
      repB mb s → base + k ≤ mb.numBlocks * dynBlockLayout.b →
      let r := readRange (fun st a => ((stepB st (.read a)).2.1, (stepB st (.read a)).2.2))
        base k s tm
      (∀ i, base ≤ i → i < base + k → r.1 i = mb.val i) ∧
      r.2 ≤ k * Cr := by
  intro k
  induction k with
  | zero =>
    intro mb s tm _ _
    exact ⟨fun _ h1 h2 => by omega, by simp [readRange]⟩
  | succ k ih =>
    intro mb s tm hrep hle
    obtain ⟨hval1, hc1⟩ := ih mb s tm hrep (by omega)
    have hvalid : dynBlockValid w mb (.read (base + k)) := by
      unfold dynBlockValid; omega
    have hstep1 := hstep mb s (.read (base + k)) hrep hvalid
    have hc2 := hcostR mb s (base + k) hrep hvalid
    have hv_eq : (stepB s (.read (base + k))).2.1 = mb.val (base + k) := by
      rw [hstep1.2]; simp [dynBlockStep, show base + k < mb.numBlocks * dynBlockLayout.b by omega]
    dsimp only [readRange]
    refine ⟨fun i hi1 hi2 => ?_, ?_⟩
    · by_cases hik : i = base + k
      · subst hik; rw [Function.update_self, hv_eq]
      · rw [Function.update_of_ne hik]; exact hval1 i hi1 (by omega)
    · have hmul : (k + 1) * Cr = k * Cr + Cr := by ring
      omega

private theorem writeRange_pot {w Cwc : ℕ} {S : Type}
    {stepB : S → (o : DynBlockOp) → S × o.Result × ℕ}
    {repB : DynBlockModel → S → Prop} {potB : S → ℕ} {Cw : ℕ}
    (hstep : ∀ mb s (o : DynBlockOp), repB mb s → dynBlockValid w mb o →
      repB (dynBlockStep mb o).1 (stepB s o).1 ∧ (stepB s o).2.1 = (dynBlockStep mb o).2)
    (hwcW : ∀ mb s i x, repB mb s → dynBlockValid w mb (.write i x) →
      (stepB s (.write i x)).2.2 ≤ Cwc)
    (hamW : ∀ mb s i x, repB mb s → dynBlockValid w mb (.write i x) →
      (stepB s (.write i x)).2.2 + potB (stepB s (.write i x)).1 ≤ Cw + potB s)
    (base : ℕ) (f : ℕ → ℕ) (hf : ∀ a, f a < 2 ^ w) :
    ∀ (k : ℕ) (mb : DynBlockModel) (s : S),
      repB mb s → base + k ≤ mb.numBlocks * dynBlockLayout.b →
      let r := writeRange (fun st a v => ((stepB st (.write a v)).1, (stepB st (.write a v)).2.2))
        base f k s
      r.2 + potB r.1 ≤ k * Cw + potB s := by
  intro k
  induction k with
  | zero =>
    intro mb s _ _
    simp [writeRange]
  | succ k ih =>
    intro mb s hrep hle
    have h1 := ih mb s hrep (by omega)
    obtain ⟨mb1, hN1, _, _, hrep1, _⟩ :=
      writeRange_correct hstep hwcW base f hf k mb s hrep (by omega)
    have hvalid : dynBlockValid w mb1 (.write (base + k) (f (base + k))) := by
      unfold dynBlockValid; exact ⟨by rw [hN1]; omega, hf (base + k)⟩
    have h2 := hamW mb1 _ (base + k) (f (base + k)) hrep1 hvalid
    dsimp only [writeRange] at h1 ⊢
    have hmul : (k + 1) * Cw = k * Cw + Cw := by ring
    omega

/-- Lift a block-aligned `DynBlockOp` implementation (with worst-case `O(1)` `initialize`, `read`,
`write`, `increase`, and amortized `O(1)` `shrink`) to a full arbitrary-size `dynInitArraySpec w`
implementation (`StateTransitionImpl` + `Amortized` + worst-case bounds). -/
theorem tailWrapped_lift {w Cwc Cam : ℕ} {S : Type}
    (stepB : S → (o : DynBlockOp) → S × o.Result × ℕ)
    (repB : DynBlockModel → S → Prop)
    (potB : S → ℕ)
    (hstep : ∀ mb s (o : DynBlockOp), repB mb s → dynBlockValid w mb o →
      repB (dynBlockStep mb o).1 (stepB s o).1 ∧ (stepB s o).2.1 = (dynBlockStep mb o).2)
    (hwc : ∀ mb s (o : DynBlockOp), repB mb s → dynBlockValid w mb o →
      (match o with | .shrink _ => True | _ => (stepB s o).2.2 ≤ Cwc))
    (ham : ∀ mb s (o : DynBlockOp), repB mb s → dynBlockValid w mb o →
      (stepB s o).2.2 + potB (stepB s o).1 ≤ Cam + potB s) :
    (∀ m st (o : DynInitArrayOp), TailWrappedRep w repB m st → dynInitArrayValid w m o →
      TailWrappedRep w repB (dynInitArrayStep m o).1 (tailWrappedStep stepB st o).1 ∧
      (tailWrappedStep stepB st o).2.1 = (dynInitArrayStep m o).2) ∧
    (∀ m st (o : DynInitArrayOp), TailWrappedRep w repB m st → dynInitArrayValid w m o →
      match o with
      | .shrink _ => True
      | _ => (tailWrappedStep stepB st o).2.2 ≤
          (dynBlockLayout.b + 1) * Cwc + dynBlockLayout.b + 1) ∧
    (∀ m st (o : DynInitArrayOp), TailWrappedRep w repB m st → dynInitArrayValid w m o →
      (tailWrappedStep stepB st o).2.2 + potB (tailWrappedStep stepB st o).1.blocks ≤
        (dynBlockLayout.b + 1) * (Cam + Cwc) + dynBlockLayout.b + 1 + potB st.blocks) := by
  have hb_pos : 0 < dynBlockLayout.b := by decide
  have hwcR : ∀ mb s i, repB mb s → dynBlockValid w mb (.read i) →
      (stepB s (.read i)).2.2 ≤ Cwc := fun mb s i hr hv => hwc mb s (.read i) hr hv
  have hwcW : ∀ mb s i x, repB mb s → dynBlockValid w mb (.write i x) →
      (stepB s (.write i x)).2.2 ≤ Cwc := fun mb s i x hr hv => hwc mb s (.write i x) hr hv
  have hamW : ∀ mb s i x, repB mb s → dynBlockValid w mb (.write i x) →
      (stepB s (.write i x)).2.2 + potB (stepB s (.write i x)).1 ≤ Cam + potB s :=
    fun mb s i x hr hv => ham mb s (.write i x) hr hv
  refine ⟨?_, ?_, ?_⟩
  · intro m st o hr hv
    obtain ⟨hsz, hiv, hiv_bd, hmval, htm_bd, ⟨mb, hmbN, hmbiv, hmbval, hrepB⟩, htm⟩ := hr
    cases o with
    | init n initv garbage =>
      obtain ⟨hn, hinitv, hgarb⟩ := hv
      have hNb : n / dynBlockLayout.b * dynBlockLayout.b ≤ n := Nat.div_mul_le_self n _
      have hvB : dynBlockValid w mb (.init (n / dynBlockLayout.b) initv garbage) :=
        ⟨by omega, hinitv, hgarb⟩
      have hs := hstep mb st.blocks (.init (n / dynBlockLayout.b) initv garbage) hrepB hvB
      unfold TailWrappedRep
      dsimp only [tailWrappedStep, dynInitArrayStep]
      refine ⟨⟨rfl, rfl, hinitv, fun _ _ => hinitv,
        fun a => by split_ifs <;> [exact hinitv; exact hgarb a],
        ⟨(dynBlockStep mb (.init (n / dynBlockLayout.b) initv garbage)).1, rfl, rfl,
          fun _ _ => rfl, hs.1⟩,
        fun i hi1 hi2 => by simp [hi1, hi2]⟩, rfl⟩
    | read i =>
      have hi : i < m.size := hv
      unfold TailWrappedRep
      dsimp only [tailWrappedStep, dynInitArrayStep]
      rw [hsz]
      by_cases hlt : i < m.size / dynBlockLayout.b * dynBlockLayout.b
      · simp only [hlt, ↓reduceIte, hi]
        have hvB : dynBlockValid w mb (.read i) := by unfold dynBlockValid; rw [hmbN]; exact hlt
        have hs := hstep mb st.blocks (.read i) hrepB hvB
        refine ⟨⟨hsz, hiv, hiv_bd, hmval, htm_bd, ⟨mb, hmbN, hmbiv, hmbval, hrepB⟩, htm⟩, ?_⟩
        rw [hs.2]; dsimp only [dynBlockStep]; simp [hmbN, hlt, hmbval i hlt]
      · simp only [hlt, ↓reduceIte, hi]
        exact ⟨⟨hsz, hiv, hiv_bd, hmval, htm_bd, ⟨mb, hmbN, hmbiv, hmbval, hrepB⟩, htm⟩,
          htm i (by omega) hi⟩
    | write i x =>
      obtain ⟨hi, hx⟩ := hv
      unfold TailWrappedRep
      dsimp only [tailWrappedStep, dynInitArrayStep]
      rw [hsz]
      by_cases hlt : i < m.size / dynBlockLayout.b * dynBlockLayout.b
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]; dsimp only
        have hvB : dynBlockValid w mb (.write i x) := by
          unfold dynBlockValid; exact ⟨by rw [hmbN]; exact hlt, hx⟩
        have hs := hstep mb st.blocks (.write i x) hrepB hvB
        refine ⟨⟨rfl, hiv, hiv_bd, fun j hj => by
            by_cases hji : j = i
            · subst hji; simpa using hx
            · rw [Function.update_of_ne hji]; exact hmval j hj,
          htm_bd, ⟨(dynBlockStep mb (.write i x)).1, hmbN, hmbiv, fun j hj => by
            dsimp only [dynBlockStep]
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact hmbval j hj,
            hs.1⟩, fun j hj1 hj2 => by
            have hji : j ≠ i := by omega
            rw [Function.update_of_ne hji]; exact htm j hj1 hj2⟩, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]; dsimp only
        refine ⟨⟨rfl, hiv, hiv_bd, fun j hj => by
            by_cases hji : j = i
            · subst hji; simpa using hx
            · rw [Function.update_of_ne hji]; exact hmval j hj,
          fun a => by
            by_cases hai : a = i
            · subst hai; simpa using hx
            · rw [Function.update_of_ne hai]; exact htm_bd a,
          ⟨mb, hmbN, hmbiv, fun j hj => by
            have hji : j ≠ i := by omega
            rw [Function.update_of_ne hji]; exact hmbval j hj, hrepB⟩,
          fun j hj1 hj2 => by
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact htm j hj1 hj2⟩,
          rfl⟩
    | increase nNew garbage =>
      obtain ⟨hge, hnNew, hgarb⟩ := hv
      unfold TailWrappedRep
      dsimp only [tailWrappedStep, dynInitArrayStep]
      rw [hsz, hiv]
      have hdiv_le : m.size / dynBlockLayout.b ≤ nNew / dynBlockLayout.b :=
        Nat.div_le_div_right hge
      have hNb_le : nNew / dynBlockLayout.b * dynBlockLayout.b ≤ nNew := Nat.div_mul_le_self nNew _
      by_cases hsame : nNew / dynBlockLayout.b = m.size / dynBlockLayout.b
      · rw [ite_eq_left_iff.mpr (fun h => absurd hsame h)]; dsimp only
        refine ⟨⟨rfl, rfl, hiv_bd,
          fun j hj => by split_ifs with h1 <;> [exact hmval j h1; exact hiv_bd],
          fun a => by split_ifs <;> [exact hiv_bd; exact htm_bd a; exact hgarb a],
          ⟨mb, hmbN.trans hsame.symm, hmbiv, fun j hj => by
            have hj_old : j < m.size := by
              have h1 := Nat.div_mul_le_self m.size dynBlockLayout.b
              rw [hsame] at hj; omega
            simp only [hj_old, ↓reduceIte]
            exact hmbval j (by rwa [← hsame]), hrepB⟩,
          fun j hj1 hj2 => by
            by_cases hj_old : j < m.size
            · have hnot : ¬(m.size ≤ j ∧ j < nNew) := by omega
              simp only [hnot, ↓reduceIte, hj_old]
              exact htm j (by rwa [← hsame]) hj_old
            · have hge_j : m.size ≤ j ∧ j < nNew := ⟨by omega, hj2⟩
              simp only [hge_j, and_self, ↓reduceIte, hj_old]⟩, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsame)]; dsimp only
        have hvB : dynBlockValid w mb (.increase (nNew / dynBlockLayout.b) garbage) := by
          unfold dynBlockValid; exact ⟨by omega, by omega, hgarb⟩
        have hs1 := hstep mb st.blocks (.increase (nNew / dynBlockLayout.b) garbage) hrepB hvB
        have hbase_le : m.size / dynBlockLayout.b * dynBlockLayout.b ≤ m.size :=
          Nat.div_mul_le_self m.size _
        have hlt_blk : m.size / dynBlockLayout.b + 1 ≤ nNew / dynBlockLayout.b := by omega
        have hm_le_new : m.size ≤ nNew / dynBlockLayout.b * dynBlockLayout.b :=
          le_trans (le_of_lt (lt_div_succ_mul m.size dynBlockLayout.b hb_pos))
            (Nat.mul_le_mul_right dynBlockLayout.b hlt_blk)
        obtain ⟨mb2, hmb2N, hmb2iv, hmb2val, hrep2, _⟩ :=
          writeRange_correct hstep hwcW (m.size / dynBlockLayout.b * dynBlockLayout.b)
            st.tailMem htm_bd (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b)
            (dynBlockStep mb (.increase (nNew / dynBlockLayout.b) garbage)).1
            (stepB st.blocks (.increase (nNew / dynBlockLayout.b) garbage)).1
            hs1.1 (by dsimp only [dynBlockStep]; omega)
        refine ⟨⟨rfl, rfl, hiv_bd,
          fun j hj => by split_ifs with h1 <;> [exact hmval j h1; exact hiv_bd],
          fun a => by split_ifs <;> [exact hiv_bd; exact hgarb a],
          ⟨mb2, hmb2N, hmb2iv.trans hmbiv, fun j hj => by
            rw [hmb2val j]
            dsimp only [dynBlockStep]
            by_cases hj1 : j < m.size / dynBlockLayout.b * dynBlockLayout.b
            · have hj_old : j < m.size := by omega
              have hnot : ¬(m.size / dynBlockLayout.b * dynBlockLayout.b ≤ j ∧
                  j < m.size / dynBlockLayout.b * dynBlockLayout.b +
                    (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b)) := by omega
              simp only [hnot, ↓reduceIte, hmbN, hj1, hj_old]
              exact hmbval j hj1
            · by_cases hj_old : j < m.size
              · have hin : m.size / dynBlockLayout.b * dynBlockLayout.b ≤ j ∧
                    j < m.size / dynBlockLayout.b * dynBlockLayout.b +
                      (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b) :=
                  ⟨by omega, by omega⟩
                simp only [hin, and_self, ↓reduceIte, hj_old]
                exact htm j (by omega) hj_old
              · have hnot : ¬(m.size / dynBlockLayout.b * dynBlockLayout.b ≤ j ∧
                    j < m.size / dynBlockLayout.b * dynBlockLayout.b +
                      (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b)) := by omega
                have hnot2 : ¬(j < mb.numBlocks * dynBlockLayout.b) := by rw [hmbN]; omega
                simp only [hnot, hnot2, hj_old, ↓reduceIte, hmbiv]
            , hrep2⟩,
          fun j hj1 hj2 => by
            have hj_not : ¬(j < m.size) := by omega
            simp only [hj1, hj2, and_self, ↓reduceIte, hj_not]⟩, rfl⟩
    | shrink nNew =>
      have hle : nNew ≤ m.size := hv
      unfold TailWrappedRep
      dsimp only [tailWrappedStep, dynInitArrayStep]
      rw [hsz, hiv]
      have hdiv_le : nNew / dynBlockLayout.b ≤ m.size / dynBlockLayout.b :=
        Nat.div_le_div_right hle
      by_cases hsame : nNew / dynBlockLayout.b = m.size / dynBlockLayout.b
      · rw [ite_eq_left_iff.mpr (fun h => absurd hsame h)]; dsimp only
        refine ⟨⟨rfl, rfl, hiv_bd, fun j hj => hmval j (by omega), htm_bd,
          ⟨mb, hmbN.trans hsame.symm, hmbiv, fun j hj => hmbval j (by rwa [← hsame]), hrepB⟩,
          fun j hj1 hj2 => htm j (by rwa [← hsame]) (by omega)⟩, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsame)]; dsimp only
        have hlt_blk : nNew / dynBlockLayout.b + 1 ≤ m.size / dynBlockLayout.b := by omega
        have hnNew_le_mb : nNew ≤ mb.numBlocks * dynBlockLayout.b :=
          le_trans (le_of_lt (lt_div_succ_mul nNew dynBlockLayout.b hb_pos))
            (by rw [hmbN]; exact Nat.mul_le_mul_right dynBlockLayout.b hlt_blk)
        have hbase_le : nNew / dynBlockLayout.b * dynBlockLayout.b ≤ nNew :=
          Nat.div_mul_le_self nNew _
        have hr_rng := readRange_correct hstep hwcR (nNew / dynBlockLayout.b * dynBlockLayout.b)
          (nNew - nNew / dynBlockLayout.b * dynBlockLayout.b) mb st.blocks st.tailMem hrepB
          (by omega)
        have hvB : dynBlockValid w mb (.shrink (nNew / dynBlockLayout.b)) := by
          unfold dynBlockValid; omega
        have hs := hstep mb st.blocks (.shrink (nNew / dynBlockLayout.b)) hrepB hvB
        refine ⟨⟨rfl, rfl, hiv_bd, fun j hj => hmval j (by omega), fun a => ?_,
          ⟨(dynBlockStep mb (.shrink (nNew / dynBlockLayout.b))).1, rfl, hmbiv,
            fun j hj => hmbval j (by
              have := Nat.mul_le_mul_right dynBlockLayout.b hdiv_le; omega), hs.1⟩,
          fun j hj1 hj2 => ?_⟩, rfl⟩
        · by_cases ha : nNew / dynBlockLayout.b * dynBlockLayout.b ≤ a ∧ a < nNew
          · rw [hr_rng.1 a ha.1 (by omega), hmbval a (by rw [← hmbN]; omega)]
            exact hmval a (by omega)
          · have hpres : ∀ k tm, ¬(nNew / dynBlockLayout.b * dynBlockLayout.b ≤ a ∧
                a < nNew / dynBlockLayout.b * dynBlockLayout.b + k) →
                (readRange (fun s x => ((stepB s (.read x)).2.1, (stepB s (.read x)).2.2))
                  (nNew / dynBlockLayout.b * dynBlockLayout.b) k st.blocks tm).1 a = tm a := by
              intro k
              induction k with
              | zero => intro tm _; rfl
              | succ k ih =>
                intro tm hnot
                dsimp only [readRange]
                have hne : a ≠ nNew / dynBlockLayout.b * dynBlockLayout.b + k := by omega
                rw [Function.update_of_ne hne]
                exact ih tm (by omega)
            rw [hpres _ _ (by omega)]; exact htm_bd a
        · rw [hr_rng.1 j hj1 (by omega)]
          exact hmbval j (by rw [← hmbN]; omega)
  · -- Strict `O(1)` worst-case time for `init`, `read`, `write`, `increase`.
    intro m st o hr hv
    obtain ⟨hsz, hiv, _, _, htm_bd, ⟨mb, hmbN, _, _, hrepB⟩, _⟩ := hr
    cases o with
    | init n initv garbage =>
      obtain ⟨hn, hinitv, hgarb⟩ := hv
      have hNb : n / dynBlockLayout.b * dynBlockLayout.b ≤ n := Nat.div_mul_le_self n _
      have hvB : dynBlockValid w mb (.init (n / dynBlockLayout.b) initv garbage) := by
        unfold dynBlockValid; exact ⟨by omega, hinitv, hgarb⟩
      have hc := hwc mb st.blocks (.init (n / dynBlockLayout.b) initv garbage) hrepB hvB
      have hmod : n % dynBlockLayout.b < dynBlockLayout.b := Nat.mod_lt n hb_pos
      dsimp only [tailWrappedStep]
      have hmul : (dynBlockLayout.b + 1) * Cwc = dynBlockLayout.b * Cwc + Cwc := by ring
      omega
    | read i =>
      dsimp only [tailWrappedStep]; rw [hsz]
      split_ifs with hlt
      · dsimp only
        have hc := hwcR mb st.blocks i hrepB (by unfold dynBlockValid; rw [hmbN]; exact hlt)
        have hmul : (dynBlockLayout.b + 1) * Cwc = dynBlockLayout.b * Cwc + Cwc := by ring
        omega
      · dsimp only; omega
    | write i x =>
      obtain ⟨hi, hx⟩ := hv
      dsimp only [tailWrappedStep]; rw [hsz]
      split_ifs with hlt
      · dsimp only
        have hc := hwcW mb st.blocks i x hrepB
          (by unfold dynBlockValid; exact ⟨by rw [hmbN]; exact hlt, hx⟩)
        have hmul : (dynBlockLayout.b + 1) * Cwc = dynBlockLayout.b * Cwc + Cwc := by ring
        omega
      · dsimp only; omega
    | increase nNew garbage =>
      obtain ⟨hge, hnNew, hgarb⟩ := hv
      dsimp only [tailWrappedStep]; rw [hsz]
      have hdiv_le : m.size / dynBlockLayout.b ≤ nNew / dynBlockLayout.b :=
        Nat.div_le_div_right hge
      split_ifs with hsame
      · dsimp only
        have hdiff : nNew - m.size < dynBlockLayout.b := by
          have h1 := Nat.div_add_mod nNew dynBlockLayout.b
          have h2 := Nat.div_add_mod m.size dynBlockLayout.b
          have h3 := Nat.mod_lt nNew hb_pos
          rw [hsame] at h1
          omega
        omega
      · dsimp only
        have hNb_le : nNew / dynBlockLayout.b * dynBlockLayout.b ≤ nNew :=
          Nat.div_mul_le_self nNew _
        have hvB : dynBlockValid w mb (.increase (nNew / dynBlockLayout.b) garbage) := by
          unfold dynBlockValid; exact ⟨by omega, by omega, hgarb⟩
        have hc1 := hwc mb st.blocks (.increase (nNew / dynBlockLayout.b) garbage) hrepB hvB
        have hs1 := hstep mb st.blocks (.increase (nNew / dynBlockLayout.b) garbage) hrepB hvB
        have hlt_blk : m.size / dynBlockLayout.b + 1 ≤ nNew / dynBlockLayout.b := by omega
        have hm_le_new : m.size ≤ nNew / dynBlockLayout.b * dynBlockLayout.b :=
          le_trans (le_of_lt (lt_div_succ_mul m.size dynBlockLayout.b hb_pos))
            (Nat.mul_le_mul_right dynBlockLayout.b hlt_blk)
        have hbase_le : m.size / dynBlockLayout.b * dynBlockLayout.b ≤ m.size :=
          Nat.div_mul_le_self m.size _
        have htail_lt := sub_div_mul_lt m.size dynBlockLayout.b hb_pos
        obtain ⟨_, _, _, _, _, hc2⟩ :=
          writeRange_correct hstep hwcW (m.size / dynBlockLayout.b * dynBlockLayout.b)
            st.tailMem htm_bd (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b)
            (dynBlockStep mb (.increase (nNew / dynBlockLayout.b) garbage)).1
            (stepB st.blocks (.increase (nNew / dynBlockLayout.b) garbage)).1
            hs1.1 (by dsimp only [dynBlockStep]; omega)
        have hmul1 : (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b) * Cwc ≤
            dynBlockLayout.b * Cwc := Nat.mul_le_mul_right Cwc (le_of_lt htail_lt)
        have hmod : nNew % dynBlockLayout.b < dynBlockLayout.b := Nat.mod_lt nNew hb_pos
        have hmul2 : (dynBlockLayout.b + 1) * Cwc = dynBlockLayout.b * Cwc + Cwc := by ring
        omega
    | shrink _ => trivial
  · -- Amortized `O(1)` bound for ALL operations including `shrink`.
    intro m st o hr hv
    obtain ⟨hsz, hiv, _, _, htm_bd, ⟨mb, hmbN, _, _, hrepB⟩, _⟩ := hr
    cases o with
    | init n initv garbage =>
      obtain ⟨hn, hinitv, hgarb⟩ := hv
      have hNb : n / dynBlockLayout.b * dynBlockLayout.b ≤ n := Nat.div_mul_le_self n _
      have hvB : dynBlockValid w mb (.init (n / dynBlockLayout.b) initv garbage) := by
        unfold dynBlockValid; exact ⟨by omega, hinitv, hgarb⟩
      have ham1 := ham mb st.blocks (.init (n / dynBlockLayout.b) initv garbage) hrepB hvB
      have hmod : n % dynBlockLayout.b < dynBlockLayout.b := Nat.mod_lt n hb_pos
      dsimp only [tailWrappedStep]
      have hmul : (dynBlockLayout.b + 1) * (Cam + Cwc) =
          dynBlockLayout.b * (Cam + Cwc) + (Cam + Cwc) := by ring
      omega
    | read i =>
      dsimp only [tailWrappedStep]; rw [hsz]
      split_ifs with hlt
      · dsimp only
        have hc := hwcR mb st.blocks i hrepB (by unfold dynBlockValid; rw [hmbN]; exact hlt)
        have hmul : (dynBlockLayout.b + 1) * (Cam + Cwc) =
            dynBlockLayout.b * (Cam + Cwc) + (Cam + Cwc) := by ring
        omega
      · dsimp only; omega
    | write i x =>
      obtain ⟨hi, hx⟩ := hv
      dsimp only [tailWrappedStep]; rw [hsz]
      split_ifs with hlt
      · dsimp only
        have ham1 := ham mb st.blocks (.write i x) hrepB
          (by unfold dynBlockValid; exact ⟨by rw [hmbN]; exact hlt, hx⟩)
        have hmul : (dynBlockLayout.b + 1) * (Cam + Cwc) =
            dynBlockLayout.b * (Cam + Cwc) + (Cam + Cwc) := by ring
        omega
      · dsimp only; omega
    | increase nNew garbage =>
      obtain ⟨hge, hnNew, hgarb⟩ := hv
      dsimp only [tailWrappedStep]; rw [hsz]
      have hdiv_le : m.size / dynBlockLayout.b ≤ nNew / dynBlockLayout.b :=
        Nat.div_le_div_right hge
      split_ifs with hsame
      · dsimp only
        have hdiff : nNew - m.size < dynBlockLayout.b := by
          have h1 := Nat.div_add_mod nNew dynBlockLayout.b
          have h2 := Nat.div_add_mod m.size dynBlockLayout.b
          have h3 := Nat.mod_lt nNew hb_pos
          rw [hsame] at h1
          omega
        omega
      · dsimp only
        have hNb_le : nNew / dynBlockLayout.b * dynBlockLayout.b ≤ nNew :=
          Nat.div_mul_le_self nNew _
        have hvB : dynBlockValid w mb (.increase (nNew / dynBlockLayout.b) garbage) := by
          unfold dynBlockValid; exact ⟨by omega, by omega, hgarb⟩
        have ham1 := ham mb st.blocks (.increase (nNew / dynBlockLayout.b) garbage) hrepB hvB
        have hs1 := hstep mb st.blocks (.increase (nNew / dynBlockLayout.b) garbage) hrepB hvB
        have hlt_blk : m.size / dynBlockLayout.b + 1 ≤ nNew / dynBlockLayout.b := by omega
        have hm_le_new : m.size ≤ nNew / dynBlockLayout.b * dynBlockLayout.b :=
          le_trans (le_of_lt (lt_div_succ_mul m.size dynBlockLayout.b hb_pos))
            (Nat.mul_le_mul_right dynBlockLayout.b hlt_blk)
        have hbase_le : m.size / dynBlockLayout.b * dynBlockLayout.b ≤ m.size :=
          Nat.div_mul_le_self m.size _
        have htail_lt := sub_div_mul_lt m.size dynBlockLayout.b hb_pos
        have ham2 := writeRange_pot hstep hwcW hamW (m.size / dynBlockLayout.b * dynBlockLayout.b)
          st.tailMem htm_bd (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b)
          (dynBlockStep mb (.increase (nNew / dynBlockLayout.b) garbage)).1
          (stepB st.blocks (.increase (nNew / dynBlockLayout.b) garbage)).1
          hs1.1 (by dsimp only [dynBlockStep]; omega)
        have hmul1 : (m.size - m.size / dynBlockLayout.b * dynBlockLayout.b) * Cam ≤
            dynBlockLayout.b * Cam := Nat.mul_le_mul_right Cam (le_of_lt htail_lt)
        have hmod : nNew % dynBlockLayout.b < dynBlockLayout.b := Nat.mod_lt nNew hb_pos
        have hmul2 : (dynBlockLayout.b + 1) * (Cam + Cwc) =
            dynBlockLayout.b * Cam + Cam + (dynBlockLayout.b + 1) * Cwc := by ring
        omega
    | shrink nNew =>
      have hle : nNew ≤ m.size := hv
      dsimp only [tailWrappedStep]; rw [hsz]
      have hdiv_le : nNew / dynBlockLayout.b ≤ m.size / dynBlockLayout.b :=
        Nat.div_le_div_right hle
      split_ifs with hsame
      · dsimp only; omega
      · dsimp only
        have hlt_blk : nNew / dynBlockLayout.b + 1 ≤ m.size / dynBlockLayout.b := by omega
        have hnNew_le_mb : nNew ≤ mb.numBlocks * dynBlockLayout.b :=
          le_trans (le_of_lt (lt_div_succ_mul nNew dynBlockLayout.b hb_pos))
            (by rw [hmbN]; exact Nat.mul_le_mul_right dynBlockLayout.b hlt_blk)
        have hbase_le : nNew / dynBlockLayout.b * dynBlockLayout.b ≤ nNew :=
          Nat.div_mul_le_self nNew _
        have htail_lt := sub_div_mul_lt nNew dynBlockLayout.b hb_pos
        have hr_rng := readRange_correct hstep hwcR (nNew / dynBlockLayout.b * dynBlockLayout.b)
          (nNew - nNew / dynBlockLayout.b * dynBlockLayout.b) mb st.blocks st.tailMem hrepB
          (by omega)
        have ham2 := ham mb st.blocks (.shrink (nNew / dynBlockLayout.b)) hrepB
          (by unfold dynBlockValid; omega)
        have hmul1 : (nNew - nNew / dynBlockLayout.b * dynBlockLayout.b) * Cwc ≤
            dynBlockLayout.b * Cwc := Nat.mul_le_mul_right Cwc (le_of_lt htail_lt)
        have hmul2 : (dynBlockLayout.b + 1) * (Cam + Cwc) =
            dynBlockLayout.b * Cwc + Cam + dynBlockLayout.b * Cam + Cwc := by ring
        omega

/-! ## Section 4: `SubgroupEntry w` (`w`-Slot Subgroup with `O(1)` Slot Allocation) -/

/-- A single `w`-slot subgroup in Section 5.3 (`fig:subgroup`): stores version `ver`, the `O(1)`
`DynamicSubgroup w` indexing unwritten block positions `B_u`, partner pointers `partner s = B_w`
for back-verification, and an `O(1)` free-slot allocator (`nextFresh` + `freeStack`). -/
structure SubgroupEntry (w : ℕ) where
  /-- Version number assigned to every chain stored in this subgroup. -/
  ver : ℕ
  /-- `O(1)` dynamic fusion-tree subgroup indexing unwritten block positions `B_u`. -/
  idx : DynamicSubgroup w
  /-- Back-pointer mapping active slot `s` to its written-area partner block `B_w`. -/
  partner : Fin w → ℕ
  /-- Next never-allocated slot index (`≤ w`) in the bump allocator. -/
  nextFresh : ℕ
  /-- LIFO stack of previously freed slots `< nextFresh` available for `O(1)` reuse. -/
  freeStack : List (Fin w)

/-- Empty subgroup of version `ver` (initialized in `O(1)` time). -/
@[expose] def SubgroupEntry.empty (w ver : ℕ) : SubgroupEntry w :=
  ⟨ver, DynamicSubgroup.empty w, fun _ => 0, 0, []⟩

/-- Version of an empty subgroup. -/
@[simp] theorem SubgroupEntry.empty_ver (w ver : ℕ) : (SubgroupEntry.empty w ver).ver = ver := rfl

/-- Underlying dynamic subgroup of an empty subgroup. -/
@[simp] theorem SubgroupEntry.empty_idx (w ver : ℕ) :
    (SubgroupEntry.empty w ver).idx = DynamicSubgroup.empty w := rfl

/-- Partner map of an empty subgroup. -/
@[simp] theorem SubgroupEntry.empty_partner (w ver : ℕ) :
    (SubgroupEntry.empty w ver).partner = fun _ => 0 := rfl

/-- Structural invariant of `SubgroupEntry w`. -/
@[expose] def SubgroupEntry.Inv {w : ℕ} (e : SubgroupEntry w) : Prop :=
  e.idx.Inv ∧
  e.nextFresh ≤ w ∧
  e.freeStack.Nodup ∧
  (∀ s ∈ e.freeStack, s.val < e.nextFresh ∧ e.idx.vals s = none) ∧
  (∀ s : Fin w, e.idx.vals s = none ↔ (s ∈ e.freeStack ∨ e.nextFresh ≤ s.val))

theorem SubgroupEntry.inv_empty (w ver : ℕ) : (SubgroupEntry.empty w ver).Inv := by
  refine ⟨DynamicSubgroup.inv_empty w, Nat.zero_le w, List.nodup_nil,
    fun _ h => by simp [SubgroupEntry.empty] at h,
    fun s => by simp [SubgroupEntry.empty, DynamicSubgroup.empty_vals]⟩

theorem SubgroupEntry.size_add_free_eq {w : ℕ} {e : SubgroupEntry w} (hinv : e.Inv) :
    e.idx.size + e.freeStack.length = e.nextFresh := by
  obtain ⟨hidx, hnf, hnd, hfree, hiff⟩ := hinv
  have h1 : (Finset.univ.filter fun s : Fin w => s.val < e.nextFresh).card = e.nextFresh := by
    have heq : (Finset.univ.filter fun s : Fin w => s.val < e.nextFresh) =
        (Finset.range e.nextFresh).attach.image
          (fun x => (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hnf⟩ : Fin w)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun hs => ⟨s.val, hs, rfl⟩, fun ⟨v, hv, hsv⟩ => by rw [← hsv]; exact hv⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  set A := Finset.univ.filter fun s : Fin w => (e.idx.vals s).isSome
  set F := e.freeStack.toFinset
  have hdisj : Disjoint A F := by
    rw [Finset.disjoint_left]
    intro s hsA hsF
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hsA
    have hnone := (hfree s (List.mem_toFinset.mp hsF)).2
    rw [hnone] at hsA; simp at hsA
  have hunion : A ∪ F = Finset.univ.filter fun s : Fin w => s.val < e.nextFresh := by
    ext s
    simp only [A, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro (hs | hs)
      · by_contra hge
        have hnone := (hiff s).mpr (Or.inr (by omega))
        rw [hnone] at hs; simp at hs
      · exact (hfree s hs).1
    · intro hlt
      cases hv : e.idx.vals s with
      | some _ => left; simp
      | none =>
        right
        rcases (hiff s).mp hv with hmem | hge
        · exact hmem
        · omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, h1, List.toFinset_card_of_nodup hnd, ← DynamicSubgroup.size_eq_card hidx] at hcard
  exact hcard.symm

theorem SubgroupEntry.size_le_w {w : ℕ} {e : SubgroupEntry w} (hinv : e.Inv) :
    e.idx.size ≤ w := by
  have h1 := SubgroupEntry.size_add_free_eq hinv
  have h2 := hinv.2.1
  omega

/-- Allocate a free slot and insert chain `(B_u, B_w)` into `e` in `O(1)` worst-case time.
Returns `none` iff `e.idx.size = w`. -/
def SubgroupEntry.insertChain {w : ℕ} (e : SubgroupEntry w) (B_u B_w : ℕ) :
    Option (Fin w × SubgroupEntry w) :=
  match e.freeStack with
  | s :: rest =>
    some (s, ⟨e.ver, e.idx.setSlot s (some B_u), Function.update e.partner s B_w,
      e.nextFresh, rest⟩)
  | [] =>
    if h : e.nextFresh < w then
      let s : Fin w := ⟨e.nextFresh, h⟩
      some (s, ⟨e.ver, e.idx.setSlot s (some B_u), Function.update e.partner s B_w,
        e.nextFresh + 1, []⟩)
    else
      none

/-- Delete slot `s` from `e` in `O(1)` worst-case time. -/
def SubgroupEntry.deleteChain {w : ℕ} (e : SubgroupEntry w) (s : Fin w) : SubgroupEntry w :=
  if (e.idx.vals s).isSome then
    ⟨e.ver, e.idx.setSlot s none, e.partner, e.nextFresh, s :: e.freeStack⟩
  else
    e

/-- Update partner block `B_w` of active slot `s` in `O(1)` worst-case time. -/
@[expose] def SubgroupEntry.updatePartner {w : ℕ} (e : SubgroupEntry w) (s : Fin w) (B_w' : ℕ) :
    SubgroupEntry w :=
  ⟨e.ver, e.idx, Function.update e.partner s B_w', e.nextFresh, e.freeStack⟩

/-- `updatePartner` updates `partner` via `Function.update`. -/
@[simp] theorem SubgroupEntry.updatePartner_partner {w : ℕ} (e : SubgroupEntry w)
    (s : Fin w) (B_w' : ℕ) :
    (e.updatePartner s B_w').partner = Function.update e.partner s B_w' := rfl

/-- `updatePartner` preserves `idx`. -/
@[simp] theorem SubgroupEntry.updatePartner_idx {w : ℕ} (e : SubgroupEntry w)
    (s : Fin w) (B_w' : ℕ) : (e.updatePartner s B_w').idx = e.idx := rfl

/-- `updatePartner` preserves `ver`. -/
@[simp] theorem SubgroupEntry.updatePartner_ver {w : ℕ} (e : SubgroupEntry w)
    (s : Fin w) (B_w' : ℕ) : (e.updatePartner s B_w').ver = e.ver := rfl

theorem SubgroupEntry.insertChain_spec {w : ℕ} {e : SubgroupEntry w} (hinv : e.Inv)
    (hsz : e.idx.size < w) {B_u B_w : ℕ} (hBu : B_u < 2 ^ w) :
    ∃ s e', e.insertChain B_u B_w = some (s, e') ∧
      e'.Inv ∧ e'.ver = e.ver ∧ e.idx.vals s = none ∧
      e'.idx.size = e.idx.size + 1 ∧
      e'.idx.vals = Function.update e.idx.vals s (some B_u) ∧
      e'.partner = Function.update e.partner s B_w := by
  obtain ⟨hidx, hnf, hnd, hfree, hiff⟩ := hinv
  have hsum := SubgroupEntry.size_add_free_eq ⟨hidx, hnf, hnd, hfree, hiff⟩
  unfold SubgroupEntry.insertChain
  cases hfs : e.freeStack with
  | cons s rest =>
    rw [hfs] at hnd hfree hiff hsum
    obtain ⟨hnotmem, hnd'⟩ := List.nodup_cons.mp hnd
    have hs_free : s.val < e.nextFresh ∧ e.idx.vals s = none := hfree s (by simp)
    have hidx' : (e.idx.setSlot s (some B_u)).Inv :=
      DynamicSubgroup.setSlot_inv hidx s (some B_u) (fun _ h => by cases h; exact hBu)
    have hsz' : (e.idx.setSlot s (some B_u)).size = e.idx.size + 1 := by
      rw [DynamicSubgroup.setSlot_size, hs_free.2]
    refine ⟨s, _, rfl, ⟨hidx', hnf, hnd', fun t ht => ?_, fun t => ?_⟩, rfl, hs_free.2,
      hsz', DynamicSubgroup.setSlot_vals _ _ _, rfl⟩
    · have hts : t ≠ s := fun h => hnotmem (h ▸ ht)
      have ht_old := hfree t (by simp [ht])
      refine ⟨ht_old.1, ?_⟩
      rw [DynamicSubgroup.setSlot_vals, Function.update_of_ne hts]; exact ht_old.2
    · rw [DynamicSubgroup.setSlot_vals]
      by_cases hts : t = s
      · subst hts
        simp only [Function.update_self, reduceCtorEq, false_iff, not_or]
        exact ⟨hnotmem, by omega⟩
      · rw [Function.update_of_ne hts, hiff t]
        simp [hts]
  | nil =>
    rw [hfs] at hfree hiff hsum
    have hlt : e.nextFresh < w := by simp at hsum; omega
    simp only [hlt, ↓reduceDIte]
    let s : Fin w := ⟨e.nextFresh, hlt⟩
    have hs_none : e.idx.vals s = none := (hiff s).mpr (Or.inr le_rfl)
    have hidx' : (e.idx.setSlot s (some B_u)).Inv :=
      DynamicSubgroup.setSlot_inv hidx s (some B_u) (fun _ h => by cases h; exact hBu)
    have hsz' : (e.idx.setSlot s (some B_u)).size = e.idx.size + 1 := by
      rw [DynamicSubgroup.setSlot_size, hs_none]
    refine ⟨s, _, rfl, ⟨hidx', by dsimp only; omega, List.nodup_nil,
      fun _ h => by simp at h, fun t => ?_⟩, rfl, hs_none, hsz', DynamicSubgroup.setSlot_vals _ _ _,
      rfl⟩
    rw [DynamicSubgroup.setSlot_vals]
    by_cases hts : t = s
    · subst hts; simp [s]
    · rw [Function.update_of_ne hts, hiff t]
      have hne_val : t.val ≠ e.nextFresh := fun h => hts (Fin.ext h)
      simp only [List.not_mem_nil, false_or]
      omega

theorem SubgroupEntry.deleteChain_spec {w : ℕ} {e : SubgroupEntry w} (hinv : e.Inv)
    {s : Fin w} (hs : (e.idx.vals s).isSome = true) :
    let e' := e.deleteChain s
    e'.Inv ∧ e'.ver = e.ver ∧
    e'.idx.size = e.idx.size - 1 ∧
    e'.idx.vals = Function.update e.idx.vals s none ∧
    e'.partner = e.partner := by
  obtain ⟨hidx, hnf, hnd, hfree, hiff⟩ := hinv
  have hnot_none : e.idx.vals s ≠ none := by
    intro h; rw [h] at hs; simp at hs
  have hs_not_free : s ∉ e.freeStack := fun h => hnot_none (hfree s h).2
  have hs_lt : s.val < e.nextFresh := by
    by_contra hge
    exact hnot_none ((hiff s).mpr (Or.inr (by omega)))
  have hidx' : (e.idx.setSlot s none).Inv :=
    DynamicSubgroup.setSlot_inv hidx s none (fun _ h => by simp at h)
  have hsz' : (e.idx.setSlot s none).size = e.idx.size - 1 := by
    rw [DynamicSubgroup.setSlot_size]
    cases hv : e.idx.vals s with
    | none => exact absurd hv hnot_none
    | some _ => rfl
  unfold SubgroupEntry.deleteChain
  rw [ite_eq_left_iff.mpr (fun h => absurd hs h)]
  refine ⟨⟨hidx', hnf, List.nodup_cons.mpr ⟨hs_not_free, hnd⟩, fun t ht => ?_, fun t => ?_⟩,
    rfl, hsz', DynamicSubgroup.setSlot_vals _ _ _, rfl⟩
  · simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨hs_lt, by rw [DynamicSubgroup.setSlot_vals]; simp⟩
    · have hts : t ≠ s := fun h => hs_not_free (h ▸ ht)
      have ht_old := hfree t ht
      refine ⟨ht_old.1, ?_⟩
      rw [DynamicSubgroup.setSlot_vals, Function.update_of_ne hts]; exact ht_old.2
  · rw [DynamicSubgroup.setSlot_vals]
    by_cases hts : t = s
    · subst hts; simp
    · rw [Function.update_of_ne hts, hiff t]
      simp [hts]

theorem SubgroupEntry.updatePartner_inv {w : ℕ} {e : SubgroupEntry w} (hinv : e.Inv)
    (s : Fin w) (B_w' : ℕ) :
    (e.updatePartner s B_w').Inv := hinv

/-! ## Section 5: Purification Cut-Point Theorem (`v' ≤ 2 * w - 2`) -/

/-- Partial sum `∑_{j = k}^{m - 1} c j`. -/
@[expose] def suffixSum (c : ℕ → ℕ) (m k : ℕ) : ℕ :=
  (Finset.range (m - k)).sum fun i => c (k + i)

/-- Formula for `suffixSum`. -/
theorem suffixSum_eq (c : ℕ → ℕ) (m k : ℕ) :
    suffixSum c m k = (Finset.range (m - k)).sum (fun i => c (k + i)) := rfl

theorem suffixSum_step (c : ℕ → ℕ) {k m : ℕ} (hk : k < m) :
    suffixSum c m k = c k + suffixSum c m (k + 1) := by
  unfold suffixSum
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + (i + 1) = k + 1 + i by omega]

private theorem two_pow_le_three_pow_double_sub_two : ∀ w : ℕ, 2 ≤ w → 2 ^ w ≤ 3 ^ (2 * w - 2) := by
  intro w hw
  induction w with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have hexp : 2 * (k + 1) - 2 = (2 * k - 2) + 2 := by omega
      have h9 : 3 ^ 2 = 9 := by decide
      rw [hexp, Nat.pow_add 3 (2 * k - 2) 2, h9, Nat.pow_succ 2 k]
      omega

/-- Scan downward from `k` to `0` for the largest `v' ≤ k` satisfying
`c v' ≤ 2 * suffixSum c m (v' + 1)`. -/
@[expose] def findPurifyCut (c : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if c (k + 1) ≤ 2 * suffixSum c m (k + 2) then k + 1
    else findPurifyCut c m k

/-- **Purification cut-point existence (`main.tex` Section 5.3, L1675–1679)**:
Whenever `w ≥ 2`, `c (2 * w - 1) ≥ 1`, and `∑_{j < 2*w} c j < 2 ^ w`,
`findPurifyCut c (2*w) (2*w - 2)` returns a version `v' ≤ 2 * w - 2` satisfying
`c v' ≤ 2 * ∑_{j = v'+1}^{2*w - 1} c j`. -/
theorem findPurifyCut_spec {w : ℕ} (hw : 2 ≤ w) (c : ℕ → ℕ)
    (hlast : 1 ≤ c (2 * w - 1)) (htot : suffixSum c (2 * w) 0 < 2 ^ w) :
    let v' := findPurifyCut c (2 * w) (2 * w - 2)
    v' ≤ 2 * w - 2 ∧ c v' ≤ 2 * suffixSum c (2 * w) (v' + 1) := by
  have haux : ∀ k, k ≤ 2 * w - 2 →
      (∀ j, k < j → j ≤ 2 * w - 2 → 2 * suffixSum c (2 * w) (j + 1) < c j) →
      let v' := findPurifyCut c (2 * w) k
      v' ≤ k ∧ c v' ≤ 2 * suffixSum c (2 * w) (v' + 1) := by
    intro k
    induction k with
    | zero =>
      intro _ hall
      dsimp only [findPurifyCut]
      refine ⟨le_rfl, ?_⟩
      by_contra hgt
      have hgrow : ∀ d, d ≤ 2 * w - 1 → 3 ^ d ≤ suffixSum c (2 * w) (2 * w - 1 - d) := by
        intro d
        induction d with
        | zero =>
          intro _
          have h1 : 2 * w - 1 - 0 = 2 * w - 1 := by omega
          rw [h1, Nat.pow_zero, suffixSum_step c (by omega)]
          omega
        | succ d ihd =>
          intro hd
          have hih := ihd (by omega)
          set j := 2 * w - 1 - (d + 1)
          have hj1 : j + 1 = 2 * w - 1 - d := by omega
          have hcj : 2 * suffixSum c (2 * w) (j + 1) < c j := by
            by_cases hj0 : j = 0
            · rw [hj0]; omega
            · exact hall j (by omega) (by omega)
          have hstep := suffixSum_step c (k := j) (m := 2 * w) (by omega)
          rw [hj1] at hcj hstep
          rw [Nat.pow_succ]
          omega
      have h0 := hgrow (2 * w - 1) le_rfl
      have hsub : 2 * w - 1 - (2 * w - 1) = 0 := Nat.sub_self _
      rw [hsub] at h0
      have h3 : 2 ^ w ≤ 3 ^ (2 * w - 1) := by
        calc 2 ^ w ≤ 3 ^ (2 * w - 2) := two_pow_le_three_pow_double_sub_two w hw
          _ ≤ 3 ^ (2 * w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    | succ k ih =>
      intro hkle hall
      unfold findPurifyCut
      split_ifs with hcut
      · exact ⟨le_rfl, hcut⟩
      · have hres := ih (by omega) (fun j hj1 hj2 => by
          by_cases hjk : j = k + 1
          · rw [hjk]; change 2 * suffixSum c (2 * w) (k + 2) < c (k + 1); omega
          · exact hall j (by omega) hj2)
        exact ⟨le_trans hres.1 (Nat.le_succ k), hres.2⟩
  exact haux (2 * w - 2) le_rfl (fun _ hj1 hj2 => by omega)

/-- Exact `ℕ` gold-coin inequality used in `purify` (`main.tex` L1772, L1787):
if `k` half-full subgroups (`w ≤ 2 * size`) lie in `v' .. v - 1` with total chains `≤ 3 * y`,
and `goldNum' + y ≤ goldNum`, then `k + (6 * goldNum') / w ≤ (6 * goldNum) / w`. -/
theorem purify_gold_pays {w k y goldNum goldNum' : ℕ} (hw : 0 < w)
    (hk : k * w ≤ 6 * y) (hgold : goldNum' + y ≤ goldNum) :
    k + (6 * goldNum') / w ≤ (6 * goldNum) / w := by
  have hk_le : k ≤ (6 * y) / w := (Nat.le_div_iff_mul_le hw).mpr hk
  have hadd : (6 * y) / w + (6 * goldNum') / w ≤ (6 * y + 6 * goldNum') / w :=
    Nat.div_add_div_le_add_div
  have hmono : (6 * y + 6 * goldNum') / w ≤ (6 * goldNum) / w :=
    Nat.div_le_div_right (by omega)
  omega

/-! ## Section 6: Multi-Word `O(1)` Bitvector Helpers (`64 * w` Bits in `64` Words) -/

/-- Find the smallest offset `k ∈ [start, limit)` where `bv.testBit k = false`, or `limit` if all
bits in `[start, limit)` are `true`. On a `64`-word bitvector (`limit ≤ 64 * w`), implemented via
at most `64` calls to `wordCTZ` (`O(1)` worst-case). -/
def bvFirstZero (bv : ℕ) (limit : ℕ) : ℕ → ℕ
  | k =>
    if h : k < limit then
      if bv.testBit k then bvFirstZero bv limit (k + 1) else k
    else limit
termination_by k => limit - k

theorem bvFirstZero_spec (bv limit : ℕ) :
    ∀ k ≤ limit,
      k ≤ bvFirstZero bv limit k ∧
      bvFirstZero bv limit k ≤ limit ∧
      (∀ j, k ≤ j → j < bvFirstZero bv limit k → bv.testBit j = true) ∧
      (bvFirstZero bv limit k < limit → bv.testBit (bvFirstZero bv limit k) = false) := by
  intro k
  induction hrem : limit - k generalizing k with
  | zero =>
    intro hkl
    have heq : k = limit := by omega
    subst heq
    unfold bvFirstZero
    simp only [lt_self_iff_false, ↓reduceDIte]
    exact ⟨le_rfl, le_rfl, fun _ h1 h2 => by omega, False.elim⟩
  | succ rem ih =>
    intro hkl
    have hlt : k < limit := by omega
    unfold bvFirstZero
    simp only [hlt, ↓reduceDIte]
    cases hb : bv.testBit k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_rfl, le_of_lt hlt, fun _ h1 h2 => by omega, fun _ => hb⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨by omega, h2, fun j hj1 hj2 => ?_, h4⟩
      by_cases hjk : j = k
      · subst hjk; exact hb
      · exact h3 j (by omega) hj2

/-- Shift a bitvector right by `d` bits (`bv >>> d`), preserving exact bit semantics. -/
theorem bv_shiftRight_testBit (bv d k : ℕ) :
    (bv >>> d).testBit k = bv.testBit (k + d) := by
  rw [Nat.testBit_shiftRight, Nat.add_comm]

/-- Truncate a bitvector to its low `len` bits (`bv % 2 ^ len`), clearing all bits `≥ len`. -/
theorem bv_trunc_testBit (bv len k : ℕ) :
    (bv % 2 ^ len).testBit k = if k < len then bv.testBit k else false := by
  rw [Nat.testBit_mod_two_pow]
  by_cases h : k < len <;> simp [h]

end Papers.arxiv_1803_09675

