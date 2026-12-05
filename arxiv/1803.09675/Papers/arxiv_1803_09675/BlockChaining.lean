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

public import Papers.arxiv_1803_09675.BlockLayout
import Mathlib.Tactic.Linarith

/-!
# Generalized In-Place Block-Chaining Engine

This module formalizes the generalized in-place block-chaining array engine of Kammer and Sajenko
(`arXiv:1803.09675`, Section 2), parameterized by a `BlockLayout`.

## Main definitions

* `BlockLayout.isChainedWritten`, `BlockLayout.isChainedUnwritten`: decidable chain predicates.
* `BlockLayout.view`, `BlockLayout.read`, `BlockLayout.write`: constant-time block-chaining
  operations with exact memory-access cost accounting.

## Main results

* `BlockLayout.view_init`, `BlockLayout.read_fst_eq_view`, `BlockLayout.view_write`: full
  functional correctness of `init`, `read`, and `write` on arbitrary uninitialized memory.
* `BlockLayout.write_preserves_unwrittenExtra`, `BlockLayout.view_writeUnwrittenExtra`:
  bidirectional non-interference between array operations and extra words in unwritten blocks.
* `BlockLayout.bounded_write`: preservation of `w`-bit word bounds (`Fits w`).
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

namespace BlockLayout

variable (L : BlockLayout)

/-! ## Section 1: In-Place Block-Chaining Operations -/

/-- Decidable check whether written-area block `B_w < threshold` is chained to some unwritten
block `B_u ∈ [threshold, numBlocks)`. -/
def isChainedWritten (s : BlockChainedState) (B_w : ℕ) : Bool :=
  let B_u := s.mem (L.ptrAddr B_w)
  decide (B_w < s.threshold ∧ s.threshold ≤ B_u ∧ B_u < s.numBlocks ∧ s.mem (L.ptrAddr B_u) = B_w)

/-- Decidable check whether unwritten-area block `B_u ∈ [threshold, numBlocks)` is chained to
some written block `B_w < threshold`. -/
def isChainedUnwritten (s : BlockChainedState) (B_u : ℕ) : Bool :=
  let B_w := s.mem (L.ptrAddr B_u)
  decide (s.threshold ≤ B_u ∧ B_u < s.numBlocks ∧ B_w < s.threshold ∧ s.mem (L.ptrAddr B_w) = B_u)

/-- Logical value of index `i` represented by `s` (matching Figure 1, `fig:blockStates`). -/
def view (s : BlockChainedState) (i : ℕ) : ℕ :=
  if s.fullInit then
    s.mem i
  else if i / L.b < s.threshold then
    if L.isChainedWritten s (i / L.b) then s.initVal else s.mem (L.cell (i / L.b) (i % L.b))
  else if L.isChainedUnwritten s (i / L.b) then
    s.mem (L.chainedDataAddr (s.mem (L.ptrAddr (i / L.b))) (i / L.b) (i % L.b))
  else
    s.initVal

/-- Constant-time `read(i)` returning `(value, memoryAccessCost)`. -/
def read (s : BlockChainedState) (i : ℕ) : ℕ × ℕ :=
  if s.fullInit then
    (s.mem i, 1)
  else if i / L.b < s.threshold then
    if L.isChainedWritten s (i / L.b) then (s.initVal, 2)
    else (s.mem (L.cell (i / L.b) (i % L.b)), 3)
  else if L.isChainedUnwritten s (i / L.b) then
    (s.mem (L.chainedDataAddr (s.mem (L.ptrAddr (i / L.b))) (i / L.b) (i % L.b)), 3)
  else
    (s.initVal, 2)

/-- `read` returns the exact logical view. -/
theorem read_fst_eq_view (s : BlockChainedState) (i : ℕ) : (L.read s i).1 = L.view s i := by
  unfold read view; split_ifs <;> rfl

/-- `read` performs at most `3` memory accesses in worst-case constant time. -/
theorem read_cost_le (s : BlockChainedState) (i : ℕ) : (L.read s i).2 ≤ 3 := by
  unfold read; split_ifs <;> omega

/-- `init` sets every logical entry `< N * b` to `x`, regardless of the arbitrary contents of
`mem`. -/
theorem view_init (N x : ℕ) (mem : ℕ → ℕ) {i : ℕ} (hi : i < N * L.b) :
    L.view (BlockChainedState.init N x mem).1 i = x := by
  have hN : N ≠ 0 := by rintro rfl; simp at hi
  unfold view isChainedUnwritten; simp [hN]

/-- Two states agreeing on metadata and on memory cells `< numBlocks * b` have identical logical
views below `numBlocks * b`. -/
theorem view_congr_below {s₁ s₂ : BlockChainedState}
    (hN : s₁.numBlocks = s₂.numBlocks) (hf : s₁.fullInit = s₂.fullInit)
    (ht : s₁.threshold = s₂.threshold) (hi : s₁.initVal = s₂.initVal)
    (hmem : ∀ a < s₁.numBlocks * L.b, s₁.mem a = s₂.mem a) {k : ℕ}
    (hk : k < s₁.numBlocks * L.b) :
    L.view s₁ k = L.view s₂ k := by
  have hb := L.b_pos; have hfit := L.hfit
  have hcell_lt (B o : ℕ) (hB : B < s₁.numBlocks) (ho : o < L.b) :
      L.cell B o < s₁.numBlocks * L.b := by
    have : (B + 1) * L.b ≤ s₁.numBlocks * L.b := Nat.mul_le_mul_right L.b hB
    rw [Nat.add_mul, Nat.one_mul] at this; simp only [cell_eq]; omega
  have hptr (B : ℕ) (hB : B < s₁.numBlocks) : s₁.mem (L.ptrAddr B) = s₂.mem (L.ptrAddr B) :=
    hmem _ (hcell_lt B 0 hB hb)
  have hBk : k / L.b < s₁.numBlocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcw_eq : L.isChainedWritten s₁ (k / L.b) = L.isChainedWritten s₂ (k / L.b) := by
    unfold isChainedWritten; dsimp only; rw [ht, hN, hptr (k / L.b) hBk]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (hptr _ (hN ▸ h3)).symm.trans h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (hptr _ (hN ▸ h3)).trans h4⟩⟩
  have hcu_eq : L.isChainedUnwritten s₁ (k / L.b) = L.isChainedUnwritten s₂ (k / L.b) := by
    unfold isChainedUnwritten; dsimp only; rw [ht, hN, hptr (k / L.b) hBk]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (hptr _ (by omega)).symm.trans h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (hptr _ (by omega)).trans h4⟩⟩
  unfold view; rw [hf, ht, hi, hcw_eq, hcu_eq]; cases s₂.fullInit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hBt : k / L.b < s₂.threshold
    · simp only [hBt, ↓reduceIte]; cases L.isChainedWritten s₂ (k / L.b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hmem _ (hcell_lt (k / L.b) (k % L.b) hBk (Nat.mod_lt k hb))
      · rfl
    · simp only [hBt, ↓reduceIte]; cases hcu : L.isChainedUnwritten s₂ (k / L.b)
      · rfl
      · simp only [↓reduceIte, hptr (k / L.b) hBk]
        unfold isChainedUnwritten at hcu; simp only [decide_eq_true_eq] at hcu
        have hw_lt : s₂.mem (L.ptrAddr (k / L.b)) < s₁.numBlocks := by omega
        apply hmem; rw [chainedDataAddr_eq_ite]; split_ifs with hlt
        · exact hcell_lt _ _ hw_lt (by rw [userInWritten_eq] at hlt; omega)
        · exact hcell_lt _ _ hBk (by have := Nat.mod_lt k hb; rw [userInWritten_eq] at hlt ⊢; omega)
  · simp only [↓reduceIte]; exact hmem k hk

/-! ### Low-level memory-update primitives for `write` -/

private theorem cell_not_in_other_block {B B' o lo hi : ℕ}
    (ho : o < L.b) (hhi : hi ≤ L.b) (hne : B' ≠ B) :
    ¬ (B * L.b + lo ≤ B' * L.b + o ∧ B' * L.b + o < B * L.b + hi) := by
  rintro ⟨hlo, hlt⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have : (B' + 1) * L.b ≤ B * L.b := Nat.mul_le_mul_right L.b h
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · have : (B + 1) * L.b ≤ B' * L.b := Nat.mul_le_mul_right L.b h
    rw [Nat.add_mul, Nat.one_mul] at this; omega

private def writeBlock (mem : ℕ → ℕ) (B : ℕ) (vals : ℕ → ℕ) : ℕ → ℕ :=
  fun a => if B * L.b ≤ a ∧ a < (B + 1) * L.b then vals (a - B * L.b) else mem a

private theorem writeBlock_cell {mem : ℕ → ℕ} {B r : ℕ} {vals : ℕ → ℕ} (hr : r < L.b) :
    L.writeBlock mem B vals (L.cell B r) = vals r := by
  unfold writeBlock; simp only [cell_eq]
  have h2 : B * L.b + r < (B + 1) * L.b := by rw [Nat.add_mul, Nat.one_mul]; omega
  simp [h2]

private theorem writeBlock_of_ne_block {mem : ℕ → ℕ} {B B' r : ℕ} {vals : ℕ → ℕ}
    (hr : r < L.b) (hne : B' ≠ B) :
    L.writeBlock mem B vals (L.cell B' r) = mem (L.cell B' r) := by
  unfold writeBlock; simp only [cell_eq]
  have h := L.cell_not_in_other_block (lo := 0) (hi := L.b) hr le_rfl hne
  rw [Nat.add_mul, Nat.one_mul]
  simp [show ¬ (B * L.b ≤ B' * L.b + r ∧ B' * L.b + r < B * L.b + L.b) from by omega]

private theorem writeBlock_ptr_of_ne {mem : ℕ → ℕ} {B B' : ℕ} {vals : ℕ → ℕ} (hne : B' ≠ B) :
    L.writeBlock mem B vals (L.ptrAddr B') = mem (L.ptrAddr B') :=
  L.writeBlock_of_ne_block L.b_pos hne

private theorem writeBlock_outside {mem : ℕ → ℕ} {B a : ℕ} {vals : ℕ → ℕ}
    (ha : a < B * L.b ∨ (B + 1) * L.b ≤ a) :
    L.writeBlock mem B vals a = mem a := by
  unfold writeBlock; simp [show ¬ (B * L.b ≤ a ∧ a < (B + 1) * L.b) by omega]

private theorem writeBlock_chainedData {mem vals : ℕ → ℕ} {B B_w B_u r : ℕ}
    (hr : r < L.b) (h1 : B_w ≠ B) (h2 : B_u ≠ B) :
    L.writeBlock mem B vals (L.chainedDataAddr B_w B_u r) = mem (L.chainedDataAddr B_w B_u r) := by
  have hfit := L.hfit; rw [chainedDataAddr_eq_ite]; split_ifs with hlt
  · exact L.writeBlock_of_ne_block (by rw [userInWritten_eq] at hlt; omega) h1
  · exact L.writeBlock_of_ne_block (by rw [userInWritten_eq] at hlt ⊢; omega) h2

private def breakUnintended (N t B_w : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let u := mem (L.ptrAddr B_w)
  if t ≤ u ∧ u < N ∧ mem (L.ptrAddr u) = B_w then Function.update mem (L.ptrAddr u) u else mem

private theorem breakUnintended_of_not_ptr_ge {N t B_w a : ℕ} {mem : ℕ → ℕ}
    (h : ∀ u, t ≤ u → u < N → a ≠ L.ptrAddr u) :
    L.breakUnintended N t B_w mem a = mem a := by
  unfold breakUnintended; split_ifs with hc
  · exact Function.update_of_ne (h _ hc.1 hc.2.1) _ _
  · rfl

private theorem breakUnintended_cell_lt {N t B_w B' r : ℕ} {mem : ℕ → ℕ}
    (hB' : B' < t) (hr : r < L.b) :
    L.breakUnintended N t B_w mem (L.cell B' r) = mem (L.cell B' r) :=
  L.breakUnintended_of_not_ptr_ge fun u hu _ hEq => by
    have ⟨hB, _⟩ := L.cell_inj hr L.b_pos hEq; omega

private theorem breakUnintended_ptr_lt {N t B_w B' : ℕ} {mem : ℕ → ℕ} (hB' : B' < t) :
    L.breakUnintended N t B_w mem (L.ptrAddr B') = mem (L.ptrAddr B') :=
  L.breakUnintended_cell_lt hB' L.b_pos

private theorem breakUnintended_chainedData {N t B_w w' u' r : ℕ} {mem : ℕ → ℕ} (hr : r < L.b) :
    L.breakUnintended N t B_w mem (L.chainedDataAddr w' u' r) =
      mem (L.chainedDataAddr w' u' r) :=
  L.breakUnintended_of_not_ptr_ge fun _ _ _ => L.chainedDataAddr_ne_ptrAddr hr

private theorem breakUnintended_not_chained_self {N t B_w u : ℕ} {mem : ℕ → ℕ}
    (hB : B_w < t) (hu1 : t ≤ u) (hu2 : u < N) :
    ¬ (L.breakUnintended N t B_w mem (L.ptrAddr B_w) = u ∧
       L.breakUnintended N t B_w mem (L.ptrAddr u) = B_w) := by
  rw [L.breakUnintended_ptr_lt hB]; rintro ⟨hptr, h2⟩
  unfold breakUnintended at h2; rw [hptr] at h2; split_ifs at h2 with hc
  · rw [Function.update_self] at h2; omega
  · exact hc ⟨hu1, hu2, h2⟩

private theorem breakUnintended_ptr_ge_lt_iff {N t B_w B' u : ℕ} {mem : ℕ → ℕ}
    (hB' : B' < t) (hneq : B' ≠ B_w) (hu1 : t ≤ u) (hu2 : u < N) :
    L.breakUnintended N t B_w mem (L.ptrAddr u) = B' ↔ mem (L.ptrAddr u) = B' := by
  unfold breakUnintended; split_ifs with hc
  · by_cases hEq : u = mem (L.ptrAddr B_w)
    · subst hEq; rw [Function.update_self]
      exact ⟨fun h => by omega, fun h => absurd (hc.2.2.symm.trans h) hneq.symm⟩
    · have hp : L.ptrAddr u ≠ L.ptrAddr (mem (L.ptrAddr B_w)) := fun h =>
        hEq (L.cell_inj L.b_pos L.b_pos h).1
      rw [Function.update_of_ne hp]
  · rfl

private def writeChainedPair (mem : ℕ → ℕ) (B_w B_u : ℕ) (vals : ℕ → ℕ) : ℕ → ℕ :=
  fun a =>
    if a = L.ptrAddr B_w then B_u
    else if a = L.ptrAddr B_u then B_w
    else if L.cell B_w (1 + L.cW) ≤ a ∧ a < L.cell B_w L.b then
      vals (a - L.cell B_w (1 + L.cW))
    else if L.cell B_u (1 + L.cU) ≤ a ∧ a < L.cell B_u (1 + L.cU + L.userInUnwritten) then
      vals (L.userInWritten + (a - L.cell B_u (1 + L.cU)))
    else
      mem a

private theorem writeChainedPair_ptr_w {mem : ℕ → ℕ} {B_w B_u : ℕ} {vals : ℕ → ℕ} :
    L.writeChainedPair mem B_w B_u vals (L.ptrAddr B_w) = B_u := by
  simp [writeChainedPair]

private theorem writeChainedPair_ptr_u {mem : ℕ → ℕ} {B_w B_u : ℕ} {vals : ℕ → ℕ}
    (hne : B_w ≠ B_u) :
    L.writeChainedPair mem B_w B_u vals (L.ptrAddr B_u) = B_w := by
  have hp : L.ptrAddr B_u ≠ L.ptrAddr B_w := fun h =>
    hne (L.cell_inj L.b_pos L.b_pos h).1.symm
  simp [writeChainedPair, hp]

private theorem writeChainedPair_data {mem : ℕ → ℕ} {B_w B_u r : ℕ} {vals : ℕ → ℕ}
    (hne : B_w ≠ B_u) (hr : r < L.b) :
    L.writeChainedPair mem B_w B_u vals (L.chainedDataAddr B_w B_u r) = vals r := by
  have hfit := L.hfit
  have hnp := (L.chained_rearrangement hne).2.2.1 ⟨r, hr⟩
  by_cases hlt : r < L.userInWritten
  · have haddr : L.chainedDataAddr B_w B_u r = L.cell B_w (1 + L.cW + r) := by
      rw [L.chainedDataAddr_of_lt hlt]
    rw [haddr] at hnp ⊢
    unfold writeChainedPair
    have hlo : L.cell B_w (1 + L.cW) ≤ L.cell B_w (1 + L.cW + r) := by simp only [cell_eq]; omega
    have hhi : L.cell B_w (1 + L.cW + r) < L.cell B_w L.b := by
      rw [userInWritten_eq] at hlt; simp only [cell_eq]; omega
    simp only [hnp.1, hnp.2, hlo, hhi, and_self, ↓reduceIte]
    congr 1; simp only [cell_eq]; omega
  · have haddr : L.chainedDataAddr B_w B_u r = L.cell B_u (1 + L.cU + (r - L.userInWritten)) := by
      rw [L.chainedDataAddr_of_ge hlt]
    rw [haddr] at hnp ⊢
    unfold writeChainedPair
    have hnotw : ¬ (L.cell B_w (1 + L.cW) ≤ L.cell B_u (1 + L.cU + (r - L.userInWritten)) ∧
        L.cell B_u (1 + L.cU + (r - L.userInWritten)) < L.cell B_w L.b) :=
      L.cell_not_in_other_block (by rw [userInWritten_eq] at hlt ⊢; omega) le_rfl hne.symm
    have hlo : L.cell B_u (1 + L.cU) ≤ L.cell B_u (1 + L.cU + (r - L.userInWritten)) := by
      simp only [cell_eq]; omega
    have hhi : L.cell B_u (1 + L.cU + (r - L.userInWritten)) <
        L.cell B_u (1 + L.cU + L.userInUnwritten) := by
      have := L.userInWritten_add_userInUnwritten
      simp only [cell_eq]; omega
    simp only [hnp.1, hnp.2, hnotw, hlo, hhi, and_self, ↓reduceIte]
    congr 1; simp only [cell_eq]; omega

private theorem writeChainedPair_of_other_block {mem : ℕ → ℕ} {B_w B_u B' o : ℕ}
    {vals : ℕ → ℕ} (ho : o < L.b) (h1 : B' ≠ B_w) (h2 : B' ≠ B_u) :
    L.writeChainedPair mem B_w B_u vals (L.cell B' o) = mem (L.cell B' o) := by
  have hfit := L.hfit; unfold writeChainedPair; simp only [ptrAddr_eq]
  have c1 : L.cell B' o ≠ L.cell B_w 0 := fun h => h1 (L.cell_inj ho L.b_pos h).1
  have c2 : L.cell B' o ≠ L.cell B_u 0 := fun h => h2 (L.cell_inj ho L.b_pos h).1
  have c3 := L.cell_not_in_other_block (lo := 1 + L.cW) (hi := L.b) ho le_rfl h1
  have c4 := L.cell_not_in_other_block (lo := 1 + L.cU) (hi := 1 + L.cU + L.userInUnwritten) ho
    (by rw [userInUnwritten_eq]; omega) h2
  simp only [c1, c2, ↓reduceIte]; simp only [cell_eq, c3, c4, ↓reduceIte]

private theorem writeChainedPair_ptr_of_other {mem : ℕ → ℕ} {B_w B_u B' : ℕ}
    {vals : ℕ → ℕ} (h1 : B' ≠ B_w) (h2 : B' ≠ B_u) :
    L.writeChainedPair mem B_w B_u vals (L.ptrAddr B') = mem (L.ptrAddr B') :=
  L.writeChainedPair_of_other_block L.b_pos h1 h2

private theorem writeChainedPair_other_chainedData {mem vals : ℕ → ℕ}
    {B_w B_u w' u' r : ℕ} (hr : r < L.b)
    (hw1 : w' ≠ B_w) (hw2 : w' ≠ B_u) (hu1 : u' ≠ B_w) (hu2 : u' ≠ B_u) :
    L.writeChainedPair mem B_w B_u vals (L.chainedDataAddr w' u' r) =
      mem (L.chainedDataAddr w' u' r) := by
  have hfit := L.hfit
  rw [chainedDataAddr_eq_ite]
  split_ifs with hlt
  · exact L.writeChainedPair_of_other_block (by rw [userInWritten_eq] at hlt; omega) hw1 hw2
  · exact L.writeChainedPair_of_other_block (by rw [userInWritten_eq] at hlt ⊢; omega) hu1 hu2

private theorem writeChainedPair_unwrittenExtra {mem : ℕ → ℕ} {B_w B_u B_e j : ℕ}
    {vals : ℕ → ℕ} (hj : j < L.cU) (hBw : B_e ≠ B_w) :
    L.writeChainedPair mem B_w B_u vals (L.unwrittenExtraAddr B_e j) =
      mem (L.unwrittenExtraAddr B_e j) := by
  have hfit := L.hfit
  by_cases hBu : B_e = B_u
  · subst hBu
    unfold writeChainedPair; simp only [unwrittenExtraAddr_eq, ptrAddr_eq, cell_eq]
    have h1 : B_e * L.b + (1 + j) ≠ B_w * L.b + 0 := fun h =>
      hBw (L.cell_inj (by omega) L.b_pos h).1
    have h2 : B_e * L.b + (1 + j) ≠ B_e * L.b + 0 := by omega
    have h3 : ¬ (B_w * L.b + (1 + L.cW) ≤ B_e * L.b + (1 + j) ∧
        B_e * L.b + (1 + j) < B_w * L.b + L.b) :=
      L.cell_not_in_other_block (by omega) le_rfl hBw
    have h4 : ¬ (B_e * L.b + (1 + L.cU) ≤ B_e * L.b + (1 + j) ∧
        B_e * L.b + (1 + j) < B_e * L.b + (1 + L.cU + L.userInUnwritten)) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  · exact L.writeChainedPair_of_other_block (by omega) hBw hBu

private theorem writeChainedPair_outside {mem : ℕ → ℕ} {B_w B_u N a : ℕ} {vals : ℕ → ℕ}
    (hw : B_w < N) (hu : B_u < N) (ha : N * L.b ≤ a) :
    L.writeChainedPair mem B_w B_u vals a = mem a := by
  have hfit := L.hfit
  have hb := L.b_pos
  have hBw : (B_w + 1) * L.b ≤ N * L.b := Nat.mul_le_mul_right L.b hw
  have hBu : (B_u + 1) * L.b ≤ N * L.b := Nat.mul_le_mul_right L.b hu
  rw [Nat.add_mul, Nat.one_mul] at hBw hBu
  unfold writeChainedPair; simp only [ptrAddr_eq, cell_eq, userInUnwritten_eq]
  have h1 : a ≠ B_w * L.b + 0 := by omega
  have h2 : a ≠ B_u * L.b + 0 := by omega
  have h3 : ¬ (B_w * L.b + (1 + L.cW) ≤ a ∧ a < B_w * L.b + L.b) := by omega
  have h4 : ¬ (B_u * L.b + (1 + L.cU) ≤ a ∧ a < B_u * L.b + (1 + L.cU + (L.cW + 1))) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

private def readChainedBlock (mem : ℕ → ℕ) (B_w B_u : ℕ) (r : ℕ) : ℕ :=
  mem (L.chainedDataAddr B_w B_u r)

private def promoteChainedBoundary (N t B_w' : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let vals := L.readChainedBlock mem B_w' t
  let mem₁ := L.writeBlock mem t vals
  L.breakUnintended N (t + 1) t mem₁

private def finalizeUnchainedBlock (N t' B : ℕ) (vals : ℕ → ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  L.breakUnintended N t' B (L.writeBlock mem B vals)

/-- Full in-place `write(i, x)` operation implementing all four Katoh-Goto cases generalized
to block layout `L`, returning `(nextState, memoryAccessCost)`. -/
def write (s : BlockChainedState) (i x : ℕ) : BlockChainedState × ℕ :=
  if s.fullInit then
    ({ s with mem := Function.update s.mem i x }, 1)
  else if i / L.b < s.threshold then
    if !L.isChainedWritten s (i / L.b) then
      let mem₁ := Function.update s.mem (L.cell (i / L.b) (i % L.b)) x
      let mem₂ :=
        if i % L.b = 0 then L.breakUnintended s.numBlocks s.threshold (i / L.b) mem₁ else mem₁
      ({ s with mem := mem₂ }, 3)
    else
      let B_u := s.mem (L.ptrAddr (i / L.b))
      let t' := s.threshold + 1
      let initWith := fun k => if k = i % L.b then x else s.initVal
      let mem_final :=
        if B_u = s.threshold then
          let mem₁ := L.promoteChainedBoundary s.numBlocks s.threshold (i / L.b) s.mem
          L.finalizeUnchainedBlock s.numBlocks t' (i / L.b) initWith mem₁
        else if !L.isChainedUnwritten s s.threshold then
          let valsU := L.readChainedBlock s.mem (i / L.b) B_u
          let mem₁ := L.writeChainedPair s.mem s.threshold B_u valsU
          L.finalizeUnchainedBlock s.numBlocks t' (i / L.b) initWith mem₁
        else
          let B_w' := s.mem (L.ptrAddr s.threshold)
          let valsU := L.readChainedBlock s.mem (i / L.b) B_u
          let mem₁ := L.promoteChainedBoundary s.numBlocks s.threshold B_w' s.mem
          let mem₂ := L.writeChainedPair mem₁ B_w' B_u valsU
          L.finalizeUnchainedBlock s.numBlocks t' (i / L.b) initWith mem₂
      ({ s with fullInit := decide (t' = s.numBlocks), threshold := t', mem := mem_final },
        5 * L.b + 6)
  else if L.isChainedUnwritten s (i / L.b) then
    let B_w := s.mem (L.ptrAddr (i / L.b))
    let mem₁ := Function.update s.mem (L.chainedDataAddr B_w (i / L.b) (i % L.b)) x
    ({ s with mem := mem₁ }, 2)
  else
    let t' := s.threshold + 1
    let initWith := fun k => if k = i % L.b then x else s.initVal
    let mem_final :=
      if i / L.b = s.threshold then
        L.finalizeUnchainedBlock s.numBlocks t' s.threshold initWith s.mem
      else if !L.isChainedUnwritten s s.threshold then
        L.writeChainedPair s.mem s.threshold (i / L.b) initWith
      else
        let B_w' := s.mem (L.ptrAddr s.threshold)
        let mem₁ := L.promoteChainedBoundary s.numBlocks s.threshold B_w' s.mem
        L.writeChainedPair mem₁ B_w' (i / L.b) initWith
    ({ s with fullInit := decide (t' = s.numBlocks), threshold := t', mem := mem_final },
      5 * L.b + 6)

/-! ## Section 3: Invariants, Bounds, and Extra-Buffer Non-Interference -/

/-- Worst-case cost bound of `write`: at most `5 * b + 6` memory accesses. -/
theorem write_cost_le (s : BlockChainedState) (i x : ℕ) : (L.write s i x).2 ≤ 5 * L.b + 6 := by
  unfold write; cases s.fullInit
  · by_cases h2 : i / L.b < s.threshold
    · cases L.isChainedWritten s (i / L.b) <;> simp [h2]
    · cases L.isChainedUnwritten s (i / L.b) <;> simp [h2]
  · simp

/-- `write` preserves `numBlocks`. -/
theorem write_numBlocks (s : BlockChainedState) (i x : ℕ) :
    (L.write s i x).1.numBlocks = s.numBlocks := by
  unfold write; cases s.fullInit
  · by_cases h2 : i / L.b < s.threshold
    · cases L.isChainedWritten s (i / L.b) <;> simp [h2]
    · cases L.isChainedUnwritten s (i / L.b) <;> simp [h2]
  · simp

/-- `write` preserves `initVal`. -/
theorem write_initVal (s : BlockChainedState) (i x : ℕ) :
    (L.write s i x).1.initVal = s.initVal := by
  unfold write; cases s.fullInit
  · by_cases h2 : i / L.b < s.threshold
    · cases L.isChainedWritten s (i / L.b) <;> simp [h2]
    · cases L.isChainedUnwritten s (i / L.b) <;> simp [h2]
  · simp

/-- `write` advances `threshold` by at most `1`. -/
theorem write_threshold_le (s : BlockChainedState) (i x : ℕ) :
    s.threshold ≤ (L.write s i x).1.threshold ∧ (L.write s i x).1.threshold ≤ s.threshold + 1 := by
  unfold write; cases s.fullInit
  · by_cases h2 : i / L.b < s.threshold
    · cases L.isChainedWritten s (i / L.b) <;> simp [h2]
    · cases L.isChainedUnwritten s (i / L.b) <;> simp [h2]
  · simp

/-- `write` preserves `BlockChainedState.Valid`. -/
theorem valid_write {s : BlockChainedState} (hs : s.Valid) (i x : ℕ) :
    (L.write s i x).1.Valid := by
  obtain ⟨hle, hiff⟩ := hs
  unfold write; rw [BlockChainedState.valid_iff]
  cases h1 : s.fullInit
  · have hlt : s.threshold < s.numBlocks := by
      have hne : s.threshold ≠ s.numBlocks := fun h => by rw [hiff.mpr h] at h1; cases h1
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : i / L.b < s.threshold
    · simp only [h2, ↓reduceIte]
      cases L.isChainedWritten s (i / L.b)
      · simp only [Bool.not_false, ↓reduceIte]; exact ⟨hle, by rw [h1] at hiff; exact hiff⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by simp⟩
    · simp only [h2, ↓reduceIte]
      cases L.isChainedUnwritten s (i / L.b)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by simp⟩
      · simp only [↓reduceIte]; exact ⟨hle, by simpa [h1] using hiff⟩
  · simp only [↓reduceIte]; exact ⟨hle, by simpa [h1] using hiff⟩

/-- `write` never increases `|U|` and reduces it by at most `1`. -/
theorem write_unwrittenBlocks_bounds {s : BlockChainedState} (hs : s.Valid) (i x : ℕ) :
    s.unwrittenBlocks - 1 ≤ (L.write s i x).1.unwrittenBlocks ∧
    (L.write s i x).1.unwrittenBlocks ≤ s.unwrittenBlocks := by
  have ⟨h1, h2⟩ := L.write_threshold_le s i x
  have hN := L.write_numBlocks s i x
  have _ := hs.1
  simp only [BlockChainedState.unwrittenBlocks_eq]
  omega

private theorem breakUnintended_fits {w N t B_w : ℕ} {mem : ℕ → ℕ}
    (hN : Fits w N) (hmem : ∀ a, Fits w (mem a)) :
    ∀ a, Fits w (L.breakUnintended N t B_w mem a) := by
  intro a; unfold breakUnintended
  split_ifs with hc
  · by_cases ha : a = L.ptrAddr (mem (L.ptrAddr B_w))
    · subst ha; rw [Function.update_self]; exact hN.of_le hc.2.1.le
    · rw [Function.update_of_ne ha]; exact hmem a
  · exact hmem a

private theorem writeBlock_fits {w B : ℕ} {mem vals : ℕ → ℕ}
    (hmem : ∀ a, Fits w (mem a)) (hvals : ∀ r < L.b, Fits w (vals r)) :
    ∀ a, Fits w (L.writeBlock mem B vals a) := fun a => by
  unfold writeBlock; split_ifs with hc
  · exact hvals _ (by rw [Nat.add_mul, Nat.one_mul] at hc; omega)
  · exact hmem a

private theorem writeChainedPair_fits {w B_w B_u : ℕ} {mem vals : ℕ → ℕ}
    (hw : Fits w B_w) (hu : Fits w B_u)
    (hmem : ∀ a, Fits w (mem a)) (hvals : ∀ r < L.b, Fits w (vals r)) :
    ∀ a, Fits w (L.writeChainedPair mem B_w B_u vals a) := fun a => by
  have hfit := L.hfit; unfold writeChainedPair; split_ifs with h1 h2 h3 h4
  · exact hu
  · exact hw
  · exact hvals _ (by simp only [cell_eq] at h3 ⊢; omega)
  · exact hvals _ (by
      have := L.userInWritten_add_userInUnwritten
      simp only [cell_eq] at h4 ⊢; omega)
  · exact hmem a

private theorem promoteChainedBoundary_fits {w N t B_w' : ℕ} {mem : ℕ → ℕ}
    (hN : Fits w N) (hmem : ∀ a, Fits w (mem a)) :
    ∀ a, Fits w (L.promoteChainedBoundary N t B_w' mem a) :=
  L.breakUnintended_fits hN (L.writeBlock_fits hmem fun _ _ => hmem _)

private theorem finalizeUnchainedBlock_fits {w N t' B : ℕ} {vals mem : ℕ → ℕ}
    (hN : Fits w N) (hmem : ∀ a, Fits w (mem a)) (hvals : ∀ r < L.b, Fits w (vals r)) :
    ∀ a, Fits w (L.finalizeUnchainedBlock N t' B vals mem a) :=
  L.breakUnintended_fits hN (L.writeBlock_fits hmem hvals)

/-- `write` preserves `BlockChainedState.Bounded w` whenever `x` fits in `w` bits. -/
theorem bounded_write {w : ℕ} {s : BlockChainedState} (hs : s.Valid)
    (hb : s.Bounded w) {i x : ℕ} (hi : i < s.numBlocks * L.b) (hx : Fits w x) :
    (L.write s i x).1.Bounded w := by
  obtain ⟨hN, hinit, hmem⟩ := hb
  have hinitWith : ∀ r < L.b, Fits w (if r = i % L.b then x else s.initVal) := fun _ _ => by
    split_ifs <;> assumption
  have hBi : i / L.b < s.numBlocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hupd (addr : ℕ) : ∀ a, Fits w (Function.update s.mem addr x a) := fun a => by
    by_cases ha : a = addr <;> simp [ha, hx, hmem a]
  unfold write; cases hfull : s.fullInit
  · have hlt : s.threshold < s.numBlocks := by
      have := hs.1
      have hne : s.threshold ≠ s.numBlocks := fun h => by rw [hs.2.mpr h] at hfull; cases hfull
      omega
    have ht_fit : Fits w s.threshold := hN.of_le hlt.le
    have hBi_fit : Fits w (i / L.b) := hN.of_le hBi.le
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hBt : i / L.b < s.threshold
    · simp only [hBt, ↓reduceIte]; cases L.isChainedWritten s (i / L.b)
      · simp only [Bool.not_false, ↓reduceIte]; refine ⟨hN, hinit, ?_⟩
        split_ifs
        · exact L.breakUnintended_fits hN (hupd _)
        · exact hupd _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; refine ⟨hN, hinit, ?_⟩
        split_ifs
        · exact L.finalizeUnchainedBlock_fits hN (L.promoteChainedBoundary_fits hN hmem) hinitWith
        · exact L.finalizeUnchainedBlock_fits hN
            (L.writeChainedPair_fits ht_fit (hmem _) hmem fun _ _ => hmem _) hinitWith
        · exact L.finalizeUnchainedBlock_fits hN
            (L.writeChainedPair_fits (hmem _) (hmem _)
              (L.promoteChainedBoundary_fits hN hmem) fun _ _ => hmem _) hinitWith
    · simp only [hBt, ↓reduceIte]; cases L.isChainedUnwritten s (i / L.b)
      · simp only [Bool.false_eq_true, ↓reduceIte]; refine ⟨hN, hinit, ?_⟩
        split_ifs
        · exact L.finalizeUnchainedBlock_fits hN hmem hinitWith
        · exact L.writeChainedPair_fits ht_fit hBi_fit hmem hinitWith
        · exact L.writeChainedPair_fits (hmem _) hBi_fit
            (L.promoteChainedBoundary_fits hN hmem) hinitWith
      · simp only [↓reduceIte]; exact ⟨hN, hinit, hupd _⟩
  · simp only [↓reduceIte]; exact ⟨hN, hinit, hupd i⟩

/-- `write` never modifies any memory cell outside `[0, numBlocks * b)`. -/
theorem write_mem_outside {s : BlockChainedState} (hs : s.Valid) {i x a : ℕ}
    (hi : i < s.numBlocks * L.b) (ha : s.numBlocks * L.b ≤ a) :
    (L.write s i x).1.mem a = s.mem a := by
  have hb := L.b_pos
  have hfit := L.hfit
  have hBi : i / L.b < s.numBlocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcell_lt (B o : ℕ) (hB : B < s.numBlocks) (ho : o < L.b) :
      L.cell B o < s.numBlocks * L.b := by
    have : (B + 1) * L.b ≤ s.numBlocks * L.b := Nat.mul_le_mul_right L.b hB
    rw [Nat.add_mul, Nat.one_mul] at this; simp only [cell_eq]; omega
  have hbrk (t B_w : ℕ) (m : ℕ → ℕ) : L.breakUnintended s.numBlocks t B_w m a = m a :=
    L.breakUnintended_of_not_ptr_ge fun u _ hu hEq => by
      have := hcell_lt u 0 hu hb; rw [ptrAddr_eq] at hEq; omega
  have hwb (B : ℕ) (hB : B < s.numBlocks) (m v : ℕ → ℕ) : L.writeBlock m B v a = m a :=
    L.writeBlock_outside (Or.inr ((Nat.mul_le_mul_right L.b hB).trans ha))
  have hprom (t B_w' : ℕ) (ht : t < s.numBlocks) (m : ℕ → ℕ) :
      L.promoteChainedBoundary s.numBlocks t B_w' m a = m a := by
    unfold promoteChainedBoundary; rw [hbrk, hwb t ht]
  have hfin (t' B : ℕ) (hB : B < s.numBlocks) (v m : ℕ → ℕ) :
      L.finalizeUnchainedBlock s.numBlocks t' B v m a = m a := by
    unfold finalizeUnchainedBlock; rw [hbrk, hwb B hB]
  unfold write
  cases hfull : s.fullInit
  · have hlt : s.threshold < s.numBlocks := by
      have := hs.1
      have hne : s.threshold ≠ s.numBlocks := fun h => by rw [hs.2.mpr h] at hfull; cases hfull
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hBt : i / L.b < s.threshold
    · simp only [hBt, ↓reduceIte]
      cases hcw : L.isChainedWritten s (i / L.b)
      · simp only [Bool.not_false, ↓reduceIte]
        have hne : a ≠ L.cell (i / L.b) (i % L.b) := by
          have := hcell_lt (i / L.b) (i % L.b) hBi (Nat.mod_lt i hb); omega
        split_ifs
        · rw [hbrk, Function.update_of_ne hne]
        · exact Function.update_of_ne hne _ _
      · have hcw' : s.mem (L.ptrAddr (i / L.b)) < s.numBlocks := by
          unfold isChainedWritten at hcw; simp only [decide_eq_true_eq] at hcw; exact hcw.2.2.1
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h1 h2
        · rw [hfin _ _ hBi, hprom s.threshold (i / L.b) hlt]
        · rw [hfin _ _ hBi, L.writeChainedPair_outside hlt hcw' ha]
        · have h2' : L.isChainedUnwritten s s.threshold = true := by
            cases h : L.isChainedUnwritten s s.threshold <;> simp_all
          have hBw' : s.mem (L.ptrAddr s.threshold) < s.threshold := by
            unfold isChainedUnwritten at h2'; simp only [decide_eq_true_eq] at h2'; exact h2'.2.2.1
          rw [hfin _ _ hBi, L.writeChainedPair_outside (by omega) hcw' ha,
            hprom s.threshold _ hlt]
    · simp only [hBt, ↓reduceIte]
      cases hcu : L.isChainedUnwritten s (i / L.b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with h1 h2
        · rw [hfin _ _ hlt]
        · exact L.writeChainedPair_outside hlt hBi ha
        · have h2' : L.isChainedUnwritten s s.threshold = true := by
            cases h : L.isChainedUnwritten s s.threshold <;> simp_all
          have hBw' : s.mem (L.ptrAddr s.threshold) < s.threshold := by
            unfold isChainedUnwritten at h2'; simp only [decide_eq_true_eq] at h2'; exact h2'.2.2.1
          rw [L.writeChainedPair_outside (by omega) hBi ha, hprom s.threshold _ hlt]
      · simp only [↓reduceIte]
        have hcu' : s.mem (L.ptrAddr (i / L.b)) < s.threshold := by
          unfold isChainedUnwritten at hcu; simp only [decide_eq_true_eq] at hcu; exact hcu.2.2.1
        refine Function.update_of_ne ?_ _ _
        rw [chainedDataAddr_eq_ite]
        split_ifs with hlt2
        · have := hcell_lt (s.mem (L.ptrAddr (i / L.b))) (1 + L.cW + i % L.b) (by omega)
            (by rw [userInWritten_eq] at hlt2; omega)
          omega
        · have := hcell_lt (i / L.b) (1 + L.cU + (i % L.b - L.userInWritten)) hBi
            (by have := Nat.mod_lt i hb; rw [userInWritten_eq] at hlt2 ⊢; omega)
          omega
  · simp only [↓reduceIte]; exact Function.update_of_ne (by omega) _ _

/-- **Extra-buffer preservation (core non-interference lemma)**:
Every `write` operation on the initializable array leaves all `cU` extra-buffer words in every
surviving unwritten block `B_e ∈ [threshold', numBlocks)` completely untouched. -/
theorem write_preserves_unwrittenExtra {s : BlockChainedState} (hs : s.Valid)
    {i x B_e j : ℕ} (hj : j < L.cU)
    (hBe1 : (L.write s i x).1.threshold ≤ B_e) (hBe2 : B_e < s.numBlocks) :
    (L.write s i x).1.mem (L.unwrittenExtraAddr B_e j) = s.mem (L.unwrittenExtraAddr B_e j) := by
  have hb := L.b_pos
  have hfit := L.hfit
  have hj_lt : 1 + j < L.b := by omega
  have hnot_ptr (u : ℕ) : L.unwrittenExtraAddr B_e j ≠ L.ptrAddr u := fun h => by
    have ⟨_, ho⟩ := L.cell_inj hj_lt hb h; omega
  have hbrk (t B_w : ℕ) (m : ℕ → ℕ) :
      L.breakUnintended s.numBlocks t B_w m (L.unwrittenExtraAddr B_e j) =
        m (L.unwrittenExtraAddr B_e j) :=
    L.breakUnintended_of_not_ptr_ge fun u _ _ => hnot_ptr u
  have hwb (B : ℕ) (hne : B_e ≠ B) (m v : ℕ → ℕ) :
      L.writeBlock m B v (L.unwrittenExtraAddr B_e j) = m (L.unwrittenExtraAddr B_e j) :=
    L.writeBlock_of_ne_block hj_lt hne
  have hprom (t B_w' : ℕ) (hne : B_e ≠ t) (m : ℕ → ℕ) :
      L.promoteChainedBoundary s.numBlocks t B_w' m (L.unwrittenExtraAddr B_e j) =
        m (L.unwrittenExtraAddr B_e j) := by
    unfold promoteChainedBoundary; rw [hbrk, hwb t hne]
  have hfin (t' B : ℕ) (hne : B_e ≠ B) (v m : ℕ → ℕ) :
      L.finalizeUnchainedBlock s.numBlocks t' B v m (L.unwrittenExtraAddr B_e j) =
        m (L.unwrittenExtraAddr B_e j) := by
    unfold finalizeUnchainedBlock; rw [hbrk, hwb B hne]
  unfold write at hBe1 ⊢
  cases hfull : s.fullInit
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hBe1 ⊢
    by_cases hBt : i / L.b < s.threshold
    · simp only [hBt, ↓reduceIte] at hBe1 ⊢
      cases hcw : L.isChainedWritten s (i / L.b)
      · simp only [hcw, Bool.not_false, ↓reduceIte] at hBe1 ⊢
        have hne : L.unwrittenExtraAddr B_e j ≠ L.cell (i / L.b) (i % L.b) := fun h => by
          have ⟨hB, _⟩ := L.cell_inj hj_lt (Nat.mod_lt i hb) h; omega
        split_ifs
        · rw [hbrk, Function.update_of_ne hne]
        · exact Function.update_of_ne hne _ _
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBe1 ⊢
        split_ifs with h1 h2
        · rw [hfin _ _ (by omega), hprom s.threshold (i / L.b) (by omega)]
        · rw [hfin _ _ (by omega), L.writeChainedPair_unwrittenExtra hj (by omega)]
        · have h2' : L.isChainedUnwritten s s.threshold = true := by
            cases h : L.isChainedUnwritten s s.threshold <;> simp_all
          have hBw' : s.mem (L.ptrAddr s.threshold) < s.threshold := by
            unfold isChainedUnwritten at h2'; simp only [decide_eq_true_eq] at h2'; exact h2'.2.2.1
          rw [hfin _ _ (by omega), L.writeChainedPair_unwrittenExtra hj (by omega),
            hprom s.threshold _ (by omega)]
    · simp only [hBt, ↓reduceIte] at hBe1 ⊢
      cases hcu : L.isChainedUnwritten s (i / L.b)
      · simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hBe1 ⊢
        split_ifs with h1 h2
        · rw [hfin _ _ (by omega)]
        · exact L.writeChainedPair_unwrittenExtra hj (by omega)
        · have h2' : L.isChainedUnwritten s s.threshold = true := by
            cases h : L.isChainedUnwritten s s.threshold <;> simp_all
          have hBw' : s.mem (L.ptrAddr s.threshold) < s.threshold := by
            unfold isChainedUnwritten at h2'; simp only [decide_eq_true_eq] at h2'; exact h2'.2.2.1
          rw [L.writeChainedPair_unwrittenExtra hj (by omega), hprom s.threshold _ (by omega)]
      · simp only [hcu, ↓reduceIte] at hBe1 ⊢
        have hBw : s.mem (L.ptrAddr (i / L.b)) < s.threshold := by
          unfold isChainedUnwritten at hcu; simp only [decide_eq_true_eq] at hcu; exact hcu.2.2.1
        exact Function.update_of_ne
          (L.chainedDataAddr_ne_unwrittenExtraAddr (Nat.mod_lt i hb) hj (by omega)).symm _ _
  · simp only [hfull, ↓reduceIte] at hBe1 ⊢; have := hs.2.mp hfull; omega

/-- **Reverse non-interference**: modifying an extra-buffer word `unwrittenExtraAddr B_e j`
in an unwritten block `B_e ∈ [threshold, numBlocks)` never changes the logical view of the
initializable array. -/
theorem view_writeUnwrittenExtra {s : BlockChainedState} (hs : s.Valid)
    {B_e j val : ℕ} (hj : j < L.cU) (hBe1 : s.threshold ≤ B_e) (hBe2 : B_e < s.numBlocks)
    (k : ℕ) :
    L.view { s with mem := Function.update s.mem (L.unwrittenExtraAddr B_e j) val } k =
      L.view s k := by
  have hb := L.b_pos
  have hfit := L.hfit
  have hfull : s.fullInit = false := Bool.eq_false_iff.mpr fun h => by
    have := hs.2.mp h; omega
  have hj_lt : 1 + j < L.b := by omega
  have hptr (B : ℕ) :
      Function.update s.mem (L.unwrittenExtraAddr B_e j) val (L.ptrAddr B) =
        s.mem (L.ptrAddr B) :=
    Function.update_of_ne (fun h => by have ⟨_, ho⟩ := L.cell_inj hb hj_lt h; omega) _ _
  have hcw (B : ℕ) :
      L.isChainedWritten
          { s with mem := Function.update s.mem (L.unwrittenExtraAddr B_e j) val } B =
        L.isChainedWritten s B := by
    unfold isChainedWritten; dsimp only; simp only [hptr]
  have hcu (B : ℕ) :
      L.isChainedUnwritten
          { s with mem := Function.update s.mem (L.unwrittenExtraAddr B_e j) val } B =
        L.isChainedUnwritten s B := by
    unfold isChainedUnwritten; dsimp only; simp only [hptr]
  unfold view
  dsimp only
  rw [hcw, hcu, hfull]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hBt : k / L.b < s.threshold
  · simp only [hBt, ↓reduceIte]
    cases h1 : L.isChainedWritten s (k / L.b)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Function.update_of_ne
        (fun h => by have ⟨hB, _⟩ := L.cell_inj (Nat.mod_lt k hb) hj_lt h; omega) _ _
    · rfl
  · simp only [hBt, ↓reduceIte]
    cases h2 : L.isChainedUnwritten s (k / L.b)
    · rfl
    · simp only [↓reduceIte, hptr]
      have hBw : s.mem (L.ptrAddr (k / L.b)) < s.threshold := by
        unfold isChainedUnwritten at h2; simp only [decide_eq_true_eq] at h2; exact h2.2.2.1
      exact Function.update_of_ne
        (L.chainedDataAddr_ne_unwrittenExtraAddr (Nat.mod_lt k hb) hj (by omega)) _ _

/-! ## Section 4: Compositional Correctness of `write` (`view_write`) -/

private abbrev rawState (N t initv : ℕ) (mem : ℕ → ℕ) : BlockChainedState :=
  ⟨N, false, t, initv, mem⟩

private theorem view_fullInit_of_eq {N initv : ℕ} {mem : ℕ → ℕ} {k : ℕ} (hk : k < N * L.b) :
    L.view ⟨N, true, N, initv, mem⟩ k = L.view (rawState N N initv mem) k := by
  have hBk : k / L.b < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcw : L.isChainedWritten (rawState N N initv mem) (k / L.b) = false := by
    unfold isChainedWritten; simp only [decide_eq_false_iff_not]; omega
  unfold view
  simp only [↓reduceIte, Bool.false_eq_true, hBk, hcw, L.cell_div_mod]

private theorem view_raw_eq_decide {N t initv : ℕ} {mem : ℕ → ℕ} {k : ℕ}
    (hk : k < N * L.b) :
    L.view ⟨N, decide (t = N), t, initv, mem⟩ k = L.view (rawState N t initv mem) k := by
  by_cases h : t = N
  · subst h; simp only [decide_true]; exact L.view_fullInit_of_eq hk
  · simp [h, rawState]

private theorem isChainedWritten_eq_of {N t₀ t₁ initv B' : ℕ} {m₀ m₁ : ℕ → ℕ}
    (hB'0 : B' < t₀) (hB'1 : B' < t₁) (htle : t₀ ≤ t₁)
    (hptr : m₁ (L.ptrAddr B') = m₀ (L.ptrAddr B'))
    (hback_mp : ∀ u, t₁ ≤ u → u < N → m₁ (L.ptrAddr u) = B' →
      m₀ (L.ptrAddr u) = B')
    (hback_mpr : ∀ u, t₀ ≤ u → u < N → m₀ (L.ptrAddr B') = u → m₀ (L.ptrAddr u) = B' →
      t₁ ≤ u ∧ m₁ (L.ptrAddr u) = B') :
    L.isChainedWritten (rawState N t₁ initv m₁) B' =
      L.isChainedWritten (rawState N t₀ initv m₀) B' := by
  unfold isChainedWritten
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, hptr]
  constructor
  · rintro ⟨_, hu1, hu2, hb⟩
    exact ⟨hB'0, le_trans htle hu1, hu2, hback_mp _ hu1 hu2 hb⟩
  · rintro ⟨_, hu1, hu2, hb⟩
    obtain ⟨hu1', hb'⟩ := hback_mpr _ hu1 hu2 rfl hb
    exact ⟨hB'1, hu1', hu2, hb'⟩

private theorem isChainedUnwritten_eq_of {N t₀ t₁ initv B' : ℕ} {m₀ m₁ : ℕ → ℕ}
    (hB'1 : t₁ ≤ B') (hB'N : B' < N) (htle : t₀ ≤ t₁)
    (hmp : ∀ w, w < t₁ → m₁ (L.ptrAddr B') = w → m₁ (L.ptrAddr w) = B' →
      w < t₀ ∧ m₀ (L.ptrAddr B') = w ∧ m₀ (L.ptrAddr w) = B')
    (hmpr : ∀ w, w < t₀ → m₀ (L.ptrAddr B') = w → m₀ (L.ptrAddr w) = B' →
      m₁ (L.ptrAddr B') = w ∧ m₁ (L.ptrAddr w) = B') :
    L.isChainedUnwritten (rawState N t₁ initv m₁) B' =
      L.isChainedUnwritten (rawState N t₀ initv m₀) B' := by
  unfold isChainedUnwritten
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, hw, hb⟩
    obtain ⟨hw0, hp0, hb0⟩ := hmp _ hw rfl hb
    exact ⟨le_trans htle hB'1, hB'N, hp0 ▸ hw0, hp0 ▸ hb0⟩
  · rintro ⟨_, _, hw, hb⟩
    obtain ⟨hp1, hb1⟩ := hmpr _ hw rfl hb
    exact ⟨hB'1, hB'N, hp1 ▸ lt_of_lt_of_le hw htle, hp1 ▸ hb1⟩

/-- **Compositional step 1 (`promoteChainedBoundary`)**: promoting a boundary block `t` chained
to `B_w' < t` advances the threshold to `t + 1`, leaves `B_w'` unchained, and preserves the
logical view of every block `Bk ≠ B_w'`, as well as `isChainedUnwritten` on `[t + 1, N)`. -/
private theorem promoteChainedBoundary_view {N t B_w' initv : ℕ} {mem : ℕ → ℕ}
    (ht : t < N) (hBw' : B_w' < t) (hptr1 : mem (L.ptrAddr t) = B_w')
    (hptr2 : mem (L.ptrAddr B_w') = t) :
    let m₁ := L.promoteChainedBoundary N t B_w' mem
    let s₀ := rawState N t initv mem
    let s₁ := rawState N (t + 1) initv m₁
    L.isChainedWritten s₁ B_w' = false ∧
    (∀ u, t + 1 ≤ u → u < N → L.isChainedUnwritten s₁ u = L.isChainedUnwritten s₀ u) ∧
    (∀ k < N * L.b, k / L.b ≠ B_w' → L.view s₁ k = L.view s₀ k) := by
  intro m₁ s₀ s₁
  have hb := L.b_pos
  have hcell_t : ∀ r < L.b, m₁ (L.cell t r) = L.readChainedBlock mem B_w' t r := fun r hr => by
    change L.breakUnintended N (t + 1) t (L.writeBlock mem t (L.readChainedBlock mem B_w' t))
      (L.cell t r) = _
    rw [L.breakUnintended_cell_lt (by omega) hr, L.writeBlock_cell hr]
  have hcell_lt : ∀ B' < t, ∀ r < L.b, m₁ (L.cell B' r) = mem (L.cell B' r) := fun B' hB' r hr => by
    change L.breakUnintended N (t + 1) t (L.writeBlock mem t (L.readChainedBlock mem B_w' t))
      (L.cell B' r) = _
    rw [L.breakUnintended_cell_lt (by omega) hr, L.writeBlock_of_ne_block hr (by omega)]
  have hptr_lt : ∀ B' < t, m₁ (L.ptrAddr B') = mem (L.ptrAddr B') := fun B' hB' =>
    hcell_lt B' hB' 0 hb
  have hm₁_ptr_iff : ∀ B' < t, ∀ u, t + 1 ≤ u → u < N →
      (m₁ (L.ptrAddr u) = B' ↔ mem (L.ptrAddr u) = B') := fun B' hB' u hu1 hu2 => by
    change L.breakUnintended N (t + 1) t (L.writeBlock mem t (L.readChainedBlock mem B_w' t))
      (L.ptrAddr u) = B' ↔ _
    rw [L.breakUnintended_ptr_ge_lt_iff (by omega) (by omega) hu1 hu2,
      L.writeBlock_ptr_of_ne (by omega)]
  have ht_unch : L.isChainedWritten s₁ t = false := by
    unfold isChainedWritten; simp only [s₁, decide_eq_false_iff_not]
    rintro ⟨_, hu1, hu2, hback⟩
    exact L.breakUnintended_not_chained_self (by omega : t < t + 1) hu1 hu2 ⟨rfl, hback⟩
  have hBw'_unch : L.isChainedWritten s₁ B_w' = false := by
    unfold isChainedWritten; simp only [s₁, decide_eq_false_iff_not, hptr_lt B_w' hBw', hptr2]
    omega
  have hcu_eq : ∀ u, t + 1 ≤ u → u < N → L.isChainedUnwritten s₁ u = L.isChainedUnwritten s₀ u := by
    intro u hu1 hu2
    refine L.isChainedUnwritten_eq_of hu1 hu2 (Nat.le_succ t) (fun w hw hp hb' => ?_)
      (fun w hw hp hb' => ?_)
    · have hw_ne_t : w ≠ t := by
        intro hEq; subst hEq
        exact L.breakUnintended_not_chained_self (by omega : w < w + 1) hu1 hu2 ⟨hb', hp⟩
      exact ⟨by omega, (hm₁_ptr_iff w (by omega) u hu1 hu2).mp hp, by rwa [← hptr_lt w (by omega)]⟩
    · exact ⟨(hm₁_ptr_iff w hw u hu1 hu2).mpr hp, by rw [hptr_lt w hw]; exact hb'⟩
  refine ⟨hBw'_unch, hcu_eq, fun k hk hneBw' => ?_⟩
  have hBk : k / L.b < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod : k % L.b < L.b := Nat.mod_lt k hb
  unfold view
  simp only [show s₁.fullInit = false from rfl, show s₀.fullInit = false from rfl,
    show s₁.threshold = t + 1 from rfl, show s₀.threshold = t from rfl,
    show s₁.initVal = initv from rfl, show s₀.initVal = initv from rfl,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hBkt : k / L.b < t
  · simp only [show k / L.b < t + 1 by omega, hBkt, ↓reduceIte]
    have hcw_eq : L.isChainedWritten s₁ (k / L.b) = L.isChainedWritten s₀ (k / L.b) := by
      refine L.isChainedWritten_eq_of hBkt (by omega) (Nat.le_succ t) (hptr_lt _ hBkt)
        (fun u hu1 hu2 hb' => (hm₁_ptr_iff _ hBkt u hu1 hu2).mp hb')
        (fun u hu1 hu2 _ hb' => ?_)
      have hne_t : u ≠ t := by rintro rfl; rw [hptr1] at hb'; exact hneBw' hb'.symm
      exact ⟨by omega, (hm₁_ptr_iff _ hBkt u (by omega) hu2).mpr hb'⟩
    rw [hcw_eq]; split_ifs
    · rfl
    · exact hcell_lt _ hBkt _ hmod
  · by_cases hBkeqt : k / L.b = t
    · rw [hBkeqt]
      have hcu_t : L.isChainedUnwritten s₀ t = true := by
        unfold isChainedUnwritten; simp only [s₀, decide_eq_true_eq, hptr1]
        exact ⟨le_rfl, ht, hBw', hptr2⟩
      simp only [show t < t + 1 by omega, lt_irrefl, ↓reduceIte]
      rw [ht_unch, hcu_t]
      simp only [Bool.false_eq_true, ↓reduceIte, s₁, s₀, hcell_t _ hmod, hptr1, readChainedBlock]
    · have hBk_ge : t + 1 ≤ k / L.b := by omega
      simp only [show ¬ k / L.b < t + 1 by omega, show ¬ k / L.b < t by omega, ↓reduceIte]
      rw [hcu_eq _ hBk_ge hBk]
      cases hcu : L.isChainedUnwritten s₀ (k / L.b)
      · rfl
      · simp only [↓reduceIte, s₁, s₀]
        unfold isChainedUnwritten at hcu; simp only [s₀, decide_eq_true_eq] at hcu
        obtain ⟨_, _, hwlt, hback⟩ := hcu
        have hw_ne_Bw' : mem (L.ptrAddr (k / L.b)) ≠ B_w' := by
          intro hEq; rw [hEq, hptr2] at hback; omega
        rw [(hm₁_ptr_iff _ hwlt _ hBk_ge hBk).mpr rfl]
        change L.breakUnintended N (t + 1) t (L.writeBlock mem t (L.readChainedBlock mem B_w' t))
          (L.chainedDataAddr (mem (L.ptrAddr (k / L.b))) (k / L.b) (k % L.b)) = _
        rw [L.breakUnintended_chainedData hmod, L.writeBlock_chainedData hmod (by omega) (by omega)]

/-- **Compositional step 2 (`finalizeUnchainedBlock`)**: writing `vals` into a written-area
block `B < t'` that is NOT currently chained to any block in `[t', N)` (nor chained to `B` when
`t₀ < t' = t₀ + 1` and `B = t₀` unchained) sets `view` on block `B` to `vals` and preserves
`view` on every other block `Bk ≠ B`. -/
private theorem finalizeUnchainedBlock_view {N t₀ t₁ B initv : ℕ} {mem vals : ℕ → ℕ}
    (htle : t₀ ≤ t₁) (hBt1 : B < t₁) (ht1N : t₁ ≤ N)
    (hB_unch : B < t₀ → L.isChainedWritten (rawState N t₀ initv mem) B = false)
    (hstep : t₀ = t₁ ∨ (t₁ = t₀ + 1 ∧ B = t₀ ∧
      L.isChainedUnwritten (rawState N t₀ initv mem) t₀ = false)) :
    let m' := L.finalizeUnchainedBlock N t₁ B vals mem
    let s₀ := rawState N t₀ initv mem
    let s₁ := rawState N t₁ initv m'
    ∀ k < N * L.b, L.view s₁ k = if k / L.b = B then vals (k % L.b) else L.view s₀ k := by
  intro m' s₀ s₁ k hk
  have hb := L.b_pos
  have hBk : k / L.b < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod : k % L.b < L.b := Nat.mod_lt k hb
  have hB_unch1 : L.isChainedWritten s₁ B = false := by
    unfold isChainedWritten; simp only [s₁, decide_eq_false_iff_not]
    rintro ⟨_, hu1, hu2, hback⟩
    exact L.breakUnintended_not_chained_self hBt1 hu1 hu2 ⟨rfl, hback⟩
  have hm'_B : ∀ r < L.b, m' (L.cell B r) = vals r := fun r hr => by
    change L.breakUnintended N t₁ B (L.writeBlock mem B vals) (L.cell B r) = vals r
    rw [L.breakUnintended_cell_lt hBt1 hr, L.writeBlock_cell hr]
  have hm'_lt : ∀ B' < t₁, B' ≠ B → ∀ r < L.b, m' (L.cell B' r) = mem (L.cell B' r) :=
    fun B' hB' hne r hr => by
      change L.breakUnintended N t₁ B (L.writeBlock mem B vals) (L.cell B' r) = _
      rw [L.breakUnintended_cell_lt hB' hr, L.writeBlock_of_ne_block hr hne]
  have hm'_ptr_lt : ∀ B' < t₁, B' ≠ B → m' (L.ptrAddr B') = mem (L.ptrAddr B') :=
    fun B' hB' hne => hm'_lt B' hB' hne 0 hb
  have hm'_ptr_ge : ∀ B' < t₁, B' ≠ B → ∀ u, t₁ ≤ u → u < N →
      (m' (L.ptrAddr u) = B' ↔ mem (L.ptrAddr u) = B') := fun B' hB' hne u hu1 hu2 => by
    change L.breakUnintended N t₁ B (L.writeBlock mem B vals) (L.ptrAddr u) = B' ↔ _
    rw [L.breakUnintended_ptr_ge_lt_iff hB' hne hu1 hu2, L.writeBlock_ptr_of_ne (by omega)]
  unfold view
  simp only [show s₁.fullInit = false from rfl, show s₀.fullInit = false from rfl,
    show s₁.threshold = t₁ from rfl, show s₀.threshold = t₀ from rfl,
    show s₁.initVal = initv from rfl, show s₀.initVal = initv from rfl,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hBkB : k / L.b = B
  · rw [hBkB]; simp only [hBt1, ↓reduceIte]; rw [hB_unch1]
    simp only [Bool.false_eq_true, ↓reduceIte, s₁, hm'_B _ hmod]
  · simp only [hBkB, ↓reduceIte]
    have hBk_lt_iff : k / L.b < t₁ ↔ k / L.b < t₀ := by
      rcases hstep with rfl | ⟨rfl, rfl, _⟩ <;> omega
    by_cases hBklt : k / L.b < t₀
    · have hBklt1 : k / L.b < t₁ := hBk_lt_iff.mpr hBklt
      simp only [hBklt1, hBklt, ↓reduceIte]
      have hcw_eq : L.isChainedWritten s₁ (k / L.b) = L.isChainedWritten s₀ (k / L.b) := by
        refine L.isChainedWritten_eq_of hBklt hBklt1 htle (hm'_ptr_lt _ hBklt1 hBkB)
          (fun u hu1 hu2 hb' => (hm'_ptr_ge _ hBklt1 hBkB u hu1 hu2).mp hb')
          (fun u hu1 hu2 hp hb' => ?_)
        have hu1' : t₁ ≤ u := by
          rcases hstep with rfl | ⟨rfl, rfl, hcut⟩
          · exact hu1
          · have hne : u ≠ B := by
              intro hEq; subst hEq
              have : L.isChainedUnwritten s₀ u = true := by
                unfold isChainedUnwritten; simp only [s₀, decide_eq_true_eq]
                exact ⟨le_rfl, by omega, hb' ▸ hBklt, hb' ▸ hp⟩
              rw [hcut] at this; exact Bool.false_ne_true this
            omega
        exact ⟨hu1', (hm'_ptr_ge _ hBklt1 hBkB u hu1' hu2).mpr hb'⟩
      rw [hcw_eq]; split_ifs
      · rfl
      · exact hm'_lt _ hBklt1 hBkB _ hmod
    · have hBk_nlt1 : ¬ k / L.b < t₁ := fun h => hBklt (hBk_lt_iff.mp h)
      have hBk_ge1 : t₁ ≤ k / L.b := by omega
      simp only [hBk_nlt1, hBklt, ↓reduceIte]
      have hcu_eq : L.isChainedUnwritten s₁ (k / L.b) = L.isChainedUnwritten s₀ (k / L.b) := by
        refine L.isChainedUnwritten_eq_of hBk_ge1 hBk htle (fun w hw hp hb' => ?_)
          (fun w hw hp hb' => ?_)
        · have hw_ne_B : w ≠ B := by
            intro hEq; subst hEq
            have : L.isChainedWritten s₁ w = true := by
              unfold isChainedWritten; simp only [s₁, decide_eq_true_eq, hb']
              exact ⟨hBt1, hBk_ge1, hBk, hp⟩
            rw [hB_unch1] at this; exact Bool.false_ne_true this
          have hw0 : w < t₀ := by rcases hstep with rfl | ⟨rfl, rfl, _⟩ <;> omega
          exact ⟨hw0, (hm'_ptr_ge w hw hw_ne_B _ hBk_ge1 hBk).mp hp,
            by rwa [← hm'_ptr_lt w hw hw_ne_B]⟩
        · have hw_ne_B : w ≠ B := by
            intro hEq; subst hEq
            have : L.isChainedWritten s₀ w = true := by
              unfold isChainedWritten; simp only [s₀, decide_eq_true_eq, hb']
              exact ⟨hw, le_trans htle hBk_ge1, hBk, hp⟩
            rw [hB_unch hw] at this; exact Bool.false_ne_true this
          exact ⟨(hm'_ptr_ge w (lt_of_lt_of_le hw htle) hw_ne_B _ hBk_ge1 hBk).mpr hp,
            by rw [hm'_ptr_lt w (lt_of_lt_of_le hw htle) hw_ne_B]; exact hb'⟩
      rw [hcu_eq]
      cases hcu : L.isChainedUnwritten s₀ (k / L.b)
      · rfl
      · simp only [↓reduceIte, s₁, s₀]
        unfold isChainedUnwritten at hcu; simp only [s₀, decide_eq_true_eq] at hcu
        obtain ⟨_, _, hwlt, hback⟩ := hcu
        have hw_ne_B : mem (L.ptrAddr (k / L.b)) ≠ B := by
          intro hEq
          have hbp : mem (L.ptrAddr B) = k / L.b := hEq ▸ hback
          have : L.isChainedWritten s₀ B = true := by
            unfold isChainedWritten; simp only [s₀, decide_eq_true_eq, hbp]
            exact ⟨hEq ▸ hwlt, le_trans htle hBk_ge1, hBk, hEq⟩
          rw [hB_unch (hEq ▸ hwlt)] at this; exact Bool.false_ne_true this
        rw [(hm'_ptr_ge _ (lt_of_lt_of_le hwlt htle) hw_ne_B _ hBk_ge1 hBk).mpr rfl]
        change L.breakUnintended N t₁ B (L.writeBlock mem B vals)
          (L.chainedDataAddr (mem (L.ptrAddr (k / L.b))) (k / L.b) (k % L.b)) = _
        rw [L.breakUnintended_chainedData hmod, L.writeBlock_chainedData hmod hw_ne_B hBkB]

/-- **Compositional step 3 (`writeChainedPair`)**: chaining `(w, u)` with `w < t₁ ≤ u < N` sets
`view` on `w` to `initv`, sets `view` on `u` to `vals`, and preserves `view` on every other block
`Bk ∉ {w, u}` (assuming `w` and `u` are free of existing chains, or `u` is currently chained to a
designated `B_old < t₀` whose block will be overwritten next). -/
private theorem writeChainedPair_view {N t₀ t₁ w u initv : ℕ} {mem vals : ℕ → ℕ}
    (htle : t₀ ≤ t₁) (hwt1 : w < t₁) (hut1 : t₁ ≤ u) (huN : u < N)
    (hw_unch : w < t₀ → L.isChainedWritten (rawState N t₀ initv mem) w = false)
    (hstep : t₀ = t₁ ∨ (t₁ = t₀ + 1 ∧ w = t₀ ∧
      L.isChainedUnwritten (rawState N t₀ initv mem) t₀ = false))
    (B_excl : ℕ)
    (hu_free : ∀ B' < t₀, B' ≠ B_excl → mem (L.ptrAddr B') = u → mem (L.ptrAddr u) ≠ B') :
    let m' := L.writeChainedPair mem w u vals
    let s₀ := rawState N t₀ initv mem
    let s₁ := rawState N t₁ initv m'
    ∀ k < N * L.b, k / L.b ≠ B_excl →
      L.view s₁ k = if k / L.b = w then initv else if k / L.b = u then vals (k % L.b)
        else L.view s₀ k := by
  intro m' s₀ s₁ k hk hneEx
  have hb := L.b_pos
  have hwu : w ≠ u := by omega
  have hp_w : m' (L.ptrAddr w) = u := L.writeChainedPair_ptr_w
  have hp_u : m' (L.ptrAddr u) = w := L.writeChainedPair_ptr_u hwu
  have hm'_other : ∀ B' o, o < L.b → B' ≠ w → B' ≠ u → m' (L.cell B' o) = mem (L.cell B' o) :=
    fun _ _ ho h1 h2 => L.writeChainedPair_of_other_block ho h1 h2
  have hm'_ptr_other : ∀ B', B' ≠ w → B' ≠ u → m' (L.ptrAddr B') = mem (L.ptrAddr B') :=
    fun B' h1 h2 => hm'_other B' 0 hb h1 h2
  have hBk : k / L.b < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod : k % L.b < L.b := Nat.mod_lt k hb
  unfold view
  simp only [show s₁.fullInit = false from rfl, show s₀.fullInit = false from rfl,
    show s₁.threshold = t₁ from rfl, show s₀.threshold = t₀ from rfl,
    show s₁.initVal = initv from rfl, show s₀.initVal = initv from rfl,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hBkw : k / L.b = w
  · rw [hBkw]
    have hcw_w : L.isChainedWritten s₁ w = true := by
      unfold isChainedWritten; simp only [s₁, decide_eq_true_eq, hp_w]
      exact ⟨hwt1, hut1, huN, hp_u⟩
    simp only [hwt1, ↓reduceIte]; rw [hcw_w]; rfl
  · simp only [hBkw, ↓reduceIte]
    by_cases hBku : k / L.b = u
    · rw [hBku]
      have hcu_u : L.isChainedUnwritten s₁ u = true := by
        unfold isChainedUnwritten; simp only [s₁, decide_eq_true_eq, hp_u]
        exact ⟨hut1, huN, hwt1, hp_w⟩
      simp only [show ¬ u < t₁ by omega, ↓reduceIte]; rw [hcu_u]
      simp only [↓reduceIte, s₁, hp_u, m', L.writeChainedPair_data hwu hmod]
    · simp only [hBku, ↓reduceIte]
      have hBk_lt_iff : k / L.b < t₁ ↔ k / L.b < t₀ := by
        rcases hstep with rfl | ⟨rfl, rfl, _⟩ <;> omega
      by_cases hBklt : k / L.b < t₀
      · have hBklt1 : k / L.b < t₁ := hBk_lt_iff.mpr hBklt
        simp only [hBklt1, hBklt, ↓reduceIte]
        have hcw_eq : L.isChainedWritten s₁ (k / L.b) = L.isChainedWritten s₀ (k / L.b) := by
          refine L.isChainedWritten_eq_of hBklt hBklt1 htle (hm'_ptr_other _ hBkw hBku)
            (fun v hv1 hv2 hb' => ?_) (fun v hv1 hv2 hp hb' => ?_)
          · have hne_u : v ≠ u := by rintro rfl; rw [hp_u] at hb'; exact hBkw hb'.symm
            rwa [← hm'_ptr_other v (by omega) hne_u]
          · have hne_u : v ≠ u := by rintro rfl; exact hu_free _ hBklt hneEx hp hb'
            have hv1' : t₁ ≤ v := by
              rcases hstep with rfl | ⟨rfl, rfl, hcut⟩
              · exact hv1
              · have hne_t : v ≠ w := by
                  intro hEq; subst hEq
                  have : L.isChainedUnwritten s₀ v = true := by
                    unfold isChainedUnwritten; simp only [s₀, decide_eq_true_eq]
                    exact ⟨le_rfl, by omega, hb' ▸ hBklt, hb' ▸ hp⟩
                  rw [hcut] at this; exact Bool.false_ne_true this
                omega
            exact ⟨hv1', by rw [hm'_ptr_other v (by omega) hne_u]; exact hb'⟩
        rw [hcw_eq]; split_ifs
        · rfl
        · exact hm'_other _ _ hmod hBkw hBku
      · have hBk_nlt1 : ¬ k / L.b < t₁ := fun h => hBklt (hBk_lt_iff.mp h)
        have hBk_ge1 : t₁ ≤ k / L.b := by omega
        simp only [hBk_nlt1, hBklt, ↓reduceIte]
        have hcu_eq : L.isChainedUnwritten s₁ (k / L.b) = L.isChainedUnwritten s₀ (k / L.b) := by
          refine L.isChainedUnwritten_eq_of hBk_ge1 hBk htle (fun v hv hp hb' => ?_)
            (fun v hv hp hb' => ?_)
          · have hv_ne_w : v ≠ w := by rintro rfl; rw [hp_w] at hb'; exact hBku hb'.symm
            have hv0 : v < t₀ := by rcases hstep with rfl | ⟨rfl, rfl, _⟩ <;> omega
            exact ⟨hv0, by rwa [← hm'_ptr_other _ hBkw hBku],
              by rwa [← hm'_ptr_other v hv_ne_w (by omega)]⟩
          · have hv_ne_w : v ≠ w := by
              intro hEq; subst hEq
              have : L.isChainedWritten s₀ v = true := by
                unfold isChainedWritten; simp only [s₀, decide_eq_true_eq, hb']
                exact ⟨hv, le_trans htle hBk_ge1, hBk, hp⟩
              rw [hw_unch hv] at this; exact Bool.false_ne_true this
            exact ⟨by rw [hm'_ptr_other _ hBkw hBku]; exact hp,
              by rw [hm'_ptr_other v hv_ne_w (by omega)]; exact hb'⟩
        rw [hcu_eq]
        cases hcu : L.isChainedUnwritten s₀ (k / L.b)
        · rfl
        · simp only [↓reduceIte, s₁, s₀, hm'_ptr_other _ hBkw hBku]
          unfold isChainedUnwritten at hcu; simp only [s₀, decide_eq_true_eq] at hcu
          obtain ⟨_, _, hvlt, hback⟩ := hcu
          have hv_ne_w : mem (L.ptrAddr (k / L.b)) ≠ w := by
            intro hEq
            have hbp : mem (L.ptrAddr w) = k / L.b := hEq ▸ hback
            have : L.isChainedWritten s₀ w = true := by
              unfold isChainedWritten; simp only [s₀, decide_eq_true_eq, hbp]
              exact ⟨hEq ▸ hvlt, le_trans htle hBk_ge1, hBk, hEq⟩
            rw [hw_unch (hEq ▸ hvlt)] at this; exact Bool.false_ne_true this
          exact L.writeChainedPair_other_chainedData hmod hv_ne_w (by omega) hBkw hBku

/-- **Main correctness theorem for `write`**: for every valid state `s` and valid index
`i < numBlocks * b`, `write s i x` sets logical entry `i` to `x` and preserves every other
logical entry `k < numBlocks * b`. -/
theorem view_write {s : BlockChainedState} (hs : s.Valid) {i x k : ℕ}
    (hi : i < s.numBlocks * L.b) (hk : k < s.numBlocks * L.b) :
    L.view (L.write s i x).1 k = if k = i then x else L.view s k := by
  have hb := L.b_pos
  have hBi : i / L.b < s.numBlocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hBk : k / L.b < s.numBlocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmod_i : i % L.b < L.b := Nat.mod_lt i hb
  have hmod_k : k % L.b < L.b := Nat.mod_lt k hb
  have hki_iff : k = i ↔ k / L.b = i / L.b ∧ k % L.b = i % L.b := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [← L.cell_div_mod k, ← L.cell_div_mod i, h1, h2]
  unfold write
  set N := s.numBlocks; set t := s.threshold; set B := i / L.b; set r := i % L.b
  set initWith := fun m => if m = r then x else s.initVal
  cases hfull : s.fullInit
  · have htlt : t < N := by
      have := hs.1
      have hne : t ≠ N := fun h => by rw [hs.2.mpr h] at hfull; cases hfull
      omega
    have hs_eq : s = rawState N t s.initVal s.mem := by
      cases s; simp only [rawState] at *; subst hfull; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hBt : B < t
    · simp only [hBt, ↓reduceIte]
      cases hcw : L.isChainedWritten s B
      · -- Case 1: `B < t` and `B` unchained
        simp only [Bool.not_false, ↓reduceIte]
        set m₁ := Function.update s.mem (L.cell B r) x
        set m₂ := if r = 0 then L.breakUnintended N t B m₁ else m₁
        have hm₂_cell_other :
            ∀ B' < t, B' ≠ B → ∀ o < L.b, m₂ (L.cell B' o) = s.mem (L.cell B' o) := by
          intro B' hB' hne o ho
          have hne_c : L.cell B' o ≠ L.cell B r := fun h => hne (L.cell_inj ho hmod_i h).1
          by_cases hr0 : r = 0 <;> simp only [m₂, hr0, ↓reduceIte]
          · rw [L.breakUnintended_cell_lt hB' ho]; exact Function.update_of_ne hne_c _ _
          · exact Function.update_of_ne hne_c _ _
        have hm₂_ptr_other : ∀ B' < t, B' ≠ B → m₂ (L.ptrAddr B') = s.mem (L.ptrAddr B') :=
          fun B' hB' hne => hm₂_cell_other B' hB' hne 0 hb
        have hm₂_cell_B : ∀ o < L.b, m₂ (L.cell B o) = if o = r then x else s.mem (L.cell B o) := by
          intro o ho
          have hstep : m₁ (L.cell B o) = if o = r then x else s.mem (L.cell B o) := by
            by_cases hor : o = r
            · subst hor; simp [m₁]
            · have hne_c : L.cell B o ≠ L.cell B r := fun h => hor (L.cell_inj ho hmod_i h).2
              simp [m₁, Function.update_of_ne hne_c, hor]
          by_cases hr0 : r = 0 <;> simp only [m₂, hr0, ↓reduceIte]
          · rw [L.breakUnintended_cell_lt hBt ho]; exact hr0 ▸ hstep
          · exact hstep
        have hm₂_B_unch : L.isChainedWritten (rawState N t s.initVal m₂) B = false := by
          unfold isChainedWritten; simp only [decide_eq_false_iff_not]
          rintro ⟨_, hu1, hu2, hback⟩
          by_cases hr0 : r = 0 <;> simp only [m₂, hr0, ↓reduceIte] at hu1 hu2 hback
          · exact L.breakUnintended_not_chained_self hBt hu1 hu2 ⟨rfl, hback⟩
          · have hne0 : L.ptrAddr B ≠ L.cell B r := fun h => hr0 (L.cell_inj hb hmod_i h).2.symm
            have hne1 : L.ptrAddr (m₁ (L.ptrAddr B)) ≠ L.cell B r := fun h =>
              hr0 (L.cell_inj hb hmod_i h).2.symm
            have hm1B : m₁ (L.ptrAddr B) = s.mem (L.ptrAddr B) := Function.update_of_ne hne0 _ _
            rw [hm1B] at hu1 hu2 hback
            have hm1u : m₁ (L.ptrAddr (s.mem (L.ptrAddr B))) =
                s.mem (L.ptrAddr (s.mem (L.ptrAddr B))) := by
              rw [← hm1B]; exact Function.update_of_ne hne1 _ _
            rw [hm1u] at hback
            unfold isChainedWritten at hcw; simp only [decide_eq_false_iff_not] at hcw
            exact hcw ⟨hBt, hu1, hu2, hback⟩
        have hm₂_ptr_ge : ∀ B' < t, B' ≠ B → ∀ u, t ≤ u → u < N →
            (m₂ (L.ptrAddr u) = B' ↔ s.mem (L.ptrAddr u) = B') := by
          intro B' hB' hne u hu1 hu2
          have hne_u : L.ptrAddr u ≠ L.cell B r := fun h => by
            have ⟨h1, _⟩ := L.cell_inj hb hmod_i h; omega
          by_cases hr0 : r = 0 <;> simp only [m₂, hr0, ↓reduceIte]
          · rw [L.breakUnintended_ptr_ge_lt_iff hB' hne hu1 hu2]
            simp [m₁, Function.update_of_ne hne_u]
          · simp [m₁, Function.update_of_ne hne_u]
        change L.view (rawState N t s.initVal m₂) k = _
        unfold view; simp only [hfull, Bool.false_eq_true, ↓reduceIte]
        by_cases hBkt : k / L.b < t
        · simp only [hBkt, show k / L.b < s.threshold from hBkt, ↓reduceIte]
          by_cases hBkB : k / L.b = B
          · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
            rw [hBkB, hm₂_B_unch, hcw]
            simp only [Bool.false_eq_true, ↓reduceIte, hm₂_cell_B (k % L.b) hmod_k, hki']
          · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
            have hcw_eq : L.isChainedWritten (rawState N t s.initVal m₂) (k / L.b) =
                L.isChainedWritten s (k / L.b) := by
              rw [hs_eq]
              exact L.isChainedWritten_eq_of hBkt hBkt le_rfl (hm₂_ptr_other _ hBkt hBkB)
                (fun u hu1 hu2 hb' => (hm₂_ptr_ge _ hBkt hBkB u hu1 hu2).mp hb')
                (fun u hu1 hu2 _ hb' => ⟨hu1, (hm₂_ptr_ge _ hBkt hBkB u hu1 hu2).mpr hb'⟩)
            simp only [hne_ki, ↓reduceIte, hcw_eq, hm₂_cell_other _ hBkt hBkB _ hmod_k]
        · have hne_ki : k ≠ i := fun h => hBkt (by rw [hki_iff] at h; exact h.1 ▸ hBt)
          simp only [hBkt, show ¬ k / L.b < s.threshold from hBkt, hne_ki, ↓reduceIte]
          have hcu_eq : L.isChainedUnwritten (rawState N t s.initVal m₂) (k / L.b) =
              L.isChainedUnwritten s (k / L.b) := by
            rw [hs_eq]
            refine L.isChainedUnwritten_eq_of (by omega) hBk le_rfl (fun w hw hp hb' => ?_)
              (fun w hw hp hb' => ?_)
            · have hw_ne_B : w ≠ B := by
                rintro rfl
                have : L.isChainedWritten (rawState N t s.initVal m₂) B = true := by
                  unfold isChainedWritten; simp only [decide_eq_true_eq, hb']
                  exact ⟨hBt, by omega, hBk, hp⟩
                rw [hm₂_B_unch] at this; exact Bool.false_ne_true this
              exact ⟨hw, (hm₂_ptr_ge w hw hw_ne_B _ (by omega) hBk).mp hp,
                by rwa [← hm₂_ptr_other w hw hw_ne_B]⟩
            · have hw_ne_B : w ≠ B := by
                rintro rfl
                unfold isChainedWritten at hcw; simp only [decide_eq_false_iff_not, hb'] at hcw
                exact hcw ⟨hBt, by omega, hBk, hp⟩
              exact ⟨(hm₂_ptr_ge w hw hw_ne_B _ (by omega) hBk).mpr hp,
                by rw [hm₂_ptr_other w hw hw_ne_B]; exact hb'⟩
          rw [hcu_eq]
          cases hcuBk : L.isChainedUnwritten s (k / L.b)
          · rfl
          · simp only [↓reduceIte]
            unfold isChainedUnwritten at hcuBk; simp only [decide_eq_true_eq] at hcuBk
            obtain ⟨_, _, hwlt, hback⟩ := hcuBk
            have hw_ne_B : s.mem (L.ptrAddr (k / L.b)) ≠ B := by
              intro hEq; have hbp : s.mem (L.ptrAddr B) = k / L.b := hEq ▸ hback
              unfold isChainedWritten at hcw; simp only [decide_eq_false_iff_not, hbp] at hcw
              exact hcw ⟨hBt, by omega, hBk, hEq⟩
            rw [(hm₂_ptr_ge (s.mem (L.ptrAddr (k / L.b))) hwlt hw_ne_B _ (by omega) hBk).mpr rfl]
            have hdata_ne : L.chainedDataAddr (s.mem (L.ptrAddr (k / L.b))) (k / L.b) (k % L.b) ≠
                L.cell B r := by
              have hfact := L.chained_rearrangement
                (by omega : s.mem (L.ptrAddr (k / L.b)) ≠ k / L.b)
              rcases hfact.2.1 ⟨k % L.b, hmod_k⟩ with ⟨o, ho, hEq⟩ | ⟨o, ho, hEq⟩
              · rw [hEq]; intro h; exact hw_ne_B (L.cell_inj ho hmod_i h).1
              · rw [hEq]; intro h; have ⟨h1, _⟩ := L.cell_inj ho hmod_i h; omega
            by_cases hr0 : r = 0 <;> simp only [m₂, hr0, ↓reduceIte]
            · rw [L.breakUnintended_chainedData hmod_k]; exact Function.update_of_ne hdata_ne _ _
            · exact Function.update_of_ne hdata_ne _ _
      · -- Case 2: `B < t` and `B` chained to `B_u ∈ [t, N)`
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcw' := hcw; unfold isChainedWritten at hcw'; simp only [decide_eq_true_eq] at hcw'
        obtain ⟨_, hBu_ge, hBu_lt, hBu_back⟩ := hcw'
        set B_u := s.mem (L.ptrAddr B)
        rw [L.view_raw_eq_decide hk]
        have hview_at_B (hBkB : k / L.b = B) : L.view s k = s.initVal := by
          unfold view; rw [hfull, hBkB]; simp [show B < s.threshold from hBt, hcw]
        by_cases hBut : B_u = t
        · simp only [hBut, ↓reduceIte]
          obtain ⟨hB_unch1, _, hprom_view⟩ :=
            L.promoteChainedBoundary_view (initv := s.initVal) htlt hBt (hBut ▸ hBu_back) hBut
          rw [L.finalizeUnchainedBlock_view le_rfl (by omega) htlt (fun _ => hB_unch1) (Or.inl rfl)
            k hk]
          by_cases hBkB : k / L.b = B
          · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
            simp only [hBkB, ↓reduceIte, initWith, hki', hview_at_B hBkB]
          · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
            simp only [hBkB, hne_ki, ↓reduceIte, hprom_view k hk hBkB, ← hs_eq]
        · simp only [hBut, ↓reduceIte]
          have hBu_gt : t + 1 ≤ B_u := by omega
          have hview_Bu (hBkBu : k / L.b = B_u) :
              L.view s k = L.readChainedBlock s.mem B B_u (k % L.b) := by
            have hcu_Bu : L.isChainedUnwritten s B_u = true := by
              unfold isChainedUnwritten; simp only [decide_eq_true_eq]
              exact ⟨hBu_ge, hBu_lt, hBu_back ▸ hBt, hBu_back ▸ rfl⟩
            unfold view; rw [hfull, hBkBu]
            simp only [Bool.false_eq_true, show ¬ B_u < s.threshold by omega, hcu_Bu, ↓reduceIte,
              hBu_back, readChainedBlock]
          cases hcut : L.isChainedUnwritten s t
          · simp only [Bool.not_false, ↓reduceIte]
            set m₁ := L.writeChainedPair s.mem t B_u (L.readChainedBlock s.mem B B_u)
            have hB_unch1 : L.isChainedWritten (rawState N (t + 1) s.initVal m₁) B = false := by
              unfold isChainedWritten; simp only [decide_eq_false_iff_not]
              have hpB : m₁ (L.ptrAddr B) = B_u :=
                L.writeChainedPair_ptr_of_other (by omega) (by omega)
              rw [hpB]; rintro ⟨_, _, _, hback⟩
              have hpBu : m₁ (L.ptrAddr B_u) = t := L.writeChainedPair_ptr_u (by omega)
              rw [hpBu] at hback; omega
            have hwp := L.writeChainedPair_view (initv := s.initVal)
              (vals := L.readChainedBlock s.mem B B_u)
              (Nat.le_succ t) (Nat.lt_succ_self t) hBu_gt hBu_lt (fun h => by omega)
              (Or.inr ⟨rfl, rfl, hs_eq ▸ hcut⟩) B (fun B' _ hne _ hback => by
                rw [hBu_back] at hback; exact hne hback.symm)
            rw [L.finalizeUnchainedBlock_view le_rfl (by omega) htlt
              (fun _ => hB_unch1) (Or.inl rfl) k hk]
            by_cases hBkB : k / L.b = B
            · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
              simp only [hBkB, ↓reduceIte, initWith, hki', hview_at_B hBkB]
            · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
              simp only [hBkB, hne_ki, ↓reduceIte]
              rw [hwp k hk hBkB, ← hs_eq]
              by_cases hBkt : k / L.b = t
              · have hvt : L.view s k = s.initVal := by
                  unfold view; rw [hfull, hBkt]; simp [show ¬ t < s.threshold by omega, hcut]
                simp [hBkt, hvt]
              · by_cases hBkBu : k / L.b = B_u
                · simp only [hBkt, ↓reduceIte]; simp only [hBkBu, ↓reduceIte, hview_Bu hBkBu]
                · simp [hBkt, hBkBu]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcut' := hcut; unfold isChainedUnwritten at hcut'
            simp only [decide_eq_true_eq] at hcut'
            obtain ⟨_, _, hBw'_lt, hBw'_back⟩ := hcut'
            set B_w' := s.mem (L.ptrAddr t)
            have hBw'_ne_B : B_w' ≠ B := by intro hEq; rw [hEq] at hBw'_back; exact hBut hBw'_back
            set m₁ := L.promoteChainedBoundary N t B_w' s.mem
            set m₂ := L.writeChainedPair m₁ B_w' B_u (L.readChainedBlock s.mem B B_u)
            obtain ⟨hBw'_unch1, _, hprom_view⟩ :=
              L.promoteChainedBoundary_view (initv := s.initVal) htlt hBw'_lt rfl hBw'_back
            have hB_unch2 : L.isChainedWritten (rawState N (t + 1) s.initVal m₂) B = false := by
              unfold isChainedWritten; simp only [decide_eq_false_iff_not]
              have hpB : m₂ (L.ptrAddr B) = m₁ (L.ptrAddr B) :=
                L.writeChainedPair_ptr_of_other hBw'_ne_B.symm (by omega)
              have hm₁B : m₁ (L.ptrAddr B) = B_u := by
                change L.breakUnintended N (t + 1) t (L.writeBlock s.mem t _) (L.ptrAddr B) = B_u
                rw [L.breakUnintended_ptr_lt (by omega), L.writeBlock_ptr_of_ne (by omega)]
              rw [hpB, hm₁B]; rintro ⟨_, _, _, hback⟩
              have hpBu : m₂ (L.ptrAddr B_u) = B_w' := L.writeChainedPair_ptr_u (by omega)
              rw [hpBu] at hback; exact hBw'_ne_B hback
            have hm₁_ptr_Bu : m₁ (L.ptrAddr B_u) = B := by
              change L.breakUnintended N (t + 1) t (L.writeBlock s.mem t _) (L.ptrAddr B_u) = B
              rw [L.breakUnintended_ptr_ge_lt_iff (by omega) (by omega) hBu_gt hBu_lt,
                L.writeBlock_ptr_of_ne (by omega)]
              exact hBu_back
            have hwp := L.writeChainedPair_view (initv := s.initVal)
              (vals := L.readChainedBlock s.mem B B_u)
              le_rfl (by omega : B_w' < t + 1) hBu_gt hBu_lt (fun _ => hBw'_unch1) (Or.inl rfl) B
              (fun B' _ hne _ hback => by
                change m₁ (L.ptrAddr B_u) = B' at hback
                rw [hm₁_ptr_Bu] at hback; exact hne hback.symm)
            rw [L.finalizeUnchainedBlock_view le_rfl (by omega) htlt
              (fun _ => hB_unch2) (Or.inl rfl) k hk]
            by_cases hBkB : k / L.b = B
            · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
              simp only [hBkB, ↓reduceIte, initWith, hki', hview_at_B hBkB]
            · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
              simp only [hBkB, hne_ki, ↓reduceIte]
              rw [hwp k hk hBkB]
              by_cases hBkBw' : k / L.b = B_w'
              · have hcw_Bw' : L.isChainedWritten s B_w' = true := by
                  unfold isChainedWritten; simp only [decide_eq_true_eq]
                  exact ⟨hBw'_lt, hBw'_back ▸ le_rfl, hBw'_back ▸ htlt, hBw'_back ▸ rfl⟩
                have hv_Bw' : L.view s k = s.initVal := by
                  unfold view; rw [hfull, hBkBw']
                  simp [show B_w' < s.threshold from hBw'_lt, hcw_Bw']
                simp [hBkBw', hv_Bw']
              · by_cases hBkBu : k / L.b = B_u
                · simp only [hBkBw', ↓reduceIte]; simp only [hBkBu, ↓reduceIte, hview_Bu hBkBu]
                · simp only [hBkBw', hBkBu, ↓reduceIte]; rw [hprom_view k hk hBkBw', ← hs_eq]
    · simp only [hBt, ↓reduceIte]
      cases hcu : L.isChainedUnwritten s B
      · -- Case 4: `B ≥ t` and `B` unchained
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [L.view_raw_eq_decide hk]
        have hview_B (hBkB : k / L.b = B) : L.view s k = s.initVal := by
          unfold view; rw [hfull, hBkB]; simp [show ¬ B < s.threshold from hBt, hcu]
        by_cases hBeqt : B = t
        · simp only [hBeqt, ↓reduceIte]
          rw [L.finalizeUnchainedBlock_view (Nat.le_succ t) (Nat.lt_succ_self t) htlt
            (fun h => by omega) (Or.inr ⟨rfl, rfl, hs_eq ▸ hBeqt ▸ hcu⟩) k hk]
          by_cases hBkt : k / L.b = t
          · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkt, hBeqt]
            simp only [hBkt, ↓reduceIte, initWith, hki', hview_B (hBkt.trans hBeqt.symm)]
          · have hne_ki : k ≠ i := fun h => hBkt (by rw [hki_iff] at h; exact h.1.trans hBeqt)
            simp only [hBkt, hne_ki, ↓reduceIte, ← hs_eq]
        · simp only [hBeqt, ↓reduceIte]
          have hB_gt : t + 1 ≤ B := by omega
          cases hcut : L.isChainedUnwritten s t
          · simp only [Bool.not_false, ↓reduceIte]
            have hwp := L.writeChainedPair_view (initv := s.initVal) (vals := initWith)
              (Nat.le_succ t) (Nat.lt_succ_self t) hB_gt hBi (fun h => by omega)
              (Or.inr ⟨rfl, rfl, hs_eq ▸ hcut⟩) N (fun B' hB' _ hp hb' => by
                have : L.isChainedUnwritten s B = true := by
                  unfold isChainedUnwritten; simp only [decide_eq_true_eq]
                  exact ⟨by omega, hBi, hb' ▸ hB', hb' ▸ hp⟩
                rw [hcu] at this; exact Bool.false_ne_true this)
            rw [hwp k hk (by omega)]
            by_cases hBkt : k / L.b = t
            · have hne_ki : k ≠ i := fun h =>
                hBeqt (by rw [hki_iff] at h; exact h.1.symm.trans hBkt)
              have hvt : L.view s k = s.initVal := by
                unfold view; rw [hfull, hBkt]; simp [show ¬ t < s.threshold by omega, hcut]
              simp [hBkt, hne_ki, hvt]
            · by_cases hBkB : k / L.b = B
              · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
                simp only [hBkt, ↓reduceIte]
                simp only [hBkB, ↓reduceIte, initWith, hki', hview_B hBkB]
              · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
                simp only [hBkt, hBkB, hne_ki, ↓reduceIte, ← hs_eq]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcut' := hcut; unfold isChainedUnwritten at hcut'
            simp only [decide_eq_true_eq] at hcut'
            obtain ⟨_, _, hBw'_lt, hBw'_back⟩ := hcut'
            set B_w' := s.mem (L.ptrAddr t)
            obtain ⟨hBw'_unch1, hcu_eq1, hprom_view⟩ :=
              L.promoteChainedBoundary_view (initv := s.initVal) htlt hBw'_lt rfl hBw'_back
            have hcu_B1 : L.isChainedUnwritten
                (rawState N (t + 1) s.initVal (L.promoteChainedBoundary N t B_w' s.mem)) B =
                false := by
              rw [hcu_eq1 B hB_gt hBi, ← hs_eq, hcu]
            have hwp := L.writeChainedPair_view (initv := s.initVal) (vals := initWith)
              le_rfl (by omega : B_w' < t + 1) hB_gt hBi (fun _ => hBw'_unch1) (Or.inl rfl) N
              (fun B' hB' _ hp hb' => by
                have : L.isChainedUnwritten
                    (rawState N (t + 1) s.initVal (L.promoteChainedBoundary N t B_w' s.mem)) B =
                    true := by
                  unfold isChainedUnwritten; simp only [decide_eq_true_eq]
                  exact ⟨hB_gt, hBi, hb' ▸ hB', hb' ▸ hp⟩
                rw [hcu_B1] at this; exact Bool.false_ne_true this)
            rw [hwp k hk (by omega)]
            by_cases hBkBw' : k / L.b = B_w'
            · have hne_ki : k ≠ i := fun h => hBt (by rw [hki_iff] at h; omega)
              have hcw_Bw' : L.isChainedWritten s B_w' = true := by
                unfold isChainedWritten; simp only [decide_eq_true_eq]
                exact ⟨hBw'_lt, hBw'_back ▸ le_rfl, hBw'_back ▸ htlt, hBw'_back ▸ rfl⟩
              have hv_Bw' : L.view s k = s.initVal := by
                unfold view; rw [hfull, hBkBw']
                simp [show B_w' < s.threshold from hBw'_lt, hcw_Bw']
              simp [hBkBw', hne_ki, hv_Bw']
            · by_cases hBkB : k / L.b = B
              · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
                simp only [hBkBw', ↓reduceIte]
                simp only [hBkB, ↓reduceIte, initWith, hki', hview_B hBkB]
              · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
                simp only [hBkBw', hBkB, hne_ki, ↓reduceIte, hprom_view k hk hBkBw', ← hs_eq]
      · -- Case 3: `B ≥ t` and `B` is already chained to `B_w < t`
        simp only [↓reduceIte]
        have hcu' := hcu; unfold isChainedUnwritten at hcu'; simp only [decide_eq_true_eq] at hcu'
        obtain ⟨_, _, hBw_lt, hBw_back⟩ := hcu'
        set B_w := s.mem (L.ptrAddr B); set tgt := L.chainedDataAddr B_w B r
        set m₁ := Function.update s.mem tgt x
        have hm₁_ptr : ∀ u, m₁ (L.ptrAddr u) = s.mem (L.ptrAddr u) := fun u =>
          Function.update_of_ne (L.chainedDataAddr_ne_ptrAddr hmod_i).symm _ _
        have hcw_eq (u : ℕ) :
            L.isChainedWritten (rawState N t s.initVal m₁) u = L.isChainedWritten s u := by
          unfold isChainedWritten; dsimp only [rawState]; simp only [hm₁_ptr]; rfl
        have hcu_eq (u : ℕ) :
            L.isChainedUnwritten (rawState N t s.initVal m₁) u = L.isChainedUnwritten s u := by
          unfold isChainedUnwritten; dsimp only [rawState]; simp only [hm₁_ptr]; rfl
        change L.view (rawState N t s.initVal m₁) k = _
        unfold view; simp only [hcw_eq, hcu_eq, hfull, Bool.false_eq_true, ↓reduceIte]
        by_cases hBkt : k / L.b < t
        · have hne_ki : k ≠ i := fun h => hBt (by rw [hki_iff] at h; exact h.1 ▸ hBkt)
          simp only [hBkt, show k / L.b < s.threshold from hBkt, hne_ki, ↓reduceIte]
          cases hcwBk : L.isChainedWritten s (k / L.b)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hne_Bw : k / L.b ≠ B_w := by
              intro hEq
              have htrue : L.isChainedWritten s B_w = true := by
                unfold isChainedWritten; simp only [decide_eq_true_eq, hBw_back]
                exact ⟨hBw_lt, by omega, hBi, rfl⟩
              rw [hEq, htrue] at hcwBk; exact Bool.false_ne_true hcwBk.symm
            refine Function.update_of_ne ?_ _ _
            have hfact := L.chained_rearrangement (by omega : B_w ≠ B)
            rcases hfact.2.1 ⟨r, hmod_i⟩ with ⟨o, ho, hEq⟩ | ⟨o, ho, hEq⟩
            · dsimp only [tgt]; rw [hEq]; intro h; exact hne_Bw (L.cell_inj hmod_k ho h).1
            · dsimp only [tgt]; rw [hEq]; intro h; have ⟨h1, _⟩ := L.cell_inj hmod_k ho h; omega
          · rfl
        · simp only [hBkt, show ¬ k / L.b < s.threshold from hBkt, ↓reduceIte]
          by_cases hBkB : k / L.b = B
          · have hki' : k = i ↔ k % L.b = r := by rw [hki_iff]; simp [hBkB]
            rw [hBkB, hcu]; simp only [↓reduceIte, hm₁_ptr, hki']
            by_cases hrk : k % L.b = r
            · simp [m₁, tgt, B_w, hrk]
            · have hfact := L.chained_rearrangement (by omega : B_w ≠ B)
              have hne_a : L.chainedDataAddr B_w B (k % L.b) ≠ tgt := fun h =>
                hrk (congrArg Fin.val (hfact.1 (a₁ := ⟨k % L.b, hmod_k⟩) (a₂ := ⟨r, hmod_i⟩) h))
              simp only [m₁, hrk, ↓reduceIte]; exact Function.update_of_ne hne_a _ _
          · have hne_ki : k ≠ i := fun h => hBkB (by rw [hki_iff] at h; exact h.1)
            simp only [hne_ki, ↓reduceIte]
            cases hcuBk : L.isChainedUnwritten s (k / L.b)
            · rfl
            · simp only [↓reduceIte, hm₁_ptr]
              unfold isChainedUnwritten at hcuBk; simp only [decide_eq_true_eq] at hcuBk
              have hw_ne_Bw : s.mem (L.ptrAddr (k / L.b)) ≠ B_w := by
                intro hEq; rw [hEq, hBw_back] at hcuBk; exact hBkB hcuBk.2.2.2.symm
              refine Function.update_of_ne ?_ _ _
              have hf1 := L.chained_rearrangement (by omega : s.mem (L.ptrAddr (k / L.b)) ≠ k / L.b)
              have hf2 := L.chained_rearrangement (by omega : B_w ≠ B)
              rcases hf1.2.1 ⟨k % L.b, hmod_k⟩ with ⟨o₁, ho₁, h1⟩ | ⟨o₁, ho₁, h1⟩ <;>
                rcases hf2.2.1 ⟨r, hmod_i⟩ with ⟨o₂, ho₂, h2⟩ | ⟨o₂, ho₂, h2⟩ <;>
                · dsimp only [tgt]; rw [h1, h2]; intro h
                  have ⟨hB, _⟩ := L.cell_inj ho₁ ho₂ h; omega
  · simp only [↓reduceIte]; unfold view; simp only [hfull, ↓reduceIte]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]

end BlockLayout

end Papers.arxiv_1803_09675
