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

public import CslibFrontier.Computability.WordRAM.Defs
import Mathlib.Tactic.Linarith

/-!
# Generalized Block-Chaining Layouts and Fact 6

This module formalizes the parameterized block-chaining word layout (`BlockLayout`), the
concrete state structure (`BlockChainedState`), and Fact 6 (`\label{fact:space-in-chained-block}`)
of Kammer and Sajenko (`arXiv:1803.09675`).

## Main definitions

* `BlockLayout`: block-chaining word layout `(b, cW, cU)` with `cW + cU + 2 ≤ b`.
* `BlockChainedState`: concrete state of an in-place block-chained initializable array.
* `BlockLayout.katohGoto`, `BlockLayout.extraArray`: canonical layouts for `b = 2` and `b > 2`.

## Main results

* `BlockLayout.chained_rearrangement`, `fact_space_in_chained_block`: Fact 6
  (`fact:space-in-chained-block`), rearranging `b` user words across a chained block pair
  `(B_w, B_u)` while reserving `cW` extra words in `B_w` and `cU` extra words in `B_u`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-- Block-chaining word layout for an initializable array with block size `b`, reserving `cW`
extra words inside every chained block of the written area and `cU` extra words inside every
block of the unwritten area. -/
@[ext]
structure BlockLayout where
  /-- Number of words per block. -/
  b : ℕ
  /-- Number of extra words reserved in a chained written-area block. -/
  cW : ℕ
  /-- Number of extra words reserved in an unwritten-area block. -/
  cU : ℕ
  /-- Combined capacity constraint `cW + cU + 2 ≤ b`. -/
  hfit : cW + cU + 2 ≤ b

/-- Concrete state of an in-place block-chained initializable array storing `numBlocks * b`
elements in `mem : ℕ → ℕ` (addresses `[0, numBlocks * b)`) plus the 1-bit `fullInit` flag
(`D[0]`) and `O(1)` control metadata (`numBlocks`, `threshold`, `initVal`). -/
@[ext]
structure BlockChainedState where
  /-- Number of blocks `N = n / b`. -/
  numBlocks : ℕ
  /-- Full-initialization flag `D[0]`. When `true`, `mem` stores logical values directly. -/
  fullInit : Bool
  /-- Written/unwritten area threshold `t ∈ [0, N]`. Blocks `< t` are in the written area. -/
  threshold : ℕ
  /-- Initial value `initv` assigned by the last `init` call. -/
  initVal : ℕ
  /-- Word-addressed memory storing the array in `[0, numBlocks * b)`. -/
  mem : ℕ → ℕ

namespace BlockChainedState

/-- Number of blocks `|U|` currently in the unwritten area. -/
@[expose] def unwrittenBlocks (s : BlockChainedState) : ℕ := s.numBlocks - s.threshold

/-- Formula for `unwrittenBlocks` as `numBlocks - threshold`. -/
theorem unwrittenBlocks_eq (s : BlockChainedState) :
    s.unwrittenBlocks = s.numBlocks - s.threshold := rfl

/-- Structural invariant: `threshold ≤ numBlocks`, and `fullInit = true ↔ threshold = numBlocks`. -/
@[expose] def Valid (s : BlockChainedState) : Prop :=
  s.threshold ≤ s.numBlocks ∧ (s.fullInit = true ↔ s.threshold = s.numBlocks)

/-- Characterization of `BlockChainedState.Valid`. -/
theorem valid_iff (s : BlockChainedState) :
    s.Valid ↔ s.threshold ≤ s.numBlocks ∧ (s.fullInit = true ↔ s.threshold = s.numBlocks) :=
  Iff.rfl

/-- Word-boundedness invariant: `numBlocks`, `initVal`, and every memory cell fit in `w` bits. -/
@[expose] def Bounded (w : ℕ) (s : BlockChainedState) : Prop :=
  Fits w s.numBlocks ∧ Fits w s.initVal ∧ (∀ a, Fits w (s.mem a))

/-- Constant-time `init(N, x)` on arbitrary pre-existing (uninitialized) memory `mem`.
Sets `threshold := 0` and touches zero cells of `mem`. -/
@[expose] def init (N x : ℕ) (mem : ℕ → ℕ) : BlockChainedState × ℕ :=
  (⟨N, decide (N = 0), 0, x, mem⟩, 1)

/-- `init` sets `numBlocks` to `N`. -/
@[simp] theorem init_numBlocks (N x : ℕ) (mem : ℕ → ℕ) : (init N x mem).1.numBlocks = N := rfl

/-- `init` sets `fullInit` to `decide (N = 0)`. -/
@[simp] theorem init_fullInit (N x : ℕ) (mem : ℕ → ℕ) :
    (init N x mem).1.fullInit = decide (N = 0) := rfl

/-- `init` sets `threshold` to `0`. -/
@[simp] theorem init_threshold (N x : ℕ) (mem : ℕ → ℕ) : (init N x mem).1.threshold = 0 := rfl

/-- `init` sets `initVal` to `x`. -/
@[simp] theorem init_initVal (N x : ℕ) (mem : ℕ → ℕ) : (init N x mem).1.initVal = x := rfl

/-- `init` takes `1` Word-RAM step. -/
@[simp] theorem init_cost (N x : ℕ) (mem : ℕ → ℕ) : (init N x mem).2 = 1 := rfl

/-- `init` establishes `BlockChainedState.Valid`. -/
theorem valid_init (N x : ℕ) (mem : ℕ → ℕ) : (init N x mem).1.Valid := by
  unfold Valid init
  exact ⟨Nat.zero_le N, by simp [eq_comm]⟩

/-- `init` preserves word bounds whenever `N` and `x` fit in `w` bits. -/
theorem bounded_init {w N x : ℕ} {mem : ℕ → ℕ}
    (hN : Fits w N) (hx : Fits w x) (hmem : ∀ a, Fits w (mem a)) :
    (init N x mem).1.Bounded w := ⟨hN, hx, hmem⟩

/-- `init` does not modify memory at all. -/
@[simp] theorem init_mem (N x : ℕ) (mem : ℕ → ℕ) : (init N x mem).1.mem = mem := rfl

/-- After `init`, all `N` blocks are unwritten. -/
@[simp] theorem init_unwrittenBlocks (N x : ℕ) (mem : ℕ → ℕ) :
    (init N x mem).1.unwrittenBlocks = N := Nat.sub_zero N

end BlockChainedState

namespace BlockLayout

variable (L : BlockLayout)

/-- Every valid layout has block size at least `2`. -/
theorem two_le_b : 2 ≤ L.b := by have := L.hfit; omega

/-- Every valid layout has positive block size. -/
theorem b_pos : 0 < L.b := by have := L.hfit; omega

/-- Number of user words of a chained unwritten block `B_u` stored inside its written-area
partner `B_w = d(B_u)`. -/
@[expose] def userInWritten : ℕ := L.b - 1 - L.cW

/-- Formula for `userInWritten`. -/
theorem userInWritten_eq : L.userInWritten = L.b - 1 - L.cW := rfl

/-- Number of user words of a chained unwritten block `B_u` stored inside `B_u` itself. -/
@[expose] def userInUnwritten : ℕ := L.cW + 1

/-- Formula for `userInUnwritten`. -/
theorem userInUnwritten_eq : L.userInUnwritten = L.cW + 1 := rfl

/-- The user words split between `B_w` and `B_u` total exactly `b`. -/
theorem userInWritten_add_userInUnwritten : L.userInWritten + L.userInUnwritten = L.b := by
  have := L.hfit
  unfold userInWritten userInUnwritten
  omega

/-- Physical address of offset `off` inside block `B`. -/
@[expose] def cell (B off : ℕ) : ℕ := B * L.b + off

/-- Formula for `cell`. -/
theorem cell_eq (B off : ℕ) : L.cell B off = B * L.b + off := rfl

/-- Physical address of the chain pointer (offset `0`) of block `B`. -/
@[expose] def ptrAddr (B : ℕ) : ℕ := L.cell B 0

/-- Formula for `ptrAddr`. -/
theorem ptrAddr_eq (B : ℕ) : L.ptrAddr B = L.cell B 0 := rfl

/-- Physical address of the `j`-th extra word (`j < cW`) in a chained written block `B_w`. -/
@[expose] def writtenExtraAddr (B_w j : ℕ) : ℕ := L.cell B_w (1 + j)

/-- Formula for `writtenExtraAddr`. -/
theorem writtenExtraAddr_eq (B_w j : ℕ) : L.writtenExtraAddr B_w j = L.cell B_w (1 + j) := rfl

/-- Physical address of the `j`-th extra word (`j < cU`) in an unwritten block `B_u`. -/
@[expose] def unwrittenExtraAddr (B_u j : ℕ) : ℕ := L.cell B_u (1 + j)

/-- Formula for `unwrittenExtraAddr`. -/
theorem unwrittenExtraAddr_eq (B_u j : ℕ) : L.unwrittenExtraAddr B_u j = L.cell B_u (1 + j) := rfl

/-- Physical address storing the `r`-th logical word (`r < b`) of an unwritten block `B_u`
chained to written block `B_w`. -/
@[expose] def chainedDataAddr (B_w B_u r : ℕ) : ℕ :=
  if r < L.userInWritten then
    L.cell B_w (1 + L.cW + r)
  else
    L.cell B_u (1 + L.cU + (r - L.userInWritten))

/-- Branching formula for `chainedDataAddr`. -/
theorem chainedDataAddr_eq_ite (B_w B_u r : ℕ) :
    L.chainedDataAddr B_w B_u r =
      if r < L.userInWritten then L.cell B_w (1 + L.cW + r)
      else L.cell B_u (1 + L.cU + (r - L.userInWritten)) := rfl

/-- `chainedDataAddr` for offsets `r < userInWritten` resides in `B_w`. -/
theorem chainedDataAddr_of_lt {B_w B_u r : ℕ} (hr : r < L.userInWritten) :
    L.chainedDataAddr B_w B_u r = L.cell B_w (1 + L.cW + r) := by
  simp [chainedDataAddr, hr]

/-- `chainedDataAddr` for offsets `r ≥ userInWritten` resides in `B_u`. -/
theorem chainedDataAddr_of_ge {B_w B_u r : ℕ} (hr : ¬(r < L.userInWritten)) :
    L.chainedDataAddr B_w B_u r = L.cell B_u (1 + L.cU + (r - L.userInWritten)) := by
  simp [chainedDataAddr, hr]

/-- Distinct `(block, offset)` pairs with `offset < b` map to distinct physical addresses. -/
theorem cell_inj {B₁ B₂ o₁ o₂ : ℕ} (ho₁ : o₁ < L.b) (ho₂ : o₂ < L.b)
    (heq : L.cell B₁ o₁ = L.cell B₂ o₂) : B₁ = B₂ ∧ o₁ = o₂ := by
  unfold cell at heq
  have hb := L.b_pos
  have h1 : (B₁ * L.b + o₁) / L.b = B₁ := by
    rw [Nat.mul_comm B₁ L.b, Nat.mul_add_div hb, Nat.div_eq_of_lt ho₁, Nat.add_zero]
  have h2 : (B₂ * L.b + o₂) / L.b = B₂ := by
    rw [Nat.mul_comm B₂ L.b, Nat.mul_add_div hb, Nat.div_eq_of_lt ho₂, Nat.add_zero]
  have hB : B₁ = B₂ := by rw [← h1, heq, h2]
  subst hB
  exact ⟨rfl, by omega⟩

/-- Decomposing `i` by `L.b` recovers `i`. -/
theorem cell_div_mod (i : ℕ) : L.cell (i / L.b) (i % L.b) = i := by
  unfold cell
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i L.b

/-- The Katoh-Goto `b = 2` layout with no extra words (`cW = 0, cU = 0`). -/
@[expose] def katohGoto : BlockLayout where
  b := 2
  cW := 0
  cU := 0
  hfit := le_rfl

/-- The extra-buffer layout of Theorem 2 (`b > 2`, `cW = 0`, `cU = b - 2`). -/
@[expose] def extraArray (b : ℕ) (hb : 2 < b) : BlockLayout where
  b := b
  cW := 0
  cU := b - 2
  hfit := by omega

/-- Rearrangement properties for a layout `L` on two distinct blocks `B_w ≠ B_u`. -/
theorem chained_rearrangement {B_w B_u : ℕ} (hne : B_w ≠ B_u) :
    (Function.Injective (fun r : Fin L.b => L.chainedDataAddr B_w B_u r.val)) ∧
    (∀ r : Fin L.b,
      (∃ o < L.b, L.chainedDataAddr B_w B_u r.val = L.cell B_w o) ∨
      (∃ o < L.b, L.chainedDataAddr B_w B_u r.val = L.cell B_u o)) ∧
    (∀ r : Fin L.b,
      L.chainedDataAddr B_w B_u r.val ≠ L.ptrAddr B_w ∧
      L.chainedDataAddr B_w B_u r.val ≠ L.ptrAddr B_u) ∧
    (∀ r : Fin L.b, ∀ j < L.cW, L.chainedDataAddr B_w B_u r.val ≠ L.writtenExtraAddr B_w j) ∧
    (∀ r : Fin L.b, ∀ j < L.cU,
      L.chainedDataAddr B_w B_u r.val ≠ L.unwrittenExtraAddr B_u j) ∧
    (∀ j₁ < L.cW, ∀ j₂ < L.cU, L.writtenExtraAddr B_w j₁ ≠ L.unwrittenExtraAddr B_u j₂) ∧
    (∀ j < L.cW, L.writtenExtraAddr B_w j ≠ L.ptrAddr B_w ∧
      L.writtenExtraAddr B_w j ≠ L.ptrAddr B_u) ∧
    (∀ j < L.cU, L.unwrittenExtraAddr B_u j ≠ L.ptrAddr B_w ∧
      L.unwrittenExtraAddr B_u j ≠ L.ptrAddr B_u) := by
  have hfit := L.hfit
  have h1 : ∀ r < L.userInWritten, 1 + L.cW + r < L.b := by
    intro r hr; unfold userInWritten at hr; omega
  have h2 : ∀ r, L.userInWritten ≤ r → r < L.b → 1 + L.cU + (r - L.userInWritten) < L.b := by
    intro r hlo hhi; unfold userInWritten at hlo ⊢; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ heq
    ext
    dsimp only [chainedDataAddr] at heq
    split_ifs at heq with hr₁ hr₂ hr₂
    · have ⟨_, ho⟩ := L.cell_inj (h1 r₁.val hr₁) (h1 r₂.val hr₂) heq; omega
    · have ⟨hB, _⟩ := L.cell_inj (h1 r₁.val hr₁) (h2 r₂.val (by omega) r₂.isLt) heq
      exact absurd hB hne
    · have ⟨hB, _⟩ := L.cell_inj (h2 r₁.val (by omega) r₁.isLt) (h1 r₂.val hr₂) heq
      exact absurd hB.symm hne
    · have ⟨_, ho⟩ :=
        L.cell_inj (h2 r₁.val (by omega) r₁.isLt) (h2 r₂.val (by omega) r₂.isLt) heq
      omega
  · intro r
    unfold chainedDataAddr
    split_ifs with hr
    · exact Or.inl ⟨1 + L.cW + r.val, h1 r.val hr, rfl⟩
    · exact Or.inr ⟨1 + L.cU + (r.val - L.userInWritten), h2 r.val (by omega) r.isLt, rfl⟩
  · intro r
    unfold chainedDataAddr ptrAddr
    split_ifs with hr
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have ⟨_, ho⟩ := L.cell_inj (h1 r.val hr) L.b_pos h; omega
      · have ⟨hB, _⟩ := L.cell_inj (h1 r.val hr) L.b_pos h; exact hne hB
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have ⟨hB, _⟩ := L.cell_inj (h2 r.val (by omega) r.isLt) L.b_pos h; exact hne hB.symm
      · have ⟨_, ho⟩ := L.cell_inj (h2 r.val (by omega) r.isLt) L.b_pos h; omega
  · intro r j hj
    unfold chainedDataAddr writtenExtraAddr
    split_ifs with hr
    · intro h; have ⟨_, ho⟩ := L.cell_inj (h1 r.val hr) (by omega) h; omega
    · intro h
      have ⟨hB, _⟩ := L.cell_inj (h2 r.val (by omega) r.isLt) (by omega) h
      exact hne hB.symm
  · intro r j hj
    unfold chainedDataAddr unwrittenExtraAddr
    split_ifs with hr
    · intro h; have ⟨hB, _⟩ := L.cell_inj (h1 r.val hr) (by omega) h; exact hne hB
    · intro h; have ⟨_, ho⟩ := L.cell_inj (h2 r.val (by omega) r.isLt) (by omega) h; omega
  · intro j₁ hj₁ j₂ hj₂ h
    have ⟨hB, _⟩ := L.cell_inj (by omega) (by omega) h
    exact hne hB
  · intro j hj
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ⟨_, ho⟩ := L.cell_inj (by omega) L.b_pos h; omega
    · have ⟨hB, _⟩ := L.cell_inj (by omega) L.b_pos h; exact hne hB
  · intro j hj
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have ⟨hB, _⟩ := L.cell_inj (by omega) L.b_pos h; exact hne hB.symm
    · have ⟨_, ho⟩ := L.cell_inj (by omega) L.b_pos h; omega

/-- A chained user-data address never equals any block's chain-pointer address. -/
theorem chainedDataAddr_ne_ptrAddr {B_w B_u r B' : ℕ} (hr : r < L.b) :
    L.chainedDataAddr B_w B_u r ≠ L.ptrAddr B' := by
  have hfit := L.hfit
  unfold chainedDataAddr ptrAddr
  split_ifs with hlt
  · intro h; have ⟨_, ho⟩ := L.cell_inj (by unfold userInWritten at hlt; omega) L.b_pos h; omega
  · intro h
    have ⟨_, ho⟩ := L.cell_inj (by unfold userInWritten at hlt ⊢; omega) L.b_pos h; omega

/-- A chained user-data address never equals any block's unwritten extra-buffer address
(when `B_w ≠ B_e`). -/
theorem chainedDataAddr_ne_unwrittenExtraAddr {B_w B_u r B_e j : ℕ}
    (hr : r < L.b) (hj : j < L.cU) (hBw : B_w ≠ B_e) :
    L.chainedDataAddr B_w B_u r ≠ L.unwrittenExtraAddr B_e j := by
  have hfit := L.hfit
  unfold chainedDataAddr unwrittenExtraAddr
  split_ifs with hlt
  · intro h
    have ⟨hB, _⟩ := L.cell_inj (by unfold userInWritten at hlt; omega) (by omega) h
    exact hBw hB
  · intro h
    have ⟨_, ho⟩ := L.cell_inj (by unfold userInWritten at hlt ⊢; omega) (by omega) h
    omega

end BlockLayout

/-- **Fact 6 (`fact:space-in-chained-block`)**: Given any extra-word budgets `cW` for `B_w` and
`cU` for `B_u` and any block size `b ≥ cW + cU + 2`, the user words of a chained block pair
`(B_w, B_u)` (`B_w ≠ B_u`) can be rearranged across `B_w` and `B_u` so that all `b` user-word
slots are pairwise distinct, lie inside `B_w` or `B_u`, and are disjoint from both chain pointers
as well as all `cW` extra words in `B_w` and `cU` extra words in `B_u`. -/
theorem fact_space_in_chained_block (cW cU b : ℕ) (hb : cW + cU + 2 ≤ b) :
    let L : BlockLayout := ⟨b, cW, cU, hb⟩
    ∀ {B_w B_u : ℕ}, B_w ≠ B_u →
      (Function.Injective (fun r : Fin L.b => L.chainedDataAddr B_w B_u r.val)) ∧
      (∀ r : Fin L.b,
        (∃ o < L.b, L.chainedDataAddr B_w B_u r.val = L.cell B_w o) ∨
        (∃ o < L.b, L.chainedDataAddr B_w B_u r.val = L.cell B_u o)) ∧
      (∀ r : Fin L.b,
        L.chainedDataAddr B_w B_u r.val ≠ L.ptrAddr B_w ∧
        L.chainedDataAddr B_w B_u r.val ≠ L.ptrAddr B_u) ∧
      (∀ r : Fin L.b, ∀ j < L.cW, L.chainedDataAddr B_w B_u r.val ≠ L.writtenExtraAddr B_w j) ∧
      (∀ r : Fin L.b, ∀ j < L.cU,
        L.chainedDataAddr B_w B_u r.val ≠ L.unwrittenExtraAddr B_u j) ∧
      (∀ j₁ < L.cW, ∀ j₂ < L.cU, L.writtenExtraAddr B_w j₁ ≠ L.unwrittenExtraAddr B_u j₂) ∧
      (∀ j < L.cW, L.writtenExtraAddr B_w j ≠ L.ptrAddr B_w ∧
        L.writtenExtraAddr B_w j ≠ L.ptrAddr B_u) ∧
      (∀ j < L.cU, L.unwrittenExtraAddr B_u j ≠ L.ptrAddr B_w ∧
        L.unwrittenExtraAddr B_u j ≠ L.ptrAddr B_u) :=
  fun {_ _} hne => (⟨b, cW, cU, hb⟩ : BlockLayout).chained_rearrangement hne

end Papers.arxiv_1803_09675
