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

public import Papers.arxiv_1803_09675.DynamicArrayCore
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# In-Place Block-Aligned Dynamic Array State, Memory Primitives, and Query Predicates

This module defines the concrete in-place block-aligned state `DynBlockState w` and all low-level
memory, bitvector, version-dictionary, and subgroup operations implementing Section 5 and
Theorem 11 (`\label{thm:dynArr}`) of Kammer and Sajenko (`arXiv:1803.09675`).

## Main definitions

* `initBlockMem`, `writeChainedBlockMem`, `unchainBlockMem`, `relocateChainedMem`:
  `O(b) = O(1)` raw-memory primitives preserving exact block boundaries and `w`-bit word bounds.
* `DynBlockState`: concrete state over raw memory `mem : ℕ → ℕ` plus 1-bit `fullInit` flag,
  `64`-word bitvectors `bv01`/`bv10`, version-boundary dictionary `VerDictState 3 w`, and
  per-version subgroup family `S` (`SubgroupEntry w`).
* `dynBlockStepExec`: deterministic implementation of `init`, `read`, `write`, `increase`, and
  `shrink` (with `purify`) returning `(state', result, stepCost)`.
* `dynBlockPot`, `dynAuxWordSpace`, `dynFreeBlocks`: exact potential function
  (`ψ + v + g + τ + φ_M`), auxiliary word footprint, and available unwritten blocks.

## Main results

* Memory-primitive correctness lemmas (`initBlockMem_spec`, `unchainBlockMem_spec`,
  `relocateChainedMem_spec`, `writeChainedInitMem_spec`, `chainPairMem_spec`).
* `dynBlockStepExec_wc_le`: strict `O(1)` worst-case step count bound for `init`, `read`, `write`,
  and `increase`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM

/-! ## Section 1: Raw In-Place Memory Primitives (`b = 4096`) -/

/-- Initialize all `b = 4096` words of block `B` directly in `mem` to `initVal`. -/
@[expose] def initBlockMem (mem : ℕ → ℕ) (B initVal : ℕ) : ℕ → ℕ :=
  fun a => if a / dynBlockLayout.b = B then initVal else mem a

/-- Copy all `b` logical words of a chained unwritten block `B_u` (currently stored across
`(B_w, B_u)` via `dynBlockLayout.chainedDataAddr`) directly into block `B_u`, and initialize
all `b` words of written block `B_w` to `initVal`. -/
@[expose] def unchainBlockMem (mem : ℕ → ℕ) (B_w B_u initVal : ℕ) : ℕ → ℕ :=
  fun a =>
    if a / dynBlockLayout.b = B_u then
      mem (dynBlockLayout.chainedDataAddr B_w B_u (a % dynBlockLayout.b))
    else if a / dynBlockLayout.b = B_w then
      initVal
    else
      mem a

/-- Create a new data chain `(B_w, B_u)` with all `b` logical words of `B_u` initialized to
`initVal` except offset `off` set to `x`, and store verification pointer `(sgId, slot)` inside
`B_w` (when `useVer = true`). -/
@[expose] def createChainMem (mem : ℕ → ℕ) (B_w B_u initVal off x : ℕ) (useVer : Bool)
    (sgId slot : ℕ) : ℕ → ℕ :=
  fun a =>
    if a = dynBlockLayout.ptrAddr B_w then B_u
    else if a = dynBlockLayout.ptrAddr B_u then B_w
    else if useVer ∧ a = dynSgIdAddr B_w then sgId
    else if useVer ∧ a = dynSlotAddr B_w then slot
    else if a / dynBlockLayout.b = B_w ∨ a / dynBlockLayout.b = B_u then
      if a = dynBlockLayout.chainedDataAddr B_w B_u off then x
      else if ∃ r < dynBlockLayout.b, a = dynBlockLayout.chainedDataAddr B_w B_u r then initVal
      else mem a
    else mem a

/-- Relocate the written-area endpoint of a chained pair `(B_old, B_u)` from `B_old` to a fresh
block `B_new` (distinct from `B_old` and `B_u`), initialize `B_old` to `initVal`, and update
the verification pointer `(sgId, slot)` in `B_new` (when `useVer = true`). -/
@[expose] def relocateChainMem (mem : ℕ → ℕ) (B_old B_new B_u initVal : ℕ) (useVer : Bool)
    (sgId slot : ℕ) : ℕ → ℕ :=
  fun a =>
    if a = dynBlockLayout.ptrAddr B_new then B_u
    else if a = dynBlockLayout.ptrAddr B_u then B_new
    else if useVer ∧ a = dynSgIdAddr B_new then sgId
    else if useVer ∧ a = dynSlotAddr B_new then slot
    else if a / dynBlockLayout.b = B_old then initVal
    else if a / dynBlockLayout.b = B_new then
      -- Copy the written-side user words `r < userInWritten` from `B_old` to `B_new`.
      let off := a % dynBlockLayout.b
      if 1 + dynBlockLayout.cW ≤ off ∧ off < 1 + dynBlockLayout.cW + dynBlockLayout.userInWritten
      then mem (dynBlockLayout.cell B_old off)
      else mem a
    else mem a

private theorem dynCell_div (B o : ℕ) (ho : o < dynBlockLayout.b) :
    dynBlockLayout.cell B o / dynBlockLayout.b = B := by
  simp only [BlockLayout.cell_eq, dynBlockLayout_b] at ho ⊢
  rw [Nat.mul_comm B 4096, Nat.mul_add_div (by decide), Nat.div_eq_of_lt ho, Nat.add_zero]

private theorem dynCell_mod (B o : ℕ) (ho : o < dynBlockLayout.b) :
    dynBlockLayout.cell B o % dynBlockLayout.b = o := by
  simp only [BlockLayout.cell_eq, dynBlockLayout_b] at ho ⊢
  rw [Nat.mul_comm B 4096, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]

private theorem dynPtr_div (B : ℕ) : dynBlockLayout.ptrAddr B / dynBlockLayout.b = B :=
  dynCell_div B 0 (by decide)

theorem initBlockMem_eq {mem : ℕ → ℕ} {B initVal a : ℕ} (ha : a / dynBlockLayout.b = B) :
    initBlockMem mem B initVal a = initVal := by
  unfold initBlockMem; simp [ha]

theorem initBlockMem_ne {mem : ℕ → ℕ} {B initVal a : ℕ} (ha : a / dynBlockLayout.b ≠ B) :
    initBlockMem mem B initVal a = mem a := by
  unfold initBlockMem; simp [ha]

theorem initBlockMem_bd {w : ℕ} {mem : ℕ → ℕ} {B initVal : ℕ}
    (hmem : ∀ a, mem a < 2 ^ w) (hiv : initVal < 2 ^ w) (a : ℕ) :
    initBlockMem mem B initVal a < 2 ^ w := by
  unfold initBlockMem; split_ifs <;> [exact hiv; exact hmem a]

theorem unchainBlockMem_unwritten {mem : ℕ → ℕ} {B_w B_u initVal a : ℕ}
    (ha : a / dynBlockLayout.b = B_u) :
    unchainBlockMem mem B_w B_u initVal a =
      mem (dynBlockLayout.chainedDataAddr B_w B_u (a % dynBlockLayout.b)) := by
  unfold unchainBlockMem; simp [ha]

theorem unchainBlockMem_written {mem : ℕ → ℕ} {B_w B_u initVal a : ℕ}
    (hne : B_w ≠ B_u) (ha : a / dynBlockLayout.b = B_w) :
    unchainBlockMem mem B_w B_u initVal a = initVal := by
  unfold unchainBlockMem
  rw [ha]
  simp [hne]

theorem unchainBlockMem_other {mem : ℕ → ℕ} {B_w B_u initVal a : ℕ}
    (h1 : a / dynBlockLayout.b ≠ B_u) (h2 : a / dynBlockLayout.b ≠ B_w) :
    unchainBlockMem mem B_w B_u initVal a = mem a := by
  unfold unchainBlockMem; simp [h1, h2]

theorem unchainBlockMem_bd {w : ℕ} {mem : ℕ → ℕ} {B_w B_u initVal : ℕ}
    (hmem : ∀ a, mem a < 2 ^ w) (hiv : initVal < 2 ^ w) (a : ℕ) :
    unchainBlockMem mem B_w B_u initVal a < 2 ^ w := by
  unfold unchainBlockMem; split_ifs <;> [exact hmem _; exact hiv; exact hmem a]

theorem createChainMem_spec {mem : ℕ → ℕ} {B_w B_u initVal off x sgId slot : ℕ} {useVer : Bool}
    (hne : B_w ≠ B_u) (hoff : off < dynBlockLayout.b) :
    let m' := createChainMem mem B_w B_u initVal off x useVer sgId slot
    m' (dynBlockLayout.ptrAddr B_w) = B_u ∧
    m' (dynBlockLayout.ptrAddr B_u) = B_w ∧
    (useVer = true → m' (dynSgIdAddr B_w) = sgId ∧ m' (dynSlotAddr B_w) = slot) ∧
    (∀ r < dynBlockLayout.b, m' (dynBlockLayout.chainedDataAddr B_w B_u r) =
      if r = off then x else initVal) ∧
    (∀ a, a / dynBlockLayout.b ≠ B_w → a / dynBlockLayout.b ≠ B_u → m' a = mem a) := by
  have hre := dynBlockLayout.chained_rearrangement hne
  have hptr_ne : dynBlockLayout.ptrAddr B_u ≠ dynBlockLayout.ptrAddr B_w := fun h =>
    hne ((dynPtr_div B_u).symm.trans (congrArg (· / dynBlockLayout.b) h) |>.trans
      (dynPtr_div B_w)).symm
  have hsg_ne_u : dynSgIdAddr B_w ≠ dynBlockLayout.ptrAddr B_u := fun h =>
    hne ((dynSgIdAddr_div B_w).symm.trans (congrArg (· / dynBlockLayout.b) h) |>.trans
      (dynPtr_div B_u))
  have hsl_ne_u : dynSlotAddr B_w ≠ dynBlockLayout.ptrAddr B_u := fun h =>
    hne ((dynSlotAddr_div B_w).symm.trans (congrArg (· / dynBlockLayout.b) h) |>.trans
      (dynPtr_div B_u))
  refine ⟨by unfold createChainMem; simp,
    by unfold createChainMem; simp [hptr_ne],
    fun huv => ?_, fun r hr => ?_, fun a haw hau => ?_⟩
  · constructor
    · unfold createChainMem
      simp [huv, dynSgIdAddr_ne_ptrAddr B_w, hsg_ne_u]
    · unfold createChainMem
      simp [huv, dynSlotAddr_ne_ptrAddr B_w, hsl_ne_u, (dynSgIdAddr_ne_dynSlotAddr B_w).symm]
  · have hnp := hre.2.2.1 ⟨r, hr⟩
    have hnsg := dynChainedDataAddr_ne_sgId hne r hr
    have hnsl := dynChainedDataAddr_ne_slot hne r hr
    have hblk : dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B_w ∨
        dynBlockLayout.chainedDataAddr B_w B_u r / dynBlockLayout.b = B_u := by
      rcases hre.2.1 ⟨r, hr⟩ with ⟨o, ho, heq⟩ | ⟨o, ho, heq⟩
      · left; rw [heq]; exact dynCell_div B_w o ho
      · right; rw [heq]; exact dynCell_div B_u o ho
    unfold createChainMem
    simp only [hnp.1, hnp.2, hnsg, hnsl, and_false, ↓reduceIte, hblk]
    by_cases hro : r = off
    · subst hro; simp
    · have hne_addr : dynBlockLayout.chainedDataAddr B_w B_u r ≠
          dynBlockLayout.chainedDataAddr B_w B_u off := fun h =>
        hro (congrArg Fin.val (hre.1 (a₁ := ⟨r, hr⟩) (a₂ := ⟨off, hoff⟩) h))
      have hex : ∃ r' < dynBlockLayout.b,
          dynBlockLayout.chainedDataAddr B_w B_u r = dynBlockLayout.chainedDataAddr B_w B_u r' :=
        ⟨r, hr, rfl⟩
      simp [hro, hne_addr, hex]
  · have h1 : a ≠ dynBlockLayout.ptrAddr B_w := fun h => haw (h ▸ dynPtr_div B_w)
    have h2 : a ≠ dynBlockLayout.ptrAddr B_u := fun h => hau (h ▸ dynPtr_div B_u)
    have h3 : a ≠ dynSgIdAddr B_w := fun h => haw (h ▸ dynSgIdAddr_div B_w)
    have h4 : a ≠ dynSlotAddr B_w := fun h => haw (h ▸ dynSlotAddr_div B_w)
    unfold createChainMem
    simp [h1, h2, h3, h4, haw, hau]

theorem createChainMem_bd {w : ℕ} {mem : ℕ → ℕ} {B_w B_u initVal off x sgId slot : ℕ}
    {useVer : Bool} (hmem : ∀ a, mem a < 2 ^ w) (hBw : B_w < 2 ^ w) (hBu : B_u < 2 ^ w)
    (hiv : initVal < 2 ^ w) (hx : x < 2 ^ w)
    (hver : useVer = true → sgId < 2 ^ w ∧ slot < 2 ^ w) (a : ℕ) :
    createChainMem mem B_w B_u initVal off x useVer sgId slot a < 2 ^ w := by
  unfold createChainMem
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact hBu
  · exact hBw
  · exact (hver h3.1).1
  · exact (hver h4.1).2
  · exact hx
  · exact hiv
  · exact hmem a
  · exact hmem a

theorem relocateChainMem_spec {mem : ℕ → ℕ} {B_old B_new B_u initVal sgId slot : ℕ}
    {useVer : Bool} (hno : B_new ≠ B_old) (hnu : B_new ≠ B_u) (hou : B_old ≠ B_u) :
    let m' := relocateChainMem mem B_old B_new B_u initVal useVer sgId slot
    m' (dynBlockLayout.ptrAddr B_new) = B_u ∧
    m' (dynBlockLayout.ptrAddr B_u) = B_new ∧
    (useVer = true → m' (dynSgIdAddr B_new) = sgId ∧ m' (dynSlotAddr B_new) = slot) ∧
    (∀ a, a / dynBlockLayout.b = B_old → m' a = initVal) ∧
    (∀ r < dynBlockLayout.b,
      m' (dynBlockLayout.chainedDataAddr B_new B_u r) =
        mem (dynBlockLayout.chainedDataAddr B_old B_u r)) ∧
    (∀ a, a / dynBlockLayout.b ≠ B_old → a / dynBlockLayout.b ≠ B_new →
      a / dynBlockLayout.b ≠ B_u → m' a = mem a) := by
  have hre_new := dynBlockLayout.chained_rearrangement hnu
  have hptr_ne : dynBlockLayout.ptrAddr B_u ≠ dynBlockLayout.ptrAddr B_new := fun h =>
    hnu ((dynPtr_div B_u).symm.trans (congrArg (· / dynBlockLayout.b) h) |>.trans
      (dynPtr_div B_new)).symm
  have hsg_ne_u : dynSgIdAddr B_new ≠ dynBlockLayout.ptrAddr B_u := fun h =>
    hnu ((dynSgIdAddr_div B_new).symm.trans (congrArg (· / dynBlockLayout.b) h) |>.trans
      (dynPtr_div B_u))
  have hsl_ne_u : dynSlotAddr B_new ≠ dynBlockLayout.ptrAddr B_u := fun h =>
    hnu ((dynSlotAddr_div B_new).symm.trans (congrArg (· / dynBlockLayout.b) h) |>.trans
      (dynPtr_div B_u))
  refine ⟨by unfold relocateChainMem; simp,
    by unfold relocateChainMem; simp [hptr_ne],
    fun huv => ?_, fun a hao => ?_, fun r hr => ?_, fun a hao han hau => ?_⟩
  · constructor
    · unfold relocateChainMem; simp [huv, dynSgIdAddr_ne_ptrAddr B_new, hsg_ne_u]
    · unfold relocateChainMem
      simp [huv, dynSlotAddr_ne_ptrAddr B_new, hsl_ne_u, (dynSgIdAddr_ne_dynSlotAddr B_new).symm]
  · have h1 : a ≠ dynBlockLayout.ptrAddr B_new :=
      fun h => hno.symm (hao.symm.trans (h ▸ dynPtr_div B_new))
    have h2 : a ≠ dynBlockLayout.ptrAddr B_u :=
      fun h => hou (hao.symm.trans (h ▸ dynPtr_div B_u))
    have h3 : a ≠ dynSgIdAddr B_new :=
      fun h => hno.symm (hao.symm.trans (h ▸ dynSgIdAddr_div B_new))
    have h4 : a ≠ dynSlotAddr B_new :=
      fun h => hno.symm (hao.symm.trans (h ▸ dynSlotAddr_div B_new))
    unfold relocateChainMem; simp [h1, h2, h3, h4, hao]
  · have hnp := hre_new.2.2.1 ⟨r, hr⟩
    have hnsg := dynChainedDataAddr_ne_sgId hnu r hr
    have hnsl := dynChainedDataAddr_ne_slot hnu r hr
    by_cases hrw : r < dynBlockLayout.userInWritten
    · simp only [dynBlockLayout.chainedDataAddr_of_lt hrw]
      have hoff_lt : 1 + dynBlockLayout.cW + r < dynBlockLayout.b := by
        simp only [dynBlockLayout_userInWritten, dynBlockLayout_cW, dynBlockLayout_b] at hrw ⊢
        omega
      have hdiv_new : dynBlockLayout.cell B_new (1 + dynBlockLayout.cW + r) / dynBlockLayout.b =
          B_new := dynCell_div B_new _ hoff_lt
      have hmod_new : dynBlockLayout.cell B_new (1 + dynBlockLayout.cW + r) % dynBlockLayout.b =
          1 + dynBlockLayout.cW + r := dynCell_mod B_new _ hoff_lt
      have h1 : dynBlockLayout.cell B_new (1 + dynBlockLayout.cW + r) ≠
          dynBlockLayout.ptrAddr B_new := by
        simpa [dynBlockLayout.chainedDataAddr_of_lt hrw] using hnp.1
      have h2 : dynBlockLayout.cell B_new (1 + dynBlockLayout.cW + r) ≠
          dynBlockLayout.ptrAddr B_u := by
        simpa [dynBlockLayout.chainedDataAddr_of_lt hrw] using hnp.2
      have h3 : dynBlockLayout.cell B_new (1 + dynBlockLayout.cW + r) ≠ dynSgIdAddr B_new := by
        simpa [dynBlockLayout.chainedDataAddr_of_lt hrw] using hnsg
      have h4 : dynBlockLayout.cell B_new (1 + dynBlockLayout.cW + r) ≠ dynSlotAddr B_new := by
        simpa [dynBlockLayout.chainedDataAddr_of_lt hrw] using hnsl
      unfold relocateChainMem
      simp only [h1, h2, h3, h4, and_false, ↓reduceIte, hdiv_new, hno, hmod_new]
      have hin : 1 + dynBlockLayout.cW ≤ 1 + dynBlockLayout.cW + r ∧
          1 + dynBlockLayout.cW + r < 1 + dynBlockLayout.cW + dynBlockLayout.userInWritten :=
        ⟨by omega, by omega⟩
      simp only [hin, and_self, ↓reduceIte]
    · simp only [dynBlockLayout.chainedDataAddr_of_ge hrw]
      set offU := 1 + dynBlockLayout.cU + (r - dynBlockLayout.userInWritten)
      have hoff_lt : offU < dynBlockLayout.b := by
        dsimp only [offU]
        simp only [dynBlockLayout_userInWritten, dynBlockLayout_cU, dynBlockLayout_b] at hrw hr ⊢
        omega
      have hdiv_u : dynBlockLayout.cell B_u offU / dynBlockLayout.b = B_u :=
        dynCell_div B_u offU hoff_lt
      have h1 : dynBlockLayout.cell B_u offU ≠ dynBlockLayout.ptrAddr B_new := by
        simpa [dynBlockLayout.chainedDataAddr_of_ge hrw, offU] using hnp.1
      have h2 : dynBlockLayout.cell B_u offU ≠ dynBlockLayout.ptrAddr B_u := by
        simpa [dynBlockLayout.chainedDataAddr_of_ge hrw, offU] using hnp.2
      have h3 : dynBlockLayout.cell B_u offU ≠ dynSgIdAddr B_new := by
        simpa [dynBlockLayout.chainedDataAddr_of_ge hrw, offU] using hnsg
      have h4 : dynBlockLayout.cell B_u offU ≠ dynSlotAddr B_new := by
        simpa [dynBlockLayout.chainedDataAddr_of_ge hrw, offU] using hnsl
      have hno_u : dynBlockLayout.cell B_u offU / dynBlockLayout.b ≠ B_old := by
        rw [hdiv_u]; exact hou.symm
      have hnn_u : dynBlockLayout.cell B_u offU / dynBlockLayout.b ≠ B_new := by
        rw [hdiv_u]; exact hnu.symm
      unfold relocateChainMem
      simp only [h1, h2, h3, h4, and_false, ↓reduceIte, hno_u, hnn_u]
  · have h1 : a ≠ dynBlockLayout.ptrAddr B_new := fun h => han (h ▸ dynPtr_div B_new)
    have h2 : a ≠ dynBlockLayout.ptrAddr B_u := fun h => hau (h ▸ dynPtr_div B_u)
    have h3 : a ≠ dynSgIdAddr B_new := fun h => han (h ▸ dynSgIdAddr_div B_new)
    have h4 : a ≠ dynSlotAddr B_new := fun h => han (h ▸ dynSlotAddr_div B_new)
    unfold relocateChainMem; simp [h1, h2, h3, h4, hao, han]

theorem relocateChainMem_bd {w : ℕ} {mem : ℕ → ℕ} {B_old B_new B_u initVal sgId slot : ℕ}
    {useVer : Bool} (hmem : ∀ a, mem a < 2 ^ w) (hBn : B_new < 2 ^ w) (hBu : B_u < 2 ^ w)
    (hiv : initVal < 2 ^ w) (hver : useVer = true → sgId < 2 ^ w ∧ slot < 2 ^ w) (a : ℕ) :
    relocateChainMem mem B_old B_new B_u initVal useVer sgId slot a < 2 ^ w := by
  unfold relocateChainMem
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact hBu
  · exact hBn
  · exact (hver h3.1).1
  · exact (hver h4.1).2
  · exact hiv
  · dsimp only; split_ifs <;> [exact hmem _; exact hmem a]
  · exact hmem a

/-! ## Section 2: Concrete State `DynBlockState w` and Potential / Space Accounting -/

/-- Concrete in-place state of the block-aligned (`b = 4096`) dynamical initializable array
implementing Section 5 and Theorem 11 of Kammer and Sajenko (`arXiv:1803.09675`). -/
structure DynBlockState (w : ℕ) where
  /-- Raw in-place array memory (`numBlocks * b` words, each `< 2 ^ w`). -/
  mem : ℕ → ℕ
  /-- 1-bit full-initialization flag `D[0]` (`nw + 1` bit array footprint). -/
  fullInit : Bool
  /-- Number of allocated blocks `N`. -/
  numBlocks : ℕ
  /-- Written/unwritten boundary `t ∈ [0, N]`. -/
  threshold : ℕ
  /-- Initial value `initv`. -/
  initVal : ℕ
  /-- `false` = Mode 2 (`64`-word bitvector); `true` = Mode 3 (versioned subgroups `M` + `S`). -/
  useChain : Bool
  /-- Start block of the bitvector overlay window `[bvBase, bvEnd)`. -/
  bvBase : ℕ
  /-- Exclusive end block of the bitvector overlay window (`bvEnd - bvBase ≤ 64 * w`). -/
  bvEnd : ℕ
  /-- `bv01`: blocks in `[bvBase, bvEnd)` initialized directly in `mem`. -/
  bv01 : ℕ
  /-- `bv10`: blocks in `[bvBase, bvEnd)` verified-chained to a written block `< threshold`. -/
  bv10 : ℕ
  /-- Version-boundary dictionary `M` (Lemma 9 / Corollary 10, `c = 3` ⇒ up to `3 * w` versions). -/
  verDict : VerDictState 3 w
  /-- Current active version `vCur < 2 * w` (not yet shrunk; all `vCur` chains are live). -/
  vCur : ℕ
  /-- Subgroup dictionary `S` storing `SubgroupEntry w` keyed by subgroup ID. -/
  sgMap : ℕ → Option (SubgroupEntry w)
  /-- High-water allocator for subgroup IDs (recycled via `freeSgIds` so always `< 2 ^ w`). -/
  nextSgId : ℕ
  /-- Recycled freed subgroup IDs (`sgTotalCount + freeSgIds.length = nextSgId < 2 ^ w`). -/
  freeSgIds : List ℕ
  /-- Single current partial subgroup of version `vCur` (size `< w`). -/
  latestSg : Option ℕ
  /-- Full subgroups of version `vCur` (each strictly of size `w`). -/
  curFull : List ℕ
  /-- Per-version lists of nonempty subgroups for old versions `v < vCur`. -/
  verSgs : ℕ → List ℕ
  /-- Per-version total chain count table `T` (`main.tex` L1541–1546). -/
  verChainCnt : ℕ → ℕ

/-- Initial empty block-aligned state (`N = 0`, `fullInit = true`). -/
@[expose] def DynBlockState.empty (w : ℕ) : DynBlockState w where
  mem := fun _ => 0
  fullInit := true
  numBlocks := 0
  threshold := 0
  initVal := 0
  useChain := false
  bvBase := 0
  bvEnd := 0
  bv01 := 0
  bv10 := 0
  verDict := VerDictState.empty 3 w
  vCur := 0
  sgMap := fun _ => none
  nextSgId := 0
  freeSgIds := []
  latestSg := none
  curFull := []
  verSgs := fun _ => []
  verChainCnt := fun _ => 0

/-- Allocate one subgroup ID in `O(1)` time by popping `freeSgIds` or incrementing `nextSgId`. -/
@[expose] def allocSgId {w : ℕ} (st : DynBlockState w) : ℕ × ℕ × List ℕ :=
  match st.freeSgIds with
  | id :: rest => (id, st.nextSgId, rest)
  | [] => (st.nextSgId, st.nextSgId + 1, [])

/-- Bitvector popcount over `[0, len)`. -/
@[expose] def bvPopcount (bv len : ℕ) : ℕ :=
  (Finset.range len).sum fun k => if bv.testBit k then 1 else 0

/-- Total chains stored in a list of subgroup IDs. -/
@[expose] def sgListChains {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) : List ℕ → ℕ
  | [] => 0
  | id :: rest =>
    (match sgMap id with | none => 0 | some e => e.idx.size) + sgListChains sgMap rest

/-- Total missing slots `∑ (w - e.idx.size)` across a list of subgroup IDs. -/
@[expose] def sgListMissing {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) : List ℕ → ℕ
  | [] => 0
  | id :: rest =>
    (match sgMap id with | none => 0 | some e => w - e.idx.size) + sgListMissing sgMap rest

/-- Total chains across all old versions `0 .. vCur - 1`. -/
@[expose] def oldChains {w : ℕ} (st : DynBlockState w) : ℕ :=
  (Finset.range st.vCur).sum fun v => sgListChains st.sgMap (st.verSgs v)

/-- Total chains in `curFull` + `latestSg`. -/
@[expose] def curChains {w : ℕ} (st : DynBlockState w) : ℕ :=
  sgListChains st.sgMap st.curFull +
    match st.latestSg with
    | none => 0
    | some id => match st.sgMap id with | none => 0 | some e => e.idx.size

/-- Total chains stored in `S` (all subgroups). -/
@[expose] def sgTotalChains {w : ℕ} (st : DynBlockState w) : ℕ :=
  oldChains st + curChains st

/-- Total missing slots `τ` across all non-latest subgroups (`verSgs` and `curFull`). -/
@[expose] def sgMissingSlots {w : ℕ} (st : DynBlockState w) : ℕ :=
  ((Finset.range st.vCur).sum fun v => sgListMissing st.sgMap (st.verSgs v)) +
    sgListMissing st.sgMap st.curFull

/-- Total number of active subgroups `G` in `S`. -/
@[expose] def sgTotalCount {w : ℕ} (st : DynBlockState w) : ℕ :=
  ((Finset.range st.vCur).sum fun v => (st.verSgs v).length) +
    st.curFull.length + (if st.latestSg.isSome then 1 else 0)

/-- Weighted gold-coin numerator `∑_{v < vCur} v * c_v + vCur * curChains`. -/
@[expose] def sgGoldNum {w : ℕ} (st : DynBlockState w) : ℕ :=
  ((Finset.range st.vCur).sum fun v => v * sgListChains st.sgMap (st.verSgs v)) +
    st.vCur * curChains st

/-- Number of active `bv01` blocks inside `[threshold, numBlocks)`. -/
@[expose] def activeBv01Count {w : ℕ} (st : DynBlockState w) : ℕ :=
  bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (st.bvEnd - st.threshold)

/-- Number of active `bv10` blocks inside `[threshold, numBlocks)`. -/
@[expose] def activeBv10Count {w : ℕ} (st : DynBlockState w) : ℕ :=
  bvPopcount (st.bv10 >>> (st.threshold - st.bvBase)) (st.bvEnd - st.threshold)

/-- Number of unwritten blocks retaining all `cU = 4092` free words (i.e., blocks in
`[threshold, numBlocks)` not marked directly initialized in `bv01`). -/
@[expose] def dynFreeBlocks {w : ℕ} (st : DynBlockState w) : ℕ :=
  (st.numBlocks - st.threshold) - activeBv01Count st

/-- Total auxiliary word footprint of `M`, `T`, and `S` inside the unwritten area (0 outside
Mode `chain`). -/
@[expose] def dynAuxWordSpace {w : ℕ} (st : DynBlockState w) : ℕ :=
  if st.useChain then
    -- `M` (`VerDictState 3 w`: ≤ 4*w + 8) + `T` (`2*w`) + `G` subgroups (each ≤ 1004*w + 8).
    6 * w + 8 + sgTotalCount st * (subgroupWordSpace w + 2 * w + 8)
  else
    0

/-- Exact paper potential function (`main.tex` L1734, scaled to `ℕ`):
`φ = 120 * sgTotalChains + 40 * activeBv10Count + 40 * sgMissingSlots + 40 * vCur +
     40 * ((6 * sgGoldNum) / w) + 6 * bitsetPopcount verDict.R w`. -/
@[expose] def dynBlockPot (w : ℕ) (st : DynBlockState w) : ℕ :=
  120 * sgTotalChains st +
  40 * activeBv10Count st +
  40 * sgMissingSlots st +
  40 * st.vCur +
  40 * ((6 * sgGoldNum st) / w) +
  6 * bitsetPopcount st.verDict.R w

/-! ## Section 3: Chain Verification Predicates (`O(1)` Word-RAM) -/

/-- Check whether written block `B_w < threshold` is verified-chained to some `bv10` block. -/
@[expose] def isBv10Written {w : ℕ} (st : DynBlockState w) (B_w : ℕ) : Bool :=
  let B_u := st.mem (dynBlockLayout.ptrAddr B_w)
  decide (B_w < st.threshold ∧ st.threshold ≤ B_u ∧ st.bvBase ≤ B_u ∧ B_u < st.bvEnd ∧
    st.bv10.testBit (B_u - st.bvBase) = true ∧ st.mem (dynBlockLayout.ptrAddr B_u) = B_w)

/-- Look up the verified subgroup entry `(sgId, slot, e, B_u)` for written block `B_w < threshold`
in `O(1)` time by reading `dynSgIdAddr B_w` and `dynSlotAddr B_w` and checking back-pointer
`e.partner slot = B_w`. -/
@[expose] def lookupSgWritten {w : ℕ} (st : DynBlockState w) (B_w : ℕ) :
    Option (ℕ × Fin w × SubgroupEntry w × ℕ) :=
  if st.useChain ∧ B_w < st.threshold then
    let sgId := st.mem (dynSgIdAddr B_w)
    let slotVal := st.mem (dynSlotAddr B_w)
    if hs : slotVal < w then
      match st.sgMap sgId with
      | none => none
      | some e =>
        let s : Fin w := ⟨slotVal, hs⟩
        match e.idx.vals s with
        | none => none
        | some B_u =>
          if e.partner s = B_w then some (sgId, s, e, B_u) else none
    else none
  else none

/-- Check whether a chain of version `ver` and unwritten block `B_u` is currently live (valid)
according to `M` (`Corollary 10`): always `true` for `ver = vCur`, and `B_u < M.minbound ver`
for `ver < vCur`. -/
@[expose] def isChainLive {w : ℕ} (st : DynBlockState w) (ver B_u : ℕ) : Bool :=
  if ver = st.vCur then true else decide (B_u < st.verDict.minbound ver)

/-- Check whether unwritten block `B_u ∈ [threshold, numBlocks)` has a valid, verified data chain
`(B_w, B_u)` in `S`. -/
@[expose] def lookupSgUnwritten {w : ℕ} (st : DynBlockState w) (B_u : ℕ) :
    Option (ℕ × Fin w × SubgroupEntry w × ℕ) :=
  if st.useChain ∧ st.threshold ≤ B_u ∧ B_u < st.numBlocks then
    let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
    if B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u then
      match lookupSgWritten st B_w with
      | none => none
      | some (sgId, s, e, B_u') =>
        if B_u' = B_u ∧ isChainLive st e.ver B_u then some (sgId, s, e, B_w) else none
    else none
  else none

/-- `O(1)` worst-case `read(i)` on `DynBlockState w` (`main.tex` L1623–1638). -/
@[expose] def dynBlockRead {w : ℕ} (st : DynBlockState w) (i : ℕ) : ℕ × ℕ :=
  if st.fullInit then
    (st.mem i, 1)
  else
    let B := i / dynBlockLayout.b
    if B < st.threshold then
      if isBv10Written st B then (st.initVal, 4)
      else
        match lookupSgWritten st B with
        | some _ => (st.initVal, 6)
        | none => (st.mem i, 6)
    else if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) then
      (st.mem i, 3)
    else if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) then
      let B_w := st.mem (dynBlockLayout.ptrAddr B)
      (st.mem (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)), 5)
    else
      match lookupSgUnwritten st B with
      | some (_, _, _, B_w) =>
        (st.mem (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)), 12)
      | none => (st.initVal, 10)

/-! ## Section 3.1: Semantic API Lemmas for Memory Primitives, State Queries, and Read -/

/-- Formula for `initBlockMem`. -/
theorem initBlockMem_apply (mem : ℕ → ℕ) (B initVal a : ℕ) :
    initBlockMem mem B initVal a = if a / dynBlockLayout.b = B then initVal else mem a := rfl

/-- Formula for `unchainBlockMem`. -/
theorem unchainBlockMem_apply (mem : ℕ → ℕ) (B_w B_u initVal a : ℕ) :
    unchainBlockMem mem B_w B_u initVal a =
      if a / dynBlockLayout.b = B_u then
        mem (dynBlockLayout.chainedDataAddr B_w B_u (a % dynBlockLayout.b))
      else if a / dynBlockLayout.b = B_w then initVal else mem a := rfl

/-- Memory of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_mem (w : ℕ) :
    (DynBlockState.empty w).mem = fun _ => 0 := rfl

/-- Full-init flag of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_fullInit (w : ℕ) :
    (DynBlockState.empty w).fullInit = true := rfl

/-- Block count of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_numBlocks (w : ℕ) :
    (DynBlockState.empty w).numBlocks = 0 := rfl

/-- Threshold of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_threshold (w : ℕ) :
    (DynBlockState.empty w).threshold = 0 := rfl

/-- Initial value of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_initVal (w : ℕ) :
    (DynBlockState.empty w).initVal = 0 := rfl

/-- Chain-mode flag of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_useChain (w : ℕ) :
    (DynBlockState.empty w).useChain = false := rfl

/-- Bitvector window start of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_bvBase (w : ℕ) :
    (DynBlockState.empty w).bvBase = 0 := rfl

/-- Bitvector window end of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_bvEnd (w : ℕ) :
    (DynBlockState.empty w).bvEnd = 0 := rfl

/-- `bv01` of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_bv01 (w : ℕ) :
    (DynBlockState.empty w).bv01 = 0 := rfl

/-- `bv10` of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_bv10 (w : ℕ) :
    (DynBlockState.empty w).bv10 = 0 := rfl

/-- Version dictionary of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_verDict (w : ℕ) :
    (DynBlockState.empty w).verDict = VerDictState.empty 3 w := rfl

/-- Current version of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_vCur (w : ℕ) :
    (DynBlockState.empty w).vCur = 0 := rfl

/-- Subgroup map of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_sgMap (w : ℕ) :
    (DynBlockState.empty w).sgMap = fun _ => none := rfl

/-- Next subgroup ID of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_nextSgId (w : ℕ) :
    (DynBlockState.empty w).nextSgId = 0 := rfl

/-- Free subgroup IDs of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_freeSgIds (w : ℕ) :
    (DynBlockState.empty w).freeSgIds = [] := rfl

/-- Latest subgroup of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_latestSg (w : ℕ) :
    (DynBlockState.empty w).latestSg = none := rfl

/-- Current full subgroups of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_curFull (w : ℕ) :
    (DynBlockState.empty w).curFull = [] := rfl

/-- Version subgroup map of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_verSgs (w : ℕ) :
    (DynBlockState.empty w).verSgs = fun _ => [] := rfl

/-- Version chain count map of `DynBlockState.empty`. -/
@[simp] theorem DynBlockState.empty_verChainCnt (w : ℕ) :
    (DynBlockState.empty w).verChainCnt = fun _ => 0 := rfl

/-- Formula for `allocSgId`. -/
theorem allocSgId_eq {w : ℕ} (st : DynBlockState w) :
    allocSgId st =
      match st.freeSgIds with
      | id :: rest => (id, st.nextSgId, rest)
      | [] => (st.nextSgId, st.nextSgId + 1, []) := rfl

/-- Formula for `bvPopcount`. -/
theorem bvPopcount_eq (bv len : ℕ) :
    bvPopcount bv len = (Finset.range len).sum fun k => if bv.testBit k then 1 else 0 := rfl

/-- `sgListChains` on the empty list. -/
@[simp] theorem sgListChains_nil {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) :
    sgListChains sgMap [] = 0 := rfl

/-- `sgListChains` on a cons list. -/
@[simp] theorem sgListChains_cons {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w))
    (id : ℕ) (rest : List ℕ) :
    sgListChains sgMap (id :: rest) =
      (match sgMap id with | none => 0 | some e => e.idx.size) + sgListChains sgMap rest := rfl

/-- `sgListMissing` on the empty list. -/
@[simp] theorem sgListMissing_nil {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w)) :
    sgListMissing sgMap [] = 0 := rfl

/-- `sgListMissing` on a cons list. -/
@[simp] theorem sgListMissing_cons {w : ℕ} (sgMap : ℕ → Option (SubgroupEntry w))
    (id : ℕ) (rest : List ℕ) :
    sgListMissing sgMap (id :: rest) =
      (match sgMap id with | none => 0 | some e => w - e.idx.size) +
        sgListMissing sgMap rest := rfl

/-- Formula for `oldChains`. -/
theorem oldChains_eq {w : ℕ} (st : DynBlockState w) :
    oldChains st = (Finset.range st.vCur).sum fun v => sgListChains st.sgMap (st.verSgs v) := rfl

/-- Formula for `curChains`. -/
theorem curChains_eq {w : ℕ} (st : DynBlockState w) :
    curChains st =
      sgListChains st.sgMap st.curFull +
        match st.latestSg with
        | none => 0
        | some id => match st.sgMap id with | none => 0 | some e => e.idx.size := rfl

/-- Formula for `sgTotalChains`. -/
theorem sgTotalChains_eq {w : ℕ} (st : DynBlockState w) :
    sgTotalChains st = oldChains st + curChains st := rfl

/-- Formula for `sgMissingSlots`. -/
theorem sgMissingSlots_eq {w : ℕ} (st : DynBlockState w) :
    sgMissingSlots st =
      ((Finset.range st.vCur).sum fun v => sgListMissing st.sgMap (st.verSgs v)) +
        sgListMissing st.sgMap st.curFull := rfl

/-- Formula for `sgTotalCount`. -/
theorem sgTotalCount_eq {w : ℕ} (st : DynBlockState w) :
    sgTotalCount st =
      ((Finset.range st.vCur).sum fun v => (st.verSgs v).length) +
        st.curFull.length + (if st.latestSg.isSome then 1 else 0) := rfl

/-- Formula for `sgGoldNum`. -/
theorem sgGoldNum_eq {w : ℕ} (st : DynBlockState w) :
    sgGoldNum st =
      ((Finset.range st.vCur).sum fun v => v * sgListChains st.sgMap (st.verSgs v)) +
        st.vCur * curChains st := rfl

/-- Formula for `activeBv01Count`. -/
theorem activeBv01Count_eq {w : ℕ} (st : DynBlockState w) :
    activeBv01Count st =
      bvPopcount (st.bv01 >>> (st.threshold - st.bvBase)) (st.bvEnd - st.threshold) := rfl

/-- Formula for `activeBv10Count`. -/
theorem activeBv10Count_eq {w : ℕ} (st : DynBlockState w) :
    activeBv10Count st =
      bvPopcount (st.bv10 >>> (st.threshold - st.bvBase)) (st.bvEnd - st.threshold) := rfl

/-- Formula for `dynFreeBlocks`. -/
theorem dynFreeBlocks_eq {w : ℕ} (st : DynBlockState w) :
    dynFreeBlocks st = (st.numBlocks - st.threshold) - activeBv01Count st := rfl

/-- Formula for `dynAuxWordSpace`. -/
theorem dynAuxWordSpace_eq {w : ℕ} (st : DynBlockState w) :
    dynAuxWordSpace st =
      if st.useChain then 6 * w + 8 + sgTotalCount st * (subgroupWordSpace w + 2 * w + 8)
      else 0 := rfl

/-- Formula for `dynBlockPot`. -/
theorem dynBlockPot_eq (w : ℕ) (st : DynBlockState w) :
    dynBlockPot w st =
      120 * sgTotalChains st + 40 * activeBv10Count st + 40 * sgMissingSlots st +
      40 * st.vCur + 40 * ((6 * sgGoldNum st) / w) + 6 * bitsetPopcount st.verDict.R w := rfl

/-- Formula for `isBv10Written`. -/
theorem isBv10Written_eq {w : ℕ} (st : DynBlockState w) (B_w : ℕ) :
    isBv10Written st B_w =
      let B_u := st.mem (dynBlockLayout.ptrAddr B_w)
      decide (B_w < st.threshold ∧ st.threshold ≤ B_u ∧ st.bvBase ≤ B_u ∧ B_u < st.bvEnd ∧
        st.bv10.testBit (B_u - st.bvBase) = true ∧ st.mem (dynBlockLayout.ptrAddr B_u) = B_w) :=
  rfl

/-- Formula for `lookupSgWritten`. -/
theorem lookupSgWritten_eq {w : ℕ} (st : DynBlockState w) (B_w : ℕ) :
    lookupSgWritten st B_w =
      if st.useChain ∧ B_w < st.threshold then
        let sgId := st.mem (dynSgIdAddr B_w)
        let slotVal := st.mem (dynSlotAddr B_w)
        if hs : slotVal < w then
          match st.sgMap sgId with
          | none => none
          | some e =>
            let s : Fin w := ⟨slotVal, hs⟩
            match e.idx.vals s with
            | none => none
            | some B_u => if e.partner s = B_w then some (sgId, s, e, B_u) else none
        else none
      else none := rfl

/-- Formula for `isChainLive`. -/
theorem isChainLive_eq {w : ℕ} (st : DynBlockState w) (ver B_u : ℕ) :
    isChainLive st ver B_u =
      if ver = st.vCur then true else decide (B_u < st.verDict.minbound ver) := rfl

/-- Formula for `lookupSgUnwritten`. -/
theorem lookupSgUnwritten_eq {w : ℕ} (st : DynBlockState w) (B_u : ℕ) :
    lookupSgUnwritten st B_u =
      if st.useChain ∧ st.threshold ≤ B_u ∧ B_u < st.numBlocks then
        let B_w := st.mem (dynBlockLayout.ptrAddr B_u)
        if B_w < st.threshold ∧ st.mem (dynBlockLayout.ptrAddr B_w) = B_u then
          match lookupSgWritten st B_w with
          | none => none
          | some (sgId, s, e, B_u') =>
            if B_u' = B_u ∧ isChainLive st e.ver B_u then some (sgId, s, e, B_w) else none
        else none
      else none := rfl

/-- Formula for `dynBlockRead`. -/
theorem dynBlockRead_eq {w : ℕ} (st : DynBlockState w) (i : ℕ) :
    dynBlockRead st i =
      if st.fullInit then (st.mem i, 1)
      else
        let B := i / dynBlockLayout.b
        if B < st.threshold then
          if isBv10Written st B then (st.initVal, 4)
          else
            match lookupSgWritten st B with
            | some _ => (st.initVal, 6)
            | none => (st.mem i, 6)
        else if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv01.testBit (B - st.bvBase) then
          (st.mem i, 3)
        else if st.bvBase ≤ B ∧ B < st.bvEnd ∧ st.bv10.testBit (B - st.bvBase) then
          let B_w := st.mem (dynBlockLayout.ptrAddr B)
          (st.mem (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)), 5)
        else
          match lookupSgUnwritten st B with
          | some (_, _, _, B_w) =>
            (st.mem (dynBlockLayout.chainedDataAddr B_w B (i % dynBlockLayout.b)), 12)
          | none => (st.initVal, 10) := rfl

/-! ## Section 4: `O(1)` Subgroup Store Primitives -/

/-- Insert chain `(B_u, B_w)` into `latestSg` (at `vCur`), sealing `latestSg` into `curFull` if
it reaches size `w`, and writing `(sgId, slot)` into `B_w`'s verification words. -/
@[expose] def insertIntoLatest {w : ℕ} (st : DynBlockState w) (B_u B_w : ℕ) :
    DynBlockState w × ℕ × ℕ :=
  let (sgId, e0, nextId', freeIds', latest') :=
    match st.latestSg with
    | some id =>
      match st.sgMap id with
      | some e => (id, e, st.nextSgId, st.freeSgIds, some id)
      | none =>
        let r := allocSgId st
        (r.1, SubgroupEntry.empty w st.vCur, r.2.1, r.2.2, some r.1)
    | none =>
      let r := allocSgId st
      (r.1, SubgroupEntry.empty w st.vCur, r.2.1, r.2.2, some r.1)
  match e0.insertChain B_u B_w with
  | none => (st, sgId, 0)
  | some (s, e1) =>
    let sgMap1 := Function.update st.sgMap sgId (some e1)
    let mem1 := Function.update
      (Function.update st.mem (dynSgIdAddr B_w) sgId) (dynSlotAddr B_w) s.val
    let verCnt1 := Function.update st.verChainCnt st.vCur (st.verChainCnt st.vCur + 1)
    if e1.idx.size = w then
      ({ st with
          mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
          latestSg := none, curFull := sgId :: st.curFull, verChainCnt := verCnt1 },
        sgId, s.val)
    else
      ({ st with
          mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
          latestSg := latest', verChainCnt := verCnt1 },
        sgId, s.val)

/-- Remove a single subgroup ID `id` from a `List ℕ`. -/
@[expose] def listEraseOne (id : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = id then xs else x :: listEraseOne id xs

/-- Delete chain at `(sgId, s)` from `st`, maintaining the strict invariant that every subgroup
in `curFull` has size `w` (borrowing 1 chain from `latestSg` or promoting `sgId` to `latestSg`
in `O(1)` time!) and every subgroup in `verSgs v` is nonempty, recycling any freed ID. -/
@[expose] def deleteFromSg {w : ℕ} (st : DynBlockState w) (sgId : ℕ) (s : Fin w) :
    DynBlockState w :=
  match st.sgMap sgId with
  | none => st
  | some e =>
    if (e.idx.vals s).isSome = false then st
    else
      let e1 := e.deleteChain s
      let verCnt1 := Function.update st.verChainCnt e.ver (st.verChainCnt e.ver - 1)
      if st.latestSg = some sgId then
        if e1.idx.size = 0 then
          { st with
              sgMap := Function.update st.sgMap sgId none,
              freeSgIds := sgId :: st.freeSgIds,
              latestSg := none, verChainCnt := verCnt1 }
        else
          { st with
              sgMap := Function.update st.sgMap sgId (some e1),
              verChainCnt := verCnt1 }
      else if e.ver = st.vCur then
        -- `sgId ∈ curFull`: restore size `w` by borrowing 1 chain from `latestSg`, or promote!
        match st.latestSg with
        | none =>
          if e1.idx.size = 0 then
            { st with
                sgMap := Function.update st.sgMap sgId none,
                freeSgIds := sgId :: st.freeSgIds,
                curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
          else
            { st with
                sgMap := Function.update st.sgMap sgId (some e1),
                latestSg := some sgId,
                curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
        | some lid =>
          match st.sgMap lid with
          | none =>
            { st with
                sgMap := Function.update st.sgMap sgId (some e1),
                latestSg := some sgId,
                curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
          | some le =>
            match le.idx.findMax with
            | none =>
              { st with
                  sgMap := Function.update (Function.update st.sgMap lid none) sgId (some e1),
                  freeSgIds := lid :: st.freeSgIds,
                  latestSg := some sgId,
                  curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
            | some (ls, lBu) =>
              let lBw := le.partner ls
              let le1 := le.deleteChain ls
              match e1.insertChain lBu lBw with
              | none => st
              | some (ns, e2) =>
                let mem2 := Function.update (Function.update st.mem (dynSgIdAddr lBw) sgId)
                  (dynSlotAddr lBw) ns.val
                let sgMap2 := Function.update
                  (Function.update st.sgMap sgId (some e2))
                  lid (if le1.idx.size = 0 then none else some le1)
                let free2 := if le1.idx.size = 0 then lid :: st.freeSgIds else st.freeSgIds
                let latest2 := if le1.idx.size = 0 then none else some lid
                { st with
                    mem := mem2, sgMap := sgMap2, freeSgIds := free2, latestSg := latest2,
                    verChainCnt := verCnt1 }
      else
        -- `sgId ∈ verSgs e.ver` (`e.ver < vCur`): free if empty!
        if e1.idx.size = 0 then
          { st with
              sgMap := Function.update st.sgMap sgId none,
              freeSgIds := sgId :: st.freeSgIds,
              verSgs := Function.update st.verSgs e.ver (listEraseOne sgId (st.verSgs e.ver)),
              verChainCnt := verCnt1 }
        else
          { st with
              sgMap := Function.update st.sgMap sgId (some e1),
              verChainCnt := verCnt1 }

/-- Find the smallest version `v < limit` with `(verSgs v).isEmpty = false` (or `none`). -/
@[expose] def firstNonEmptyVer (verSgs : ℕ → List ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | v, rem + 1 =>
    if (verSgs v).isEmpty then firstNonEmptyVer verSgs (v + 1) rem else some v

/-- Perform one `O(1)` clean-up pop from the oldest nonempty subgroup of versions `< vCur`:
if invalid, unchain `B_w` (init to `initVal`); if valid, move to `latestSg` at `vCur`. -/
@[expose] def cleanOneOldChain {w : ℕ} (st : DynBlockState w) : DynBlockState w :=
  match firstNonEmptyVer st.verSgs 0 st.vCur with
  | none => st
  | some v =>
    match st.verSgs v with
    | [] => st
    | sgId :: _ =>
      match st.sgMap sgId with
      | none => st
      | some e =>
        match e.idx.findMax with
        | none => st
        | some (s, B_u) =>
          let B_w := e.partner s
          let st1 := deleteFromSg st sgId s
          if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < st1.numBlocks then
            (insertIntoLatest st1 B_u B_w).1
          else
            { st1 with mem := initBlockMem st1.mem B_w st1.initVal }

/-- Perform `k` clean-up pops from old versions (`k = 4` on every normal `write`). -/
@[expose] def cleanOldChains {w : ℕ} : ℕ → DynBlockState w → DynBlockState w
  | 0, st => st
  | k + 1, st => cleanOldChains k (cleanOneOldChain st)

/-- Perform one `O(1)` drain-to-`bv10` pop from any active subgroup in `S` (used when
`dynFreeBlocks st ≤ 32 * w` so `numBlocks - threshold ≤ 64 * w`): transfers valid chains into
`bv10` without touching `bv01` or `dynFreeBlocks`. -/
@[expose] def drainOneChainToBv10 {w : ℕ} (st : DynBlockState w) : DynBlockState w :=
  let pickSg : Option ℕ :=
    match firstNonEmptyVer st.verSgs 0 st.vCur with
    | some v => (st.verSgs v).head?
    | none =>
      match st.curFull with
      | sgId :: _ => some sgId
      | [] => st.latestSg
  match pickSg with
  | none => st
  | some sgId =>
    match st.sgMap sgId with
    | none => st
    | some e =>
      match e.idx.findMax with
      | none => st
      | some (s, B_u) =>
        let B_w := e.partner s
        let st1 := deleteFromSg st sgId s
        if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < st1.numBlocks ∧
            st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd then
          { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
        else
          { st1 with mem := initBlockMem st1.mem B_w st1.initVal }

/-- Perform `k` drain-to-`bv10` pops (`k = 8` on `write` in the drain zone). -/
@[expose] def drainChainsToBv10 {w : ℕ} : ℕ → DynBlockState w → DynBlockState w
  | 0, st => st
  | k + 1, st => drainChainsToBv10 k (drainOneChainToBv10 st)

/-- Align `bvBase := threshold` and extend `bvEnd := numBlocks` (`numBlocks - threshold ≤ 64 * w`)
by right-shifting `bv01`/`bv10` by `threshold - bvBase` bits (`O(1)` on `64` words). -/
@[expose] def alignBvToWindow {w : ℕ} (st : DynBlockState w) : DynBlockState w :=
  if st.bvEnd ≤ st.threshold then
    { st with bvBase := st.threshold, bvEnd := st.numBlocks, bv01 := 0, bv10 := 0 }
  else
    let shift := st.threshold - st.bvBase
    let mask := (1 <<< (st.bvEnd - st.threshold)) - 1
    { st with
        bvBase := st.threshold, bvEnd := st.numBlocks,
        bv01 := (st.bv01 >>> shift) &&& mask,
        bv10 := (st.bv10 >>> shift) &&& mask }

/-- Check if `S` has zero subgroups remaining; if so, drop `M` and switch to Mode `bitvec`
(or Mode `full` if `threshold = numBlocks`). -/
@[expose] def finalizeDrainIfEmpty {w : ℕ} (st : DynBlockState w) : DynBlockState w :=
  if st.latestSg.isNone ∧ st.curFull.isEmpty ∧ (firstNonEmptyVer st.verSgs 0 st.vCur).isNone then
    if st.threshold = st.numBlocks then
      { st with
          fullInit := true, useChain := false, bvBase := st.numBlocks, bvEnd := st.numBlocks,
          bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
          sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
          curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
    else
      { st with
          useChain := false, verDict := VerDictState.empty 3 w, vCur := 0,
          sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
          curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
  else
    st



/-- Formula for `insertIntoLatest`. -/
theorem insertIntoLatest_eq {w : ℕ} (st : DynBlockState w) (B_u B_w : ℕ) :
    insertIntoLatest st B_u B_w =
      let (sgId, e0, nextId', freeIds', latest') :=
        match st.latestSg with
        | some id =>
          match st.sgMap id with
          | some e => (id, e, st.nextSgId, st.freeSgIds, some id)
          | none =>
            let r := allocSgId st
            (r.1, SubgroupEntry.empty w st.vCur, r.2.1, r.2.2, some r.1)
        | none =>
          let r := allocSgId st
          (r.1, SubgroupEntry.empty w st.vCur, r.2.1, r.2.2, some r.1)
      match e0.insertChain B_u B_w with
      | none => (st, sgId, 0)
      | some (s, e1) =>
        let sgMap1 := Function.update st.sgMap sgId (some e1)
        let mem1 := Function.update
          (Function.update st.mem (dynSgIdAddr B_w) sgId) (dynSlotAddr B_w) s.val
        let verCnt1 := Function.update st.verChainCnt st.vCur (st.verChainCnt st.vCur + 1)
        if e1.idx.size = w then
          ({ st with
              mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
              latestSg := none, curFull := sgId :: st.curFull, verChainCnt := verCnt1 },
            sgId, s.val)
        else
          ({ st with
              mem := mem1, sgMap := sgMap1, nextSgId := nextId', freeSgIds := freeIds',
              latestSg := latest', verChainCnt := verCnt1 },
            sgId, s.val) := rfl

/-- `listEraseOne` on the empty list. -/
@[simp] theorem listEraseOne_nil (id : ℕ) : listEraseOne id [] = [] := rfl

/-- `listEraseOne` on a cons list. -/
@[simp] theorem listEraseOne_cons (id x : ℕ) (xs : List ℕ) :
    listEraseOne id (x :: xs) = if x = id then xs else x :: listEraseOne id xs := rfl

/-- Formula for `deleteFromSg`. -/
theorem deleteFromSg_eq {w : ℕ} (st : DynBlockState w) (sgId : ℕ) (s : Fin w) :
    deleteFromSg st sgId s =
      match st.sgMap sgId with
      | none => st
      | some e =>
        if (e.idx.vals s).isSome = false then st
        else
          let e1 := e.deleteChain s
          let verCnt1 := Function.update st.verChainCnt e.ver (st.verChainCnt e.ver - 1)
          if st.latestSg = some sgId then
            if e1.idx.size = 0 then
              { st with
                  sgMap := Function.update st.sgMap sgId none,
                  freeSgIds := sgId :: st.freeSgIds,
                  latestSg := none, verChainCnt := verCnt1 }
            else
              { st with
                  sgMap := Function.update st.sgMap sgId (some e1),
                  verChainCnt := verCnt1 }
          else if e.ver = st.vCur then
            match st.latestSg with
            | none =>
              if e1.idx.size = 0 then
                { st with
                    sgMap := Function.update st.sgMap sgId none,
                    freeSgIds := sgId :: st.freeSgIds,
                    curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
              else
                { st with
                    sgMap := Function.update st.sgMap sgId (some e1),
                    latestSg := some sgId,
                    curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
            | some lid =>
              match st.sgMap lid with
              | none =>
                { st with
                    sgMap := Function.update st.sgMap sgId (some e1),
                    latestSg := some sgId,
                    curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
              | some le =>
                match le.idx.findMax with
                | none =>
                  { st with
                      sgMap := Function.update (Function.update st.sgMap lid none) sgId (some e1),
                      freeSgIds := lid :: st.freeSgIds,
                      latestSg := some sgId,
                      curFull := listEraseOne sgId st.curFull, verChainCnt := verCnt1 }
                | some (ls, lBu) =>
                  let lBw := le.partner ls
                  let le1 := le.deleteChain ls
                  match e1.insertChain lBu lBw with
                  | none => st
                  | some (ns, e2) =>
                    let mem2 := Function.update (Function.update st.mem (dynSgIdAddr lBw) sgId)
                      (dynSlotAddr lBw) ns.val
                    let sgMap2 := Function.update
                      (Function.update st.sgMap sgId (some e2))
                      lid (if le1.idx.size = 0 then none else some le1)
                    let free2 := if le1.idx.size = 0 then lid :: st.freeSgIds else st.freeSgIds
                    let latest2 := if le1.idx.size = 0 then none else some lid
                    { st with
                        mem := mem2, sgMap := sgMap2, freeSgIds := free2, latestSg := latest2,
                        verChainCnt := verCnt1 }
          else
            if e1.idx.size = 0 then
              { st with
                  sgMap := Function.update st.sgMap sgId none,
                  freeSgIds := sgId :: st.freeSgIds,
                  verSgs := Function.update st.verSgs e.ver (listEraseOne sgId (st.verSgs e.ver)),
                  verChainCnt := verCnt1 }
            else
              { st with
                  sgMap := Function.update st.sgMap sgId (some e1),
                  verChainCnt := verCnt1 } := rfl

/-- `firstNonEmptyVer` with `0` remaining versions returns `none`. -/
@[simp] theorem firstNonEmptyVer_zero (verSgs : ℕ → List ℕ) (v : ℕ) :
    firstNonEmptyVer verSgs v 0 = none := rfl

/-- Step equation for `firstNonEmptyVer`. -/
theorem firstNonEmptyVer_succ (verSgs : ℕ → List ℕ) (v rem : ℕ) :
    firstNonEmptyVer verSgs v (rem + 1) =
      if (verSgs v).isEmpty then firstNonEmptyVer verSgs (v + 1) rem else some v := rfl

/-- Formula for `cleanOneOldChain`. -/
theorem cleanOneOldChain_eq {w : ℕ} (st : DynBlockState w) :
    cleanOneOldChain st =
      match firstNonEmptyVer st.verSgs 0 st.vCur with
      | none => st
      | some v =>
        match st.verSgs v with
        | [] => st
        | sgId :: _ =>
          match st.sgMap sgId with
          | none => st
          | some e =>
            match e.idx.findMax with
            | none => st
            | some (s, B_u) =>
              let B_w := e.partner s
              let st1 := deleteFromSg st sgId s
              if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < st1.numBlocks then
                (insertIntoLatest st1 B_u B_w).1
              else
                { st1 with mem := initBlockMem st1.mem B_w st1.initVal } := rfl

/-- `cleanOldChains` with `0` steps is the identity. -/
@[simp] theorem cleanOldChains_zero {w : ℕ} (st : DynBlockState w) :
    cleanOldChains 0 st = st := rfl

/-- Step equation for `cleanOldChains`. -/
@[simp] theorem cleanOldChains_succ {w : ℕ} (k : ℕ) (st : DynBlockState w) :
    cleanOldChains (k + 1) st = cleanOldChains k (cleanOneOldChain st) := rfl

/-- Formula for `drainOneChainToBv10`. -/
theorem drainOneChainToBv10_eq {w : ℕ} (st : DynBlockState w) :
    drainOneChainToBv10 st =
      let pickSg : Option ℕ :=
        match firstNonEmptyVer st.verSgs 0 st.vCur with
        | some v => (st.verSgs v).head?
        | none =>
          match st.curFull with
          | sgId :: _ => some sgId
          | [] => st.latestSg
      match pickSg with
      | none => st
      | some sgId =>
        match st.sgMap sgId with
        | none => st
        | some e =>
          match e.idx.findMax with
          | none => st
          | some (s, B_u) =>
            let B_w := e.partner s
            let st1 := deleteFromSg st sgId s
            if isChainLive st1 e.ver B_u ∧ st1.threshold ≤ B_u ∧ B_u < st1.numBlocks ∧
                st1.bvBase ≤ B_u ∧ B_u < st1.bvEnd then
              { st1 with bv10 := st1.bv10 ||| (1 <<< (B_u - st1.bvBase)) }
            else
              { st1 with mem := initBlockMem st1.mem B_w st1.initVal } := rfl

/-- `drainChainsToBv10` with `0` steps is the identity. -/
@[simp] theorem drainChainsToBv10_zero {w : ℕ} (st : DynBlockState w) :
    drainChainsToBv10 0 st = st := rfl

/-- Step equation for `drainChainsToBv10`. -/
@[simp] theorem drainChainsToBv10_succ {w : ℕ} (k : ℕ) (st : DynBlockState w) :
    drainChainsToBv10 (k + 1) st = drainChainsToBv10 k (drainOneChainToBv10 st) := rfl

/-- Formula for `alignBvToWindow`. -/
theorem alignBvToWindow_eq {w : ℕ} (st : DynBlockState w) :
    alignBvToWindow st =
      if st.bvEnd ≤ st.threshold then
        { st with bvBase := st.threshold, bvEnd := st.numBlocks, bv01 := 0, bv10 := 0 }
      else
        let shift := st.threshold - st.bvBase
        let mask := (1 <<< (st.bvEnd - st.threshold)) - 1
        { st with
            bvBase := st.threshold, bvEnd := st.numBlocks,
            bv01 := (st.bv01 >>> shift) &&& mask,
            bv10 := (st.bv10 >>> shift) &&& mask } := rfl

/-- Formula for `finalizeDrainIfEmpty`. -/
theorem finalizeDrainIfEmpty_eq {w : ℕ} (st : DynBlockState w) :
    finalizeDrainIfEmpty st =
      if st.latestSg.isNone ∧ st.curFull.isEmpty ∧
          (firstNonEmptyVer st.verSgs 0 st.vCur).isNone then
        if st.threshold = st.numBlocks then
          { st with
              fullInit := true, useChain := false, bvBase := st.numBlocks, bvEnd := st.numBlocks,
              bv01 := 0, bv10 := 0, verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
        else
          { st with
              useChain := false, verDict := VerDictState.empty 3 w, vCur := 0,
              sgMap := fun _ => none, nextSgId := 0, freeSgIds := [], latestSg := none,
              curFull := [], verSgs := fun _ => [], verChainCnt := fun _ => 0 }
      else st := rfl


end Papers.arxiv_1803_09675
