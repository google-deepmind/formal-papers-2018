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

public import Papers.arxiv_1803_09675.InitializableArray
import Mathlib.Tactic.Linarith

/-!
# Extra Space inside Unwritten Blocks (Theorem 2, §3.1, Lemmas 4, 5, 7, and Corollary 8)

This module formalizes Section 3 (`sec:extra-space`, Theorem 2 `\label{lem:place-in-array}` and
Section 3.1 space adequacy) and Section 4.1 (`sec:extra-ds`, Lemma 4 `\label{lem:static-array}`,
Lemma 5 `\label{lem:dyn-list}`, Lemma 7 `\label{lem:several-data-structures}`, and Corollary 8
`\label{cor:multiSet}`) of Kammer and Sajenko (`arXiv:1803.09675`).

## Main definitions

* `revExtraAddr`, `extraRead`, `extraWrite`: Theorem 2 (`lem:place-in-array`) reverse-indexed
  extra array `E` inside the unwritten area of a block-size-`b` (`b > 2`) initializable array.
* `fwdExtraAddr`, `laneAddr`, `laneStart`, `laneEnd`: forward extra-word addressing and
  modulo-`k` interleaved parallel lanes (Lemma 7, `lem:several-data-structures`).
* `RotArrayState`, `rotSlot`, `rotShiftMem`: Lemma 4 (`lem:static-array`) cyclically rotated
  fixed-length array `F` of `ℓ` words with `O(b)` threshold-shift and `O(1)` resize-invariance.
* `DynListState`, `dynListAdd`, `dynListRemove`, `dynListAdvanceUnit`: Lemma 5 (`lem:dyn-list`)
  dynamic multiset/list `L` with `O(1)` add/remove/read and relocation notifications.
* `MultiSetState`, `msInsert`, `msUnlink`, `msIterateSet`, `msAdvance`: Corollary 8
  (`cor:multiSet`) collection of dynamic sets of `s`-word elements in two interleaved lanes.

## Main results

* `theorem2_extra_array_noninterference`, `theorem2_capacity_after_writes`,
  `theorem2_coupled_bound`: Theorem 2 (`lem:place-in-array`).
* `section31_cary_extra_space_adequate`: Section 3.1 space adequacy for `b = 3` (`c`-ary memory).
* `lemma4_static_array_read_write`, `lemma4_static_array_advance`, `lemma4_static_array_resize`:
  Lemma 4 (`lem:static-array`).
* `lemma5_dyn_list_add_remove`, `lemma5_dyn_list_advance`: Lemma 5 (`lem:dyn-list`).
* `lemma7_lanes_disjoint`, `lemma7_lane_capacity`: Lemma 7 (`lem:several-data-structures`).
* `corollary8_multiset_correct`, `corollary8_multiset_advance`: Corollary 8 (`cor:multiSet`).
* `extraBuffer_nonvacuity_witness`: concrete joint execution witness on `b = 6, N = 12`.
-/

public section

namespace Papers.arxiv_1803_09675

open Cslib.WordRAM Cslib.DataStructure

/-! ### Computable range-write helper -/

/-- Computably update `mem` at addresses `f 0, ..., f (len - 1)` with values
`g 0, ..., g (len - 1)`. -/
def writeMapped (f g : ℕ → ℕ) (mem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | k + 1 => Function.update (writeMapped f g mem k) (f k) (g k)

/-- Reading `writeMapped` at `f o` (`o < len`) returns `g o` whenever `f` is injective on
`[0, len)`. -/
theorem writeMapped_self {f g mem : ℕ → ℕ} {len o : ℕ}
    (hinj : ∀ i₁ < len, ∀ i₂ < len, f i₁ = f i₂ → i₁ = i₂) (ho : o < len) :
    writeMapped f g mem len (f o) = g o := by
  induction len with
  | zero => omega
  | succ k ih =>
    unfold writeMapped
    by_cases hok : o = k
    · subst hok; simp
    · have hne : f o ≠ f k := fun h => hok (hinj o ho k (Nat.lt_succ_self k) h)
      rw [Function.update_of_ne hne]
      exact ih (fun i₁ h₁ i₂ h₂ => hinj i₁ (Nat.lt_succ_of_lt h₁) i₂ (Nat.lt_succ_of_lt h₂))
        (by omega)

/-- `writeMapped` leaves every address outside `{f 0, ..., f (len - 1)}` untouched. -/
theorem writeMapped_outside {f g mem : ℕ → ℕ} {len a : ℕ}
    (ha : ∀ i < len, a ≠ f i) :
    writeMapped f g mem len a = mem a := by
  induction len with
  | zero => rfl
  | succ k ih =>
    unfold writeMapped
    rw [Function.update_of_ne (ha k (Nat.lt_succ_self k))]
    exact ih fun i hi => ha i (Nat.lt_succ_of_lt hi)

/-! ## Section 1: Theorem 2 (`lem:place-in-array`) — Extra Array `E` in Unwritten Blocks -/

/-- Reverse-indexed physical address of word `k` in Theorem 2's extra array `E` (`b > 2`).
Index `0` lives in block `N - 1`, so incrementing `threshold` shrinks `E` strictly from the end. -/
@[expose] def revExtraAddr (N b : ℕ) (hb : 2 < b) (k : ℕ) : ℕ :=
  (BlockLayout.extraArray b hb).unwrittenExtraAddr (N - 1 - k / (b - 2)) (k % (b - 2))

/-- Current word capacity `|U| * (b - 2)` of the extra array `E`. -/
@[expose] def extraCapacity (s : BlockChainedState) (b : ℕ) : ℕ :=
  s.unwrittenBlocks * (b - 2)

/-- Read word `k` of Theorem 2's extra array `E` (1 memory access). -/
@[expose] def extraRead (s : BlockChainedState) (b : ℕ) (hb : 2 < b) (k : ℕ) : ℕ :=
  s.mem (revExtraAddr s.numBlocks b hb k)

/-- Write `val` into word `k` of Theorem 2's extra array `E` (1 memory access). -/
@[expose] def extraWrite (s : BlockChainedState) (b : ℕ) (hb : 2 < b) (k val : ℕ) :
    BlockChainedState :=
  { s with mem := Function.update s.mem (revExtraAddr s.numBlocks b hb k) val }

/-- Distinct extra-array indices `< N * (b - 2)` map to distinct physical memory addresses. -/
theorem revExtraAddr_inj {N b : ℕ} (hb : 2 < b) {k₁ k₂ : ℕ}
    (h₁ : k₁ < N * (b - 2)) (h₂ : k₂ < N * (b - 2))
    (heq : revExtraAddr N b hb k₁ = revExtraAddr N b hb k₂) : k₁ = k₂ := by
  have hpos : 0 < b - 2 := by omega
  have hq₁ : k₁ / (b - 2) < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hq₂ : k₂ / (b - 2) < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hm₁ : k₁ % (b - 2) < b - 2 := Nat.mod_lt k₁ hpos
  have hm₂ : k₂ % (b - 2) < b - 2 := Nat.mod_lt k₂ hpos
  unfold revExtraAddr at heq; simp only [BlockLayout.unwrittenExtraAddr_eq] at heq
  have ⟨hB, ho⟩ := (BlockLayout.extraArray b hb).cell_inj
    (by change 1 + k₁ % (b - 2) < b; omega) (by change 1 + k₂ % (b - 2) < b; omega) heq
  have hq : k₁ / (b - 2) = k₂ / (b - 2) := by omega
  have hm : k₁ % (b - 2) = k₂ % (b - 2) := by omega
  rw [← Nat.div_add_mod k₁ (b - 2), ← Nat.div_add_mod k₂ (b - 2), hq, hm]

/-- Reading `extraWrite` at `k'` returns `val` if `k' = k` and the previous value otherwise. -/
theorem extraRead_extraWrite {s : BlockChainedState} {b : ℕ} (hb : 2 < b) {k k' val : ℕ}
    (hk : k < s.numBlocks * (b - 2)) (hk' : k' < s.numBlocks * (b - 2)) :
    extraRead (extraWrite s b hb k val) b hb k' =
      if k' = k then val else extraRead s b hb k' := by
  unfold extraRead extraWrite
  by_cases h : k' = k
  · subst h; simp
  · have hne : revExtraAddr s.numBlocks b hb k' ≠ revExtraAddr s.numBlocks b hb k :=
      fun heq => h (revExtraAddr_inj hb hk' hk heq)
    simp [h, Function.update_of_ne hne]

/-- **Theorem 2 (`lem:place-in-array`) — Bidirectional non-interference & end-shrinking**:
1. Writing to `D` preserves every surviving extra-array entry `E[k]` for
   `k < extraCapacity s' b` (so `E` shrinks strictly from the end without moving elements).
2. Writing to `E[k]` for `k < extraCapacity s b` leaves the logical view of `D` completely
   unchanged, preserves `s.Valid`, and preserves `s.Bounded w` when `Fits w val`. -/
theorem theorem2_extra_array_noninterference {s : BlockChainedState} (hs : s.Valid)
    {b : ℕ} (hb : 2 < b) :
    (∀ i x k, k < extraCapacity ((BlockLayout.extraArray b hb).write s i x).1 b →
      extraRead ((BlockLayout.extraArray b hb).write s i x).1 b hb k = extraRead s b hb k) ∧
    (∀ k val, k < extraCapacity s b →
      (extraWrite s b hb k val).Valid ∧
      (∀ i, (BlockLayout.extraArray b hb).view (extraWrite s b hb k val) i =
        (BlockLayout.extraArray b hb).view s i) ∧
      (∀ w, s.Bounded w → Fits w val → (extraWrite s b hb k val).Bounded w)) := by
  set L := BlockLayout.extraArray b hb
  have hpos : 0 < b - 2 := by omega
  refine ⟨fun i x k hk => ?_, fun k val hk => ?_⟩
  · have hN := L.write_numBlocks s i x
    have hval' := L.valid_write hs i x
    unfold extraCapacity at hk; rw [BlockChainedState.unwrittenBlocks_eq] at hk
    rw [hN] at hk
    set q := k / (b - 2)
    have hq : q < s.numBlocks - (L.write s i x).1.threshold :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hle := hval'.1; rw [hN] at hle
    have hBe1 : (L.write s i x).1.threshold ≤ s.numBlocks - 1 - q := by omega
    have hNb : 0 < s.numBlocks :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hq (Nat.sub_le _ _))
    have hBe2 : s.numBlocks - 1 - q < s.numBlocks :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hNb Nat.one_pos)
    unfold extraRead revExtraAddr
    rw [hN]
    exact L.write_preserves_unwrittenExtra hs
      (by change k % (b - 2) < b - 2; exact Nat.mod_lt k hpos) hBe1 hBe2
  · unfold extraCapacity at hk; rw [BlockChainedState.unwrittenBlocks_eq] at hk
    set q := k / (b - 2)
    have hq : q < s.numBlocks - s.threshold := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hle := hs.1
    have hBe1 : s.threshold ≤ s.numBlocks - 1 - q := by omega
    have hNb : 0 < s.numBlocks :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hq (Nat.sub_le _ _))
    have hBe2 : s.numBlocks - 1 - q < s.numBlocks :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hNb Nat.one_pos)
    refine ⟨hs, fun i => L.view_writeUnwrittenExtra hs
      (by change k % (b - 2) < b - 2; exact Nat.mod_lt k hpos) hBe1 hBe2 i,
      fun w ⟨hN, hinit, hmem⟩ hval => ⟨hN, hinit, fun a => ?_⟩⟩
    unfold extraWrite; dsimp only
    by_cases ha : a = revExtraAddr s.numBlocks b hb k
    · subst ha; simpa using hval
    · simpa [Function.update_of_ne ha] using hmem a

/-- Apply a list of `(index, value)` writes to `s`. -/
def applyWrites (L : BlockLayout) (s : BlockChainedState) : List (ℕ × ℕ) → BlockChainedState
  | [] => s
  | (i, x) :: ws => applyWrites L (L.write s i x).1 ws

/-- Each write advances `threshold` by at most `1`, so after `ws.length` writes starting from `s`,
`threshold' ≤ s.threshold + ws.length` and `numBlocks' = s.numBlocks`. -/
theorem applyWrites_threshold_le (L : BlockLayout) (s : BlockChainedState) (ws : List (ℕ × ℕ)) :
    (applyWrites L s ws).numBlocks = s.numBlocks ∧
    (applyWrites L s ws).threshold ≤ s.threshold + ws.length := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons p ws ih =>
    rcases p with ⟨i, x⟩
    obtain ⟨hN, ht⟩ := ih (L.write s i x).1
    have hN1 := L.write_numBlocks s i x
    have ht1 := (L.write_threshold_le s i x).2
    exact ⟨hN.trans hN1, by simp only [applyWrites, List.length_cons]; omega⟩

/-- **Theorem 2 (`lem:place-in-array`) — Capacity after `m` writes**:
Starting from `init (n / b) initv mem`, after any sequence of `m` writes to `D`, the extra array
`E` holds at least `((n / b) - m) * (b - 2)` words (equivalently `((n / b) - m) * (b - 2) * w`
bits on a `w`-bit Word RAM). -/
theorem theorem2_capacity_after_writes (n b : ℕ) (hb : 2 < b) (initv : ℕ) (mem : ℕ → ℕ)
    (ws : List (ℕ × ℕ)) :
    let L := BlockLayout.extraArray b hb
    let s₀ := (BlockChainedState.init (n / b) initv mem).1
    let s' := applyWrites L s₀ ws
    (n / b - ws.length) * (b - 2) ≤ extraCapacity s' b := by
  intro L s₀ s'
  obtain ⟨hN, ht⟩ := applyWrites_threshold_le L s₀ ws
  unfold extraCapacity; rw [BlockChainedState.unwrittenBlocks_eq]
  have hs₀N : s₀.numBlocks = n / b := rfl
  have hs₀t : s₀.threshold = 0 := rfl
  have hsub : n / b - ws.length ≤ s'.numBlocks - s'.threshold := by
    change n / b - ws.length ≤ (applyWrites L s₀ ws).numBlocks - (applyWrites L s₀ ws).threshold
    omega
  exact Nat.mul_le_mul_right (b - 2) hsub

/-- Operations of the coupled Theorem 2 `(D, E)` data structure (`n = N * b` array + extra
buffer). -/
inductive CoupledExtraOp where
  | readD (i : ℕ)
  | writeD (i x : ℕ)
  | initD (x : ℕ)
  | readE (k : ℕ)
  | writeE (k val : ℕ)
  deriving DecidableEq, Repr

/-- Result type of coupled `(D, E)` operations. -/
abbrev CoupledExtraOp.Result : CoupledExtraOp → Type
  | .readD _ => ℕ
  | .writeD _ _ => Unit
  | .initD _ => Unit
  | .readE _ => ℕ
  | .writeE _ _ => Unit

/-- Abstract state of the coupled `(D, E)` structure: `arr` of `N * b` words, current capacity
`cap`, and extra-array map `extra : ℕ → ℕ`. -/
@[ext]
structure CoupledExtraAbs (N b : ℕ) where
  /-- Logical contents of the primary `N * b`-word initializable array `D`. -/
  arr : Fin (N * b) → ℕ
  /-- Current word capacity of the extra array `E` inside the unwritten area of `D`. -/
  cap : ℕ
  /-- Logical contents of the extra array `E` at indices `< cap`. -/
  extra : ℕ → ℕ

/-- Concrete step function for Theorem 2's coupled `(D, E)` array. -/
def coupledExtraStep (N b : ℕ) (hb : 2 < b) (s : BlockChainedState) :
    (o : CoupledExtraOp) → BlockChainedState × o.Result × ℕ
  | .readD i =>
    let r := (BlockLayout.extraArray b hb).read s i
    (s, r.1, r.2)
  | .writeD i x =>
    let w := (BlockLayout.extraArray b hb).write s i x
    (w.1, (), w.2)
  | .initD x =>
    let r := BlockChainedState.init N x s.mem
    (r.1, (), r.2)
  | .readE k => (s, extraRead s b hb k, 1)
  | .writeE k val => (extraWrite s b hb k val, (), 1)

/-- Relational specification of Theorem 2's coupled `(D, E)` array (allowing `writeD` to reduce
`cap` by either `0` or `b - 2` while preserving all surviving `E[k]` for `k < cap'`). -/
@[expose] def coupledExtraSpec (N b : ℕ) : StateTransitionSpec where
  State := CoupledExtraAbs N b
  Op := CoupledExtraOp
  Result := CoupledExtraOp.Result
  valid a
    | .readD i => i < N * b
    | .writeD i _ => i < N * b
    | .initD _ => True
    | .readE k => k < a.cap
    | .writeE k _ => k < a.cap
  step a o a' res :=
    match o, res with
    | .readD i, v => a' = a ∧ ∀ hi : i < N * b, v = a.arr ⟨i, hi⟩
    | .writeD i x, () =>
      (∀ j, a'.arr j = if j.val = i then x else a.arr j) ∧
      (a.cap - (b - 2) ≤ a'.cap ∧ a'.cap ≤ a.cap) ∧
      (∀ k < a'.cap, a'.extra k = a.extra k)
    | .initD x, () =>
      (∀ j, a'.arr j = x) ∧ a'.cap = N * (b - 2)
    | .readE k, v => a' = a ∧ v = a.extra k
    | .writeE k val, () =>
      a'.arr = a.arr ∧ a'.cap = a.cap ∧
      (∀ k' < a.cap, a'.extra k' = if k' = k then val else a.extra k')

/-- Execution relation for the coupled `(D, E)` array. -/
def CoupledExtraExec (N b : ℕ) (hb : 2 < b) :
    Execution (coupledExtraSpec N b) BlockChainedState ℕ :=
  fun s o res s' cost => coupledExtraStep N b hb s o = (s', res, cost)

/-- Representation invariant for Theorem 2's coupled `(D, E)` array. -/
def CoupledExtraRep (N b : ℕ) (hb : 2 < b) (a : CoupledExtraAbs N b) (s : BlockChainedState) :
    Prop :=
  s.numBlocks = N ∧ s.Valid ∧
  (∀ j : Fin (N * b), (BlockLayout.extraArray b hb).view s j.val = a.arr j) ∧
  a.cap = extraCapacity s b ∧
  (∀ k < a.cap, extraRead s b hb k = a.extra k)

/-- `StateTransitionImpl` certifying Theorem 2 (`lem:place-in-array`). -/
def theorem2Impl (N b : ℕ) (hb : 2 < b) :
    StateTransitionImpl (coupledExtraSpec N b) (CoupledExtraExec N b hb) where
  rep := CoupledExtraRep N b hb
  total o _ _ :=
    ⟨(coupledExtraStep N b hb _ o).2.1, (coupledExtraStep N b hb _ o).1,
      (coupledExtraStep N b hb _ o).2.2, rfl⟩
  correct {a s o res s' cost} hr hv he := by
    obtain ⟨hN, hval, hview, hcap, hextra⟩ := hr
    set L := BlockLayout.extraArray b hb
    cases o with
    | readD i =>
      simp only [CoupledExtraExec, coupledExtraStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      refine ⟨a, ⟨rfl, fun hi => ?_⟩, hN, hval, hview, hcap, hextra⟩
      rw [L.read_fst_eq_view, hview ⟨i, hi⟩]
    | writeD i x =>
      cases res
      simp only [CoupledExtraExec, coupledExtraStep] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hi : i < N * b := hv
      have hN' : (L.write s i x).1.numBlocks = N := (L.write_numBlocks s i x).trans hN
      have hval' := L.valid_write hval i x
      have ⟨hu1, hu2⟩ := L.write_unwrittenBlocks_bounds hval i x
      have hni := (theorem2_extra_array_noninterference hval hb).1 i x
      let a' : CoupledExtraAbs N b :=
        ⟨fun j => if j.val = i then x else a.arr j, extraCapacity (L.write s i x).1 b,
          fun k => extraRead (L.write s i x).1 b hb k⟩
      refine ⟨a', ⟨fun _ => rfl, ?_, fun k hk => ?_⟩, hN', hval', fun j => ?_, rfl, fun _ _ => rfl⟩
      · rw [hcap]; unfold extraCapacity
        have hmul1 : (s.unwrittenBlocks - 1) * (b - 2) ≤
            (L.write s i x).1.unwrittenBlocks * (b - 2) := Nat.mul_le_mul_right _ hu1
        have hmul2 : (L.write s i x).1.unwrittenBlocks * (b - 2) ≤
            s.unwrittenBlocks * (b - 2) := Nat.mul_le_mul_right _ hu2
        rw [Nat.sub_mul, Nat.one_mul] at hmul1
        exact ⟨hmul1, hmul2⟩
      · have hk_old : k < a.cap := by
          rw [hcap]; unfold extraCapacity at hk ⊢
          exact lt_of_lt_of_le hk (Nat.mul_le_mul_right _ hu2)
        dsimp only [a']; rw [hni k hk, hextra k hk_old]
      · rw [L.view_write hval (hN.symm ▸ hi) (hN.symm ▸ j.isLt), hview j]
    | initD x =>
      cases res
      simp only [CoupledExtraExec, coupledExtraStep] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      let s1 := (BlockChainedState.init N x s.mem).1
      refine ⟨⟨fun _ => x, N * (b - 2), fun k => extraRead s1 b hb k⟩, ⟨fun _ => rfl, rfl⟩,
        rfl, BlockChainedState.valid_init N x s.mem, fun j => L.view_init N x s.mem j.isLt,
        by simp [extraCapacity],
        fun _ _ => rfl⟩
    | readE k =>
      simp only [CoupledExtraExec, coupledExtraStep] at he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      exact ⟨a, ⟨rfl, hextra k hv⟩, hN, hval, hview, hcap, hextra⟩
    | writeE k val =>
      cases res
      simp only [CoupledExtraExec, coupledExtraStep] at he
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
      have hk_cap : k < extraCapacity s b := hcap ▸ hv
      have hk_tot : k < s.numBlocks * (b - 2) := by
        unfold extraCapacity at hk_cap; rw [BlockChainedState.unwrittenBlocks_eq] at hk_cap
        exact lt_of_lt_of_le hk_cap (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have ⟨hval', hview', _⟩ := (theorem2_extra_array_noninterference hval hb).2 k val hk_cap
      let a' : CoupledExtraAbs N b :=
        ⟨a.arr, a.cap, fun k' => if k' = k then val else a.extra k'⟩
      refine ⟨a', ⟨rfl, rfl, fun _ _ => rfl⟩, hN, hval', fun j => (hview' j.val).trans (hview j),
        hcap, fun k' hk' => ?_⟩
      have hk'_tot : k' < s.numBlocks * (b - 2) := by
        rw [hcap] at hk'; unfold extraCapacity at hk'
        rw [BlockChainedState.unwrittenBlocks_eq] at hk'
        exact lt_of_lt_of_le hk' (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      rw [extraRead_extraWrite hb hk_tot hk'_tot]
      by_cases hkk' : k' = k
      · simp [a', hkk']
      · simp [a', hkk', hextra k' hk']

/-- **Theorem 2 (`lem:place-in-array`) — Worst-case `O(b)` time bound**:
Every `readD`, `writeD`, `initD`, `readE`, `writeE` takes at most `5 * b + 6` memory accesses. -/
theorem theorem2_coupled_bound (N b : ℕ) (hb : 2 < b) :
    Bound (theorem2Impl N b hb) id (fun _ _ => 5 * b + 6) := by
  intro a s o res s' cost _ _ he
  cases o with
  | readD i =>
    simp only [CoupledExtraExec, coupledExtraStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    have := (BlockLayout.extraArray b hb).read_cost_le s i; dsimp only [id]; omega
  | writeD i x =>
    simp only [CoupledExtraExec, coupledExtraStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    exact (BlockLayout.extraArray b hb).write_cost_le s i x
  | initD x =>
    simp only [CoupledExtraExec, coupledExtraStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
    dsimp only [id]; simp only [BlockChainedState.init_cost]; omega
  | readE k =>
    simp only [CoupledExtraExec, coupledExtraStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; dsimp only [id]; omega
  | writeE k val =>
    simp only [CoupledExtraExec, coupledExtraStep] at he
    obtain ⟨_, _, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj; dsimp only [id]; omega

/-! ### Section 1.1: Section 3.1 ($c$-ary Initializable Memory Space Adequacy) -/

/-- **Section 3.1 space adequacy**: with block size `b = 3` (`cU = 1` extra word per unwritten
block) and word size `w` bits, after `k` writes to the `n`-word array, Theorem 2 provides at least
`(n / 3 - k) * w` extra bits — sufficient to store an auxiliary structure of `S` bits (such as
Hagerup-Kammer's `O(n^(ε + 1/d) + log n log c)`-bit trie `D^T`) whenever
`S + k * w ≤ (n / 3) * w`. -/
theorem section31_cary_extra_space_adequate (n w S : ℕ) (initv : ℕ) (mem : ℕ → ℕ)
    (ws : List (ℕ × ℕ)) (hS : S + ws.length * w ≤ (n / 3) * w) :
    let L := BlockLayout.extraArray 3 (by decide)
    let s' := applyWrites L (BlockChainedState.init (n / 3) initv mem).1 ws
    S ≤ extraCapacity s' 3 * w := by
  intro L s'
  have hcap := theorem2_capacity_after_writes n 3 (by decide) initv mem ws
  simp only [Nat.reduceSub, Nat.mul_one] at hcap
  have hmul : (n / 3 - ws.length) * w ≤ extraCapacity s' 3 * w := Nat.mul_le_mul_right w hcap
  have hsub : (n / 3 - ws.length) * w = (n / 3) * w - ws.length * w := Nat.sub_mul _ _ _
  omega

/-! ## Section 2: Forward Extra Addressing and Lemma 7 (`lem:several-data-structures`) -/

/-- Forward-indexed physical address of extra word `slot` in `BlockLayout.extraArray b hb`.
Slot `slot` lives in block `slot / (b - 2)` at extra offset `slot % (b - 2)`. -/
@[expose] def fwdExtraAddr (b : ℕ) (hb : 2 < b) (slot : ℕ) : ℕ :=
  (BlockLayout.extraArray b hb).unwrittenExtraAddr (slot / (b - 2)) (slot % (b - 2))

/-- Distinct forward extra slots map to distinct physical addresses. -/
theorem fwdExtraAddr_inj {b : ℕ} (hb : 2 < b) {s₁ s₂ : ℕ}
    (heq : fwdExtraAddr b hb s₁ = fwdExtraAddr b hb s₂) : s₁ = s₂ := by
  have hpos : 0 < b - 2 := by omega
  have hm₁ := Nat.mod_lt s₁ hpos
  have hm₂ := Nat.mod_lt s₂ hpos
  unfold fwdExtraAddr at heq; simp only [BlockLayout.unwrittenExtraAddr_eq] at heq
  have ⟨hB, ho⟩ := (BlockLayout.extraArray b hb).cell_inj
    (by change 1 + s₁ % (b - 2) < b; omega) (by change 1 + s₂ % (b - 2) < b; omega) heq
  have hm : s₁ % (b - 2) = s₂ % (b - 2) := by omega
  rw [← Nat.div_add_mod s₁ (b - 2), ← Nat.div_add_mod s₂ (b - 2), hB, hm]

/-- Forward extra slot `slot ∈ [t * (b - 2), N * (b - 2))` lies in unwritten block `[t, N)`. -/
theorem fwdExtraSlot_block_bounds {N t b slot : ℕ} (hb : 2 < b)
    (hlo : t * (b - 2) ≤ slot) (hhi : slot < N * (b - 2)) :
    t ≤ slot / (b - 2) ∧ slot / (b - 2) < N := by
  have hpos : 0 < b - 2 := by omega
  constructor
  · exact (Nat.le_div_iff_mul_le hpos).mpr hlo
  · exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

/-- Writing to `D` preserves every forward extra slot in `[t' * (b - 2), N * (b - 2))`. -/
theorem write_preserves_fwdExtra {s : BlockChainedState} (hs : s.Valid) {b : ℕ} (hb : 2 < b)
    {i x slot : ℕ}
    (hlo : ((BlockLayout.extraArray b hb).write s i x).1.threshold * (b - 2) ≤ slot)
    (hhi : slot < s.numBlocks * (b - 2)) :
    ((BlockLayout.extraArray b hb).write s i x).1.mem (fwdExtraAddr b hb slot) =
      s.mem (fwdExtraAddr b hb slot) := by
  have ⟨h1, h2⟩ := fwdExtraSlot_block_bounds hb hlo hhi
  exact (BlockLayout.extraArray b hb).write_preserves_unwrittenExtra hs
    (by change slot % (b - 2) < b - 2; exact Nat.mod_lt slot (by omega)) h1 h2

/-- Updating a forward extra slot in `[t * (b - 2), N * (b - 2))` preserves `L.view` everywhere. -/
theorem view_update_fwdExtra {s : BlockChainedState} (hs : s.Valid) {b : ℕ} (hb : 2 < b)
    {slot val : ℕ} (hlo : s.threshold * (b - 2) ≤ slot) (hhi : slot < s.numBlocks * (b - 2))
    (k : ℕ) :
    (BlockLayout.extraArray b hb).view
        { s with mem := Function.update s.mem (fwdExtraAddr b hb slot) val } k =
      (BlockLayout.extraArray b hb).view s k := by
  have ⟨h1, h2⟩ := fwdExtraSlot_block_bounds hb hlo hhi
  exact (BlockLayout.extraArray b hb).view_writeUnwrittenExtra hs
    (by change slot % (b - 2) < b - 2; exact Nat.mod_lt slot (by omega)) h1 h2 k

/-- **Lemma 7 (`lem:several-data-structures`)**: Modulo-`k` interleaved address for virtual slot `j`
of the `r`-th data structure (`r < k`) inside the unwritten-area extra words (`b > 2`, `k > 0`). -/
@[expose] def laneAddr (b : ℕ) (hb : 2 < b) (k r j : ℕ) : ℕ :=
  fwdExtraAddr b hb (k * j + r)

/-- First active virtual slot in lane `r < k` given threshold `t`. -/
@[expose] def laneStart (t b k r : ℕ) : ℕ :=
  (t * (b - 2) + (k - 1 - r)) / k

/-- Past-the-end virtual slot in lane `r < k` given `numBlocks = N`. -/
@[expose] def laneEnd (N b k r : ℕ) : ℕ :=
  if r < N * (b - 2) then (N * (b - 2) - 1 - r) / k + 1 else 0

/-- **Lemma 7 (`lem:several-data-structures`) — Pairwise disjointness across `k` structures**:
Any two distinct `(lane, slot)` pairs with `r₁, r₂ < k` map to distinct physical addresses. -/
theorem lemma7_lanes_disjoint {b k r₁ r₂ j₁ j₂ : ℕ} (hb : 2 < b)
    (hr₁ : r₁ < k) (hr₂ : r₂ < k)
    (heq : laneAddr b hb k r₁ j₁ = laneAddr b hb k r₂ j₂) : r₁ = r₂ ∧ j₁ = j₂ := by
  have hk : 0 < k := by omega
  have hslot : k * j₁ + r₁ = k * j₂ + r₂ := fwdExtraAddr_inj hb heq
  have hq₁ : (k * j₁ + r₁) / k = j₁ := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr₁, Nat.add_zero]
  have hq₂ : (k * j₂ + r₂) / k = j₂ := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr₂, Nat.add_zero]
  have hj : j₁ = j₂ := by rw [← hq₁, hslot, hq₂]
  subst hj
  exact ⟨by omega, rfl⟩

/-- Exact characterization of active virtual slots in lane `(k, r)`. -/
theorem lane_slot_active_iff {N t b k r j : ℕ} (hr : r < k) :
    (laneStart t b k r ≤ j ∧ j < laneEnd N b k r) ↔
      (t * (b - 2) ≤ k * j + r ∧ k * j + r < N * (b - 2)) := by
  have hk : 0 < k := by omega
  have hlo : laneStart t b k r ≤ j ↔ t * (b - 2) ≤ k * j + r := by
    unfold laneStart
    constructor
    · intro h
      have hmul : k * ((t * (b - 2) + (k - 1 - r)) / k) ≤ k * j := Nat.mul_le_mul_left k h
      have hmod := Nat.mod_lt (t * (b - 2) + (k - 1 - r)) hk
      have hdiv := Nat.div_add_mod (t * (b - 2) + (k - 1 - r)) k
      omega
    · intro h
      have hlt : t * (b - 2) + (k - 1 - r) < k * (j + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  have hhi : j < laneEnd N b k r ↔ k * j + r < N * (b - 2) := by
    unfold laneEnd
    split_ifs with hrN
    · constructor
      · intro h
        have hle : j ≤ (N * (b - 2) - 1 - r) / k := by omega
        have hmul := Nat.mul_le_mul_left k hle
        have := Nat.mul_div_le (N * (b - 2) - 1 - r) k
        omega
      · intro h
        have hle : j ≤ (N * (b - 2) - 1 - r) / k :=
          (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
        omega
    · constructor
      · intro h; omega
      · intro h; omega
  exact and_congr hlo hhi

/-- **Lemma 7 (`lem:several-data-structures`) — Per-structure capacity and non-interference**:
Each of the `k` structures receives at least `|U| * (b - 2) / k` usable extra words in `[t, N)`,
and updating any active slot in lane `r` leaves `D`'s logical view and all other lanes unchanged. -/
theorem lemma7_lane_capacity {s : BlockChainedState} (hs : s.Valid) {b k r : ℕ}
    (hb : 2 < b) (hr : r < k) :
    ((s.unwrittenBlocks * (b - 2)) / k ≤ laneEnd s.numBlocks b k r - laneStart s.threshold b k r) ∧
    (∀ j val, laneStart s.threshold b k r ≤ j → j < laneEnd s.numBlocks b k r →
      (∀ i, (BlockLayout.extraArray b hb).view
          { s with mem := Function.update s.mem (laneAddr b hb k r j) val } i =
        (BlockLayout.extraArray b hb).view s i) ∧
      (∀ r' j', r' < k → r' ≠ r →
        Function.update s.mem (laneAddr b hb k r j) val (laneAddr b hb k r' j') =
          s.mem (laneAddr b hb k r' j'))) := by
  have hk : 0 < k := by omega
  have hle := hs.1
  constructor
  · set q := (s.unwrittenBlocks * (b - 2)) / k
    by_cases hq0 : q = 0
    · omega
    · have hact : laneStart s.threshold b k r + (q - 1) < laneEnd s.numBlocks b k r := by
        have h2 := (lane_slot_active_iff (N := s.numBlocks) (t := s.threshold) (b := b)
          (k := k) (r := r) (j := laneStart s.threshold b k r + (q - 1)) hr).mpr
        apply (h2 ⟨?_, ?_⟩).2
        · have hmod := Nat.mod_lt (s.threshold * (b - 2) + (k - 1 - r)) hk
          have hdiv := Nat.div_add_mod (s.threshold * (b - 2) + (k - 1 - r)) k
          unfold laneStart
          rw [Nat.mul_add]
          omega
        · unfold laneStart
          have h1 := Nat.mul_div_le (s.threshold * (b - 2) + (k - 1 - r)) k
          have h2' : k * q ≤ s.unwrittenBlocks * (b - 2) :=
            Nat.mul_div_le (s.unwrittenBlocks * (b - 2)) k
          have hsub : s.unwrittenBlocks * (b - 2) =
              s.numBlocks * (b - 2) - s.threshold * (b - 2) := by
            rw [BlockChainedState.unwrittenBlocks_eq, Nat.sub_mul]
          rw [hsub] at h2'
          have htm : s.threshold * (b - 2) ≤ s.numBlocks * (b - 2) := Nat.mul_le_mul_right _ hle
          have hkq : k ≤ k * q := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hq0)
          have hsubq : k * (q - 1) = k * q - k := by rw [Nat.mul_sub, Nat.mul_one]
          rw [Nat.mul_add, hsubq]
          omega
      omega
  · intro j val hlo hhi
    have ⟨hs1, hs2⟩ := (lane_slot_active_iff hr).mp ⟨hlo, hhi⟩
    refine ⟨fun i => view_update_fwdExtra hs hb hs1 hs2 i, fun r' j' hr' hne => ?_⟩
    exact Function.update_of_ne (fun h => hne (lemma7_lanes_disjoint hb hr' hr h).1) _ _

/-- Threshold step bound for a lane: incrementing `t → t + 1` advances `laneStart` by at most
`b - 2` slots. -/
theorem laneStart_succ_le (t b k r : ℕ) (hr : r < k) :
    laneStart t b k r ≤ laneStart (t + 1) b k r ∧
    laneStart (t + 1) b k r ≤ laneStart t b k r + (b - 2) := by
  have hk : 0 < k := by omega
  unfold laneStart
  constructor
  · exact Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
  · have hmul : (t + 1) * (b - 2) + (k - 1 - r) ≤
        (t * (b - 2) + (k - 1 - r)) + (b - 2) * k := by
      rw [Nat.add_mul, Nat.one_mul]
      have : b - 2 ≤ (b - 2) * k := Nat.le_mul_of_pos_right _ hk
      omega
    calc ((t + 1) * (b - 2) + (k - 1 - r)) / k
        ≤ ((t * (b - 2) + (k - 1 - r)) + (b - 2) * k) / k := Nat.div_le_div_right hmul
      _ = (t * (b - 2) + (k - 1 - r)) / k + (b - 2) := by
          rw [Nat.add_mul_div_right _ _ hk]

/-! ## Section 3: Lemma 4 (`lem:static-array`) — Fixed-Length Array `F` with Cyclic Rotation -/

/-- Cyclically rotated forward slot index for logical entry `i < ℓ` inside `[base, base + ℓ)`.
Satisfies `(rotSlot base ℓ i) % ℓ = i`, so advancing `base` by `Δ` preserves the residue of every
un-evicted slot in `[base + Δ, base + ℓ)`. -/
@[expose] def rotSlot (base ℓ i : ℕ) : ℕ :=
  base + (i + ℓ - base % ℓ) % ℓ

/-- Range and modular identity of `rotSlot`. -/
theorem rotSlot_spec {base ℓ i : ℕ} (hi : i < ℓ) :
    base ≤ rotSlot base ℓ i ∧ rotSlot base ℓ i < base + ℓ ∧
    rotSlot base ℓ i % ℓ = i := by
  have hℓ : 0 < ℓ := by omega
  have hbm : base % ℓ < ℓ := Nat.mod_lt base hℓ
  have hmod : (i + ℓ - base % ℓ) % ℓ < ℓ := Nat.mod_lt _ hℓ
  unfold rotSlot
  refine ⟨Nat.le_add_right _ _, by omega, ?_⟩
  have hsum : base % ℓ + (i + ℓ - base % ℓ) = i + ℓ := by omega
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Distinct logical indices `i₁, i₂ < ℓ` map to distinct `rotSlot`s. -/
theorem rotSlot_inj {base ℓ i₁ i₂ : ℕ} (h₁ : i₁ < ℓ) (h₂ : i₂ < ℓ)
    (heq : rotSlot base ℓ i₁ = rotSlot base ℓ i₂) : i₁ = i₂ := by
  have m₁ := (rotSlot_spec (base := base) h₁).2.2
  have m₂ := (rotSlot_spec (base := base) h₂).2.2
  rw [← m₁, heq, m₂]

private theorem eq_of_mem_interval_mod_eq {base ℓ x y : ℕ}
    (hx1 : base ≤ x) (hx2 : x < base + ℓ) (hy1 : base ≤ y) (hy2 : y < base + ℓ)
    (hmod : x % ℓ = y % ℓ) : x = y := by
  have hd1 := Nat.div_add_mod x ℓ
  have hd2 := Nat.div_add_mod y ℓ
  have hdiv : x / ℓ = y / ℓ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hm := Nat.mul_le_mul_left ℓ h; rw [Nat.mul_succ] at hm; omega
    · have hm := Nat.mul_le_mul_left ℓ h; rw [Nat.mul_succ] at hm; omega
  rw [← hd1, ← hd2, hdiv, hmod]

/-- Concrete state of Lemma 4's fixed-length array `F` of `ℓ` words stored inside a virtual
forward extra buffer mapped by `addrFn : ℕ → ℕ`. -/
@[ext]
structure RotArrayState where
  /-- Current start slot `base` (e.g. `t * (b - 2)` or `laneStart t b k r`). -/
  base : ℕ
  /-- Fixed length `ℓ` of `F`. -/
  len : ℕ
  /-- Whether `F` is still alive (`len` fits in the available extra slots). -/
  alive : Bool

/-- Read entry `i < r.len` of `F` in `O(1)` (1 memory access). -/
@[expose] def rotRead (addrFn : ℕ → ℕ) (r : RotArrayState) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  mem (addrFn (rotSlot r.base r.len i))

/-- Write `val` to entry `i < r.len` of `F` in `O(1)` (1 memory access). -/
@[expose] def rotWrite (addrFn : ℕ → ℕ) (r : RotArrayState) (mem : ℕ → ℕ) (i val : ℕ) :
    ℕ → ℕ :=
  Function.update mem (addrFn (rotSlot r.base r.len i)) val

/-- Computably advance `base` by `Δ` slots (`base' = base + Δ`), copying at most `min Δ ℓ` words
into disjoint destination slots in `[base + Δ, base + Δ + ℓ)`. -/
def rotShiftMem (addrFn : ℕ → ℕ) (base ℓ Δ : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  if Δ ≤ ℓ then
    writeMapped (fun j => addrFn (base + ℓ + j)) (fun j => mem (addrFn (base + j))) mem Δ
  else
    writeMapped (fun i => addrFn (rotSlot (base + Δ) ℓ i))
      (fun i => mem (addrFn (rotSlot base ℓ i))) mem ℓ

/-- **Lemma 4 (`lem:static-array`) — Read/write correctness**:
For any injective address map `addrFn`, `rotWrite` updates only entry `i` and leaves all other
entries `i' < ℓ` untouched. -/
theorem lemma4_static_array_read_write {addrFn : ℕ → ℕ} (hinj : Function.Injective addrFn)
    (r : RotArrayState) (mem : ℕ → ℕ) {i i' val : ℕ} (hi : i < r.len) (hi' : i' < r.len) :
    rotRead addrFn r (rotWrite addrFn r mem i val) i' =
      if i' = i then val else rotRead addrFn r mem i' := by
  unfold rotRead rotWrite
  by_cases h : i' = i
  · subst h; simp
  · have hne : addrFn (rotSlot r.base r.len i') ≠ addrFn (rotSlot r.base r.len i) :=
      fun heq => h (rotSlot_inj hi' hi (hinj heq))
    simp [h, Function.update_of_ne hne]

/-- **Lemma 4 (`lem:static-array`) — `O(Δ)` threshold-advance correctness**:
Advancing `base` by `Δ` via `rotShiftMem` preserves EVERY logical entry `i < ℓ` of `F`, copies at
most `min Δ ℓ` words, and touches ONLY addresses `addrFn s` with `s ∈ [base + Δ, base + Δ + ℓ)`. -/
theorem lemma4_static_array_advance {addrFn : ℕ → ℕ} (hinj : Function.Injective addrFn)
    (base ℓ Δ : ℕ) (mem : ℕ → ℕ) :
    (∀ i < ℓ,
      rotRead addrFn ⟨base + Δ, ℓ, true⟩ (rotShiftMem addrFn base ℓ Δ mem) i =
        rotRead addrFn ⟨base, ℓ, true⟩ mem i) ∧
    (∀ a, (∀ s, base + Δ ≤ s → s < base + Δ + ℓ → a ≠ addrFn s) →
      rotShiftMem addrFn base ℓ Δ mem a = mem a) := by
  constructor
  · intro i hi
    unfold rotRead rotShiftMem
    dsimp only
    by_cases hle : Δ ≤ ℓ
    · simp only [hle, ↓reduceIte]
      have hsp1 := rotSlot_spec (base := base + Δ) hi
      have hsp0 := rotSlot_spec (base := base) hi
      set p := rotSlot (base + Δ) ℓ i
      by_cases hlt : p < base + ℓ
      · rw [writeMapped_outside fun j _ hEq => by have := hinj hEq; omega]
        congr 2
        exact eq_of_mem_interval_mod_eq (by omega) hlt hsp0.1 hsp0.2.1
          (hsp1.2.2.trans hsp0.2.2.symm)
      · have hj_lt : p - (base + ℓ) < Δ := by omega
        have hp_eq : p = base + ℓ + (p - (base + ℓ)) := by omega
        rw [hp_eq]
        rw [writeMapped_self (fun j₁ _ j₂ _ h => by have := hinj h; omega) hj_lt]
        congr 2
        set q := base + (p - (base + ℓ))
        have hqp : p = q + ℓ := by omega
        have hqm : q % ℓ = i := by
          have := hsp1.2.2; rw [hqp, Nat.add_mod_right] at this; exact this
        exact eq_of_mem_interval_mod_eq (by omega) (by omega) hsp0.1 hsp0.2.1
          (hqm.trans hsp0.2.2.symm)
    · simp only [hle, ↓reduceIte]
      exact writeMapped_self
        (fun i₁ h₁ i₂ h₂ h => rotSlot_inj h₁ h₂ (hinj h)) hi
  · intro a hout
    unfold rotShiftMem
    by_cases hle : Δ ≤ ℓ
    · simp only [hle, ↓reduceIte]
      exact writeMapped_outside fun j hj => hout (base + ℓ + j) (by omega) (by omega)
    · simp only [hle, ↓reduceIte]
      exact writeMapped_outside fun i hi => by
        have hsp := rotSlot_spec (base := base + Δ) hi
        exact hout (rotSlot (base + Δ) ℓ i) hsp.1 hsp.2.1

/-- **Lemma 4 (`lem:static-array`) — Zero-cost resize invariance**:
Because `rotSlot` depends only on `base` (i.e. `threshold`), resizing `numBlocks` from `N` to any
`N'` moves ZERO elements of `F` and preserves every entry. -/
theorem lemma4_static_array_resize {b : ℕ} (hb : 2 < b) (r : RotArrayState)
    (s : BlockChainedState) (N' : ℕ) (i : ℕ) :
    rotRead (fwdExtraAddr b hb) r { s with numBlocks := N' }.mem i =
      rotRead (fwdExtraAddr b hb) r s.mem i := rfl

/-! ## Section 4: Lemma 5 (`lem:dyn-list`) — Dynamic Multiset/List with Relocation Notifications -/

/-- State of Lemma 5's dynamic list `L` of `s`-word elements stored contiguously in virtual slots
`[base, base + count * elemWords)`. -/
@[ext]
structure DynListState where
  /-- Current start slot `base` (in virtual extra-word coordinates). -/
  base : ℕ
  /-- Element width in words (`elemWords ≥ 1`). -/
  elemWords : ℕ
  /-- Number of currently stored elements. -/
  count : ℕ

/-- Read the `o`-th word (`o < d.elemWords`) of the element at handle `slot` (`O(1)`). -/
@[expose] def dynListRead (addrFn : ℕ → ℕ) (mem : ℕ → ℕ) (slot o : ℕ) : ℕ :=
  mem (addrFn (slot + o))

/-- Computably write all `w` words of `elem` into virtual slots `[slot, slot + w)`. -/
def writeElemWords (addrFn : ℕ → ℕ) (mem : ℕ → ℕ) (slot w : ℕ) (elem : ℕ → ℕ) : ℕ → ℕ :=
  writeMapped (fun o => addrFn (slot + o)) elem mem w

theorem writeElemWords_self {addrFn : ℕ → ℕ} (hinj : Function.Injective addrFn)
    (mem elem : ℕ → ℕ) {slot w o : ℕ} (ho : o < w) :
    writeElemWords addrFn mem slot w elem (addrFn (slot + o)) = elem o :=
  writeMapped_self (fun o₁ _ o₂ _ h => by have := hinj h; omega) ho

theorem writeElemWords_outside {addrFn : ℕ → ℕ} (mem elem : ℕ → ℕ) {slot w a : ℕ}
    (ha : ∀ o < w, a ≠ addrFn (slot + o)) :
    writeElemWords addrFn mem slot w elem a = mem a :=
  writeMapped_outside ha

/-- Add an `elemWords`-word element to `d` in `O(elemWords)` accesses, returning
`(d', mem', handleSlot)`. -/
def dynListAdd (addrFn : ℕ → ℕ) (d : DynListState) (mem : ℕ → ℕ) (elem : ℕ → ℕ) :
    DynListState × (ℕ → ℕ) × ℕ :=
  let slot := d.base + d.count * d.elemWords
  ({ d with count := d.count + 1 }, writeElemWords addrFn mem slot d.elemWords elem, slot)

/-- Remove the element at index `idx < d.count` (handle `slot = base + idx * elemWords`) in
`O(elemWords)` accesses via swap-with-last, returning `(d', mem', relocationNotification)`. -/
def dynListRemove (addrFn : ℕ → ℕ) (d : DynListState) (mem : ℕ → ℕ) (idx : ℕ) :
    DynListState × (ℕ → ℕ) × Option (ℕ × ℕ) :=
  let lastIdx := d.count - 1
  let slot := d.base + idx * d.elemWords
  let lastSlot := d.base + lastIdx * d.elemWords
  if idx = lastIdx then
    ({ d with count := lastIdx }, mem, none)
  else
    let lastElem := fun o => mem (addrFn (lastSlot + o))
    ({ d with count := lastIdx }, writeElemWords addrFn mem slot d.elemWords lastElem,
      some (lastSlot, slot))

/-- Iterate over all `d.count` elements currently stored in `d`. -/
def dynListIterate (addrFn : ℕ → ℕ) (d : DynListState) (mem : ℕ → ℕ) :
    List (ℕ × (ℕ → ℕ)) :=
  (List.range d.count).map fun idx =>
    let slot := d.base + idx * d.elemWords
    (slot, fun o => mem (addrFn (slot + o)))

/-- Advance `d.base` by `Δ` slots (`base' = base + Δ`), capping `count` at `maxCount` and copying
all `c' * elemWords` active words contiguously to `[base + Δ, base + Δ + c' * elemWords)`. -/
def dynListAdvance (addrFn : ℕ → ℕ) (d : DynListState) (mem : ℕ → ℕ) (Δ maxCount : ℕ) :
    DynListState × (ℕ → ℕ) × List (ℕ × ℕ) :=
  let c' := min d.count maxCount
  let base' := d.base + Δ
  let mem' := writeMapped (fun u => addrFn (base' + u)) (fun u => mem (addrFn (d.base + u)))
    mem (c' * d.elemWords)
  let notifs := (List.range c').map fun idx =>
    (d.base + idx * d.elemWords, base' + idx * d.elemWords)
  ({ d with base := base', count := c' }, mem', notifs)

/-- Specialized single-word (`elemWords = 1`) `O(Δ)` threshold-advance for Lemma 5: moves at most
`min Δ c'` words (only the evicted front `[base, base + Δ)` slots into `[base + c', base + c' + Δ)`
when `Δ ≤ c'`, or all `c' < Δ` slots into `[base + Δ, base + Δ + c')`) and returns ONLY the
`≤ Δ` relocation notifications. -/
def dynListAdvanceUnit (addrFn : ℕ → ℕ) (base count Δ maxCount : ℕ) (mem : ℕ → ℕ) :
    DynListState × (ℕ → ℕ) × List (ℕ × ℕ) :=
  let c' := min count maxCount
  let base' := base + Δ
  if Δ ≤ c' then
    let mem' := writeMapped (fun j => addrFn (base + c' + j)) (fun j => mem (addrFn (base + j)))
      mem Δ
    let notifs := (List.range Δ).map fun j => (base + j, base + c' + j)
    (⟨base', 1, c'⟩, mem', notifs)
  else
    let mem' := writeMapped (fun j => addrFn (base' + j)) (fun j => mem (addrFn (base + j)))
      mem c'
    let notifs := (List.range c').map fun j => (base + j, base' + j)
    (⟨base', 1, c'⟩, mem', notifs)

/-- **Lemma 5 (`lem:dyn-list`) — `add` and `remove` correctness**:
1. `dynListAdd` stores `elem` at the returned handle `slot` without altering any prior element.
2. `dynListRemove` removes index `idx`, preserves all other surviving elements `< count - 1`
   (moving only the former last element into `idx` with an exact relocation notification). -/
theorem lemma5_dyn_list_add_remove {addrFn : ℕ → ℕ} (hinj : Function.Injective addrFn)
    (d : DynListState) (mem elem : ℕ → ℕ) :
    (let r := dynListAdd addrFn d mem elem
     (∀ o < d.elemWords, dynListRead addrFn r.2.1 r.2.2 o = elem o) ∧
     (∀ idx < d.count, ∀ o < d.elemWords,
       dynListRead addrFn r.2.1 (d.base + idx * d.elemWords) o =
         dynListRead addrFn mem (d.base + idx * d.elemWords) o)) ∧
    (∀ idx < d.count,
      let r := dynListRemove addrFn d mem idx
      r.1.count = d.count - 1 ∧
      (∀ idx' < d.count - 1, ∀ o < d.elemWords,
        dynListRead addrFn r.2.1 (d.base + idx' * d.elemWords) o =
          if idx' = idx then dynListRead addrFn mem (d.base + (d.count - 1) * d.elemWords) o
          else dynListRead addrFn mem (d.base + idx' * d.elemWords) o) ∧
      (idx < d.count - 1 →
        r.2.2 = some (d.base + (d.count - 1) * d.elemWords, d.base + idx * d.elemWords))) := by
  have hdisj : ∀ i₁ i₂ o₁ o₂, i₁ ≠ i₂ → o₁ < d.elemWords → o₂ < d.elemWords →
      d.base + i₁ * d.elemWords + o₁ ≠ d.base + i₂ * d.elemWords + o₂ := by
    intro i₁ i₂ o₁ o₂ hne ho₁ ho₂ hEq
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i₁ + 1) * d.elemWords ≤ i₂ * d.elemWords := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (i₂ + 1) * d.elemWords ≤ i₁ * d.elemWords := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  constructor
  · dsimp only [dynListAdd]
    refine ⟨fun o ho => writeElemWords_self hinj mem elem ho, fun idx hidx o ho => ?_⟩
    exact writeElemWords_outside mem elem fun o' ho' hEq =>
      hdisj idx d.count o o' (by omega) ho ho' (hinj hEq)
  · intro idx hidx
    dsimp only [dynListRemove]
    by_cases hlast : idx = d.count - 1
    · simp only [hlast, ↓reduceIte]
      refine ⟨trivial, fun idx' hidx' o _ => ?_, fun h => by omega⟩
      have hne : idx' ≠ d.count - 1 := by omega
      simp [hne]
    · simp only [hlast, ↓reduceIte]
      refine ⟨trivial, fun idx' hidx' o ho => ?_, fun _ => trivial⟩
      by_cases hEq : idx' = idx
      · subst hEq; simp only [↓reduceIte]; exact writeElemWords_self hinj mem _ ho
      · simp only [hEq, ↓reduceIte]
        exact writeElemWords_outside mem _ fun o' ho' haddr =>
          hdisj idx' idx o o' hEq ho ho' (hinj haddr)

/-- **Lemma 5 (`lem:dyn-list`) — `O(Δ)` threshold advance with relocation notifications**:
`dynListAdvanceUnit` produces at most `min Δ (min count maxCount) ≤ Δ` relocation notifications,
preserves every un-moved element in `[base + Δ, base + c')`, moves every notified `(old, new)`
faithfully (`mem'[addrFn new] = mem[addrFn old]`), and touches ONLY addresses in
`[base + Δ, base + Δ + c')`. -/
theorem lemma5_dyn_list_advance {addrFn : ℕ → ℕ} (hinj : Function.Injective addrFn)
    (base count Δ maxCount : ℕ) (mem : ℕ → ℕ) :
    let r := dynListAdvanceUnit addrFn base count Δ maxCount mem
    let c' := min count maxCount
    r.1.base = base + Δ ∧ r.1.count = c' ∧ r.2.2.length ≤ Δ ∧
    (∀ p ∈ r.2.2,
      r.2.1 (addrFn p.2) = mem (addrFn p.1) ∧
      base ≤ p.1 ∧ p.1 < base + c' ∧ base + Δ ≤ p.2 ∧ p.2 < base + Δ + c') ∧
    (∀ s, base + Δ ≤ s → s < base + c' → r.2.1 (addrFn s) = mem (addrFn s)) ∧
    (∀ a, (∀ s, base + Δ ≤ s → s < base + Δ + c' → a ≠ addrFn s) → r.2.1 a = mem a) := by
  dsimp only [dynListAdvanceUnit]
  set c' := min count maxCount
  by_cases hle : Δ ≤ c'
  · simp only [hle, ↓reduceIte]
    refine ⟨trivial, trivial, by simp, fun p hp => ?_, fun s hs1 hs2 => ?_, fun a ha => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact ⟨writeMapped_self (fun j₁ _ j₂ _ h => by have := hinj h; omega) hj,
        by omega, by omega, by omega, by omega⟩
    · exact writeMapped_outside fun j _ hEq => by have := hinj hEq; omega
    · exact writeMapped_outside fun j hj => ha (base + c' + j) (by omega) (by omega)
  · simp only [hle, ↓reduceIte]
    refine ⟨trivial, trivial, by simp; omega, fun p hp => ?_, fun s hs1 hs2 => by omega,
      fun a ha => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      exact ⟨writeMapped_self (fun j₁ _ j₂ _ h => by have := hinj h; omega) hj,
        by omega, by omega, by omega, by omega⟩
    · exact writeMapped_outside fun j hj => ha (base + Δ + j) (by omega) (by omega)

/-! ## Section 5: Corollary 8 (`cor:multiSet`) — Collection of `p` Dynamic Sets -/

/-- State of Corollary 8's collection of `p` dynamic sets of `s`-word elements stored directly in
the unwritten-area extra words of a block-size-`b` (`b > 2`) initializable array:
- Lane `0` (even extra slots `2 * j`) holds the set-head array `I[0..p-1]` via Lemma 4's cyclic
  rotation (`0` = empty list, `pos + 1` = node index `pos < numNodes`).
- Lane `1` (odd extra slots `2 * j + 1`) holds the dynamic list `S` of `numNodes` doubly-linked
  nodes, each occupying `s + 3` words (`ownerSet`, `prev`, `next`, `payload[0..s-1]`). -/
@[ext]
structure MultiSetState where
  /-- Number of sets `p`. -/
  numSets : ℕ
  /-- Element payload size in words (`s ≥ 1`). -/
  elemWords : ℕ
  /-- Current Lane-0 base (for set-head array `I`). -/
  headBase : ℕ
  /-- Current Lane-1 base (for doubly-linked node pool `S`). -/
  nodeBase : ℕ
  /-- Number of currently allocated nodes across all sets. -/
  numNodes : ℕ

/-- Node record width in Lane 1: `ownerSet` (0), `prev` (1), `next` (2), `payload` (`3..s+2`). -/
@[expose] def nodeStride (s : ℕ) : ℕ := s + 3

/-- Lane-0 address for set `q < ms.numSets` head pointer `I[q]`. -/
@[expose] def msHeadAddr (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (q : ℕ) : ℕ :=
  laneAddr b hb 2 0 (rotSlot ms.headBase ms.numSets q)

/-- Lane-1 address for field `off < nodeStride ms.elemWords` of node `pos`. -/
@[expose] def msNodeAddr (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (pos off : ℕ) : ℕ :=
  laneAddr b hb 2 1 (ms.nodeBase + pos * nodeStride ms.elemWords + off)

/-- Read set `q`'s head (`0` = empty, `pos + 1` = head node index `pos`). -/
@[expose] def msReadHead (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ) (q : ℕ) : ℕ :=
  mem (msHeadAddr b hb ms q)

/-- Write set `q`'s head pointer. -/
@[expose] def msWriteHead (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (q v : ℕ) : ℕ → ℕ :=
  Function.update mem (msHeadAddr b hb ms q) v

/-- Read field `off` (`0 = owner`, `1 = prev`, `2 = next`, `3 + o = payload[o]`) of node `pos`. -/
@[expose] def msReadNode (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (pos off : ℕ) : ℕ :=
  mem (msNodeAddr b hb ms pos off)

/-- Write field `off` of node `pos`. -/
@[expose] def msWriteNode (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (pos off v : ℕ) : ℕ → ℕ :=
  Function.update mem (msNodeAddr b hb ms pos off) v

/-- Insert an `elemWords`-word element `elem` at the front of set `q` in `O(elemWords)` accesses,
returning `(ms', mem', nodePos)`. -/
def msInsert (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (q : ℕ) (elem : ℕ → ℕ) : MultiSetState × (ℕ → ℕ) × ℕ :=
  let pos := ms.numNodes
  let oldHead := msReadHead b hb ms mem q
  let ms' := { ms with numNodes := pos + 1 }
  let m1 := writeElemWords (laneAddr b hb 2 1) mem
    (ms.nodeBase + pos * nodeStride ms.elemWords) (nodeStride ms.elemWords)
    (fun off => if off = 0 then q else if off = 1 then 0 else if off = 2 then oldHead
      else elem (off - 3))
  let m2 := if oldHead = 0 then m1 else msWriteNode b hb ms' m1 (oldHead - 1) 1 (pos + 1)
  let m3 := msWriteHead b hb ms' m2 q (pos + 1)
  (ms', m3, pos)

/-- Unlink node `pos` from its doubly-linked set list in `O(1)` accesses. -/
def msUnlink (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ) (pos : ℕ) : ℕ → ℕ :=
  let owner := msReadNode b hb ms mem pos 0
  let prev := msReadNode b hb ms mem pos 1
  let next := msReadNode b hb ms mem pos 2
  let m1 := if prev = 0 then msWriteHead b hb ms mem owner next
    else msWriteNode b hb ms mem (prev - 1) 2 next
  if next = 0 then m1 else msWriteNode b hb ms m1 (next - 1) 1 prev

/-- Walk a set's doubly-linked list from `cur` (`0` = stop, `pos + 1` = visit `pos`) with fuel `k`,
producing the list of node indices in `O(|set| + 1)` accesses. -/
def msWalk (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k + 1, cur + 1 => cur :: msWalk b hb ms mem k (msReadNode b hb ms mem cur 2)

/-- List of all node handles in set `q`. -/
def msIterateSet (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ) (q : ℕ) : List ℕ :=
  msWalk b hb ms mem ms.numNodes (msReadHead b hb ms mem q)

/-- All Lane-0 head addresses are disjoint from all Lane-1 node addresses. -/
theorem msHeadAddr_ne_msNodeAddr {b : ℕ} (hb : 2 < b) (ms : MultiSetState) (q pos off : ℕ) :
    msHeadAddr b hb ms q ≠ msNodeAddr b hb ms pos off := fun h => by
  have ⟨h01, _⟩ := lemma7_lanes_disjoint hb (by decide : 0 < 2) (by decide : 1 < 2) h
  omega

/-- Distinct `(pos, off)` pairs (`off < nodeStride s`) map to distinct Lane-1 addresses. -/
theorem msNodeAddr_inj {b : ℕ} (hb : 2 < b) (ms : MultiSetState) {p₁ p₂ o₁ o₂ : ℕ}
    (ho₁ : o₁ < nodeStride ms.elemWords) (ho₂ : o₂ < nodeStride ms.elemWords)
    (heq : msNodeAddr b hb ms p₁ o₁ = msNodeAddr b hb ms p₂ o₂) : p₁ = p₂ ∧ o₁ = o₂ := by
  have ⟨_, hj⟩ := lemma7_lanes_disjoint hb (by decide : 1 < 2) (by decide : 1 < 2) heq
  have hp : p₁ = p₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (p₁ + 1) * nodeStride ms.elemWords ≤ p₂ * nodeStride ms.elemWords :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (p₂ + 1) * nodeStride ms.elemWords ≤ p₁ * nodeStride ms.elemWords :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  subst hp; exact ⟨rfl, by omega⟩

/-- Structural doubly-linked list representation invariant for Corollary 8:
every set `q < ms.numSets` has a finite list `sets q` of distinct node indices `< ms.numNodes`,
pairwise disjoint across sets, faithfully wired by `I[q]` and `owner/prev/next` pointers. -/
def MultiSetRep (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (sets : ℕ → List ℕ) : Prop :=
  (∀ q < ms.numSets, (sets q).Nodup) ∧
  (∀ q < ms.numSets, ∀ p ∈ sets q, p < ms.numNodes) ∧
  (∀ q₁ < ms.numSets, ∀ q₂ < ms.numSets, ∀ p, p ∈ sets q₁ → p ∈ sets q₂ → q₁ = q₂) ∧
  (∀ q < ms.numSets,
    match sets q with
    | [] => msReadHead b hb ms mem q = 0
    | h :: _ => msReadHead b hb ms mem q = h + 1 ∧ msReadNode b hb ms mem h 1 = 0) ∧
  (∀ q < ms.numSets, ∀ p ∈ sets q, msReadNode b hb ms mem p 0 = q) ∧
  (∀ q < ms.numSets, ∀ i : ℕ, (hi : i + 1 < (sets q).length) →
    let a := (sets q)[i]'(by omega)
    let c := (sets q)[i + 1]'hi
    msReadNode b hb ms mem a 2 = c + 1 ∧ msReadNode b hb ms mem c 1 = a + 1) ∧
  (∀ q < ms.numSets, ∀ hne : sets q ≠ [],
    msReadNode b hb ms mem ((sets q).getLast hne) 2 = 0)

/-- Walking a faithfully wired doubly-linked list recovers the exact list of node handles. -/
theorem msWalk_eq_list {b : ℕ} (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (L : List ℕ) (fuel : ℕ) (hfuel : L.length ≤ fuel)
    (hnext : ∀ i (hi : i + 1 < L.length),
      msReadNode b hb ms mem (L[i]'(by omega)) 2 = L[i + 1]'hi + 1)
    (hlast : ∀ hne : L ≠ [], msReadNode b hb ms mem (L.getLast hne) 2 = 0) :
    msWalk b hb ms mem fuel (match L with | [] => 0 | h :: _ => h + 1) = L := by
  induction L generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons h t ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      simp only [msWalk]
      congr 1
      cases t with
      | nil =>
        have h0 := hlast (List.cons_ne_nil h [])
        simp only [List.getLast_singleton] at h0
        rw [h0]; cases fuel' <;> rfl
      | cons h₂ t₂ =>
        have h1 := hnext 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
        rw [h1]
        exact ih fuel' (by simp at hfuel ⊢; omega)
          (fun i hi => by
            have := hnext (i + 1) (by simp at hi ⊢; omega)
            simpa using this)
          (fun hne => by
            have := hlast (List.cons_ne_nil h (h₂ :: t₂))
            simpa using this)

/-- **Corollary 8 (`cor:multiSet`) — Set iteration and insertion correctness**:
1. Under `MultiSetRep`, `msIterateSet` returns the exact list `sets q` in `|sets q| + 1` accesses.
2. `msInsert` prepends the fresh node `ms.numNodes` carrying `elem` to set `q`, preserves all
   other sets `q' ≠ q` and all existing node payloads, and re-establishes `MultiSetRep`. -/
theorem corollary8_multiset_correct {b : ℕ} (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (sets : ℕ → List ℕ) (hrep : MultiSetRep b hb ms mem sets) :
    (∀ q < ms.numSets, msIterateSet b hb ms mem q = sets q) ∧
    (∀ q < ms.numSets, ∀ elem : ℕ → ℕ,
      let r := msInsert b hb ms mem q elem
      let sets' : ℕ → List ℕ := fun q' => if q' = q then ms.numNodes :: sets q' else sets q'
      r.1.numSets = ms.numSets ∧ r.1.numNodes = ms.numNodes + 1 ∧ r.2.2 = ms.numNodes ∧
      MultiSetRep b hb r.1 r.2.1 sets' ∧
      (∀ o < ms.elemWords, msReadNode b hb r.1 r.2.1 r.2.2 (3 + o) = elem o) ∧
      (∀ p < ms.numNodes, ∀ o < ms.elemWords,
        msReadNode b hb r.1 r.2.1 p (3 + o) = msReadNode b hb ms mem p (3 + o))) := by
  obtain ⟨hnodup, hlt, hdisj, hhead, hown, hlink, hlast⟩ := hrep
  have hinj1 : Function.Injective (laneAddr b hb 2 1) := fun j₁ j₂ h =>
    (lemma7_lanes_disjoint hb (by decide : 1 < 2) (by decide : 1 < 2) h).2
  have hlen_le (q : ℕ) (hq : q < ms.numSets) : (sets q).length ≤ ms.numNodes := by
    have hsub : (sets q).toFinset ⊆ Finset.range ms.numNodes := by
      intro p hp; simp only [List.mem_toFinset, Finset.mem_range] at hp ⊢; exact hlt q hq p hp
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hnodup q hq), Finset.card_range] at hc
    exact hc
  constructor
  · intro q hq
    unfold msIterateSet
    have hhq := hhead q hq
    have hmatch : msReadHead b hb ms mem q = match sets q with | [] => 0 | h :: _ => h + 1 := by
      cases hsq : sets q with
      | nil => rw [hsq] at hhq; exact hhq
      | cons h t => rw [hsq] at hhq; exact hhq.1
    rw [hmatch]
    exact msWalk_eq_list hb ms mem (sets q) ms.numNodes (hlen_le q hq)
      (fun i hi => (hlink q hq i hi).1) (hlast q hq)
  · intro q hq elem
    dsimp only [msInsert]
    set pos := ms.numNodes
    set oldHead := msReadHead b hb ms mem q
    set ms' : MultiSetState := { ms with numNodes := pos + 1 }
    set nodeVal : ℕ → ℕ := fun off =>
      if off = 0 then q else if off = 1 then 0 else if off = 2 then oldHead else elem (off - 3)
    set m1 := writeElemWords (laneAddr b hb 2 1) mem
      (ms.nodeBase + pos * nodeStride ms.elemWords) (nodeStride ms.elemWords) nodeVal
    set m2 := if oldHead = 0 then m1 else msWriteNode b hb ms' m1 (oldHead - 1) 1 (pos + 1)
    set m3 := msWriteHead b hb ms' m2 q (pos + 1)
    have hm1_head (q' : ℕ) : m1 (msHeadAddr b hb ms q') = mem (msHeadAddr b hb ms q') :=
      writeElemWords_outside mem nodeVal fun o _ hEq =>
        msHeadAddr_ne_msNodeAddr hb ms q' pos o hEq
    have hm2_head (q' : ℕ) : m2 (msHeadAddr b hb ms q') = mem (msHeadAddr b hb ms q') := by
      by_cases h0 : oldHead = 0 <;> simp only [m2, h0, ↓reduceIte]
      · exact hm1_head q'
      · have hne : msHeadAddr b hb ms q' ≠ msNodeAddr b hb ms' (oldHead - 1) 1 :=
          msHeadAddr_ne_msNodeAddr hb ms q' _ _
        rw [msWriteNode, Function.update_of_ne hne]; exact hm1_head q'
    have hm3_head (q' : ℕ) (hq' : q' < ms.numSets) :
        msReadHead b hb ms' m3 q' = if q' = q then pos + 1 else msReadHead b hb ms mem q' := by
      unfold msReadHead m3 msWriteHead
      by_cases hqq : q' = q
      · subst hqq; simp
      · have hne : msHeadAddr b hb ms' q' ≠ msHeadAddr b hb ms' q := fun hEq => by
          have ⟨_, hrot⟩ := lemma7_lanes_disjoint hb (by decide : 0 < 2) (by decide : 0 < 2) hEq
          exact hqq (rotSlot_inj hq' hq hrot)
        simp only [hqq, ↓reduceIte, Function.update_of_ne hne]
        exact hm2_head q'
    have hm3_node (p o : ℕ) :
        msReadNode b hb ms' m3 p o = m2 (msNodeAddr b hb ms' p o) := by
      unfold msReadNode m3 msWriteHead
      exact Function.update_of_ne (msHeadAddr_ne_msNodeAddr hb ms' q p o).symm _ _
    have hm1_pos (o : ℕ) (ho : o < nodeStride ms.elemWords) :
        m1 (msNodeAddr b hb ms' pos o) = nodeVal o :=
      writeElemWords_self hinj1 mem nodeVal ho
    have hm1_lt (p o : ℕ) (hp : p < pos) (ho : o < nodeStride ms.elemWords) :
        m1 (msNodeAddr b hb ms' p o) = msReadNode b hb ms mem p o :=
      writeElemWords_outside mem nodeVal fun o' ho' hEq => by
        have ⟨hpeq, _⟩ := msNodeAddr_inj hb ms ho ho' hEq; omega
    have hold_lt : oldHead ≠ 0 → oldHead - 1 < pos := by
      intro hne
      have hhq := hhead q hq
      cases hsq : sets q with
      | nil => rw [hsq] at hhq; exact absurd hhq hne
      | cons h t =>
        rw [hsq] at hhq
        have hh_lt : h < pos := hlt q hq h (by rw [hsq]; simp)
        have h1 : oldHead = h + 1 := hhq.1; omega
    have hm3_pos (o : ℕ) (ho : o < nodeStride ms.elemWords) :
        msReadNode b hb ms' m3 pos o = nodeVal o := by
      rw [hm3_node pos o]
      by_cases h0 : oldHead = 0 <;> simp only [m2, h0, ↓reduceIte]
      · exact hm1_pos o ho
      · have hlt' := hold_lt h0
        have hne : msNodeAddr b hb ms' pos o ≠ msNodeAddr b hb ms' (oldHead - 1) 1 := fun h => by
          have ⟨hpeq, _⟩ := msNodeAddr_inj hb ms' ho (by unfold nodeStride; omega) h; omega
        rw [msWriteNode, Function.update_of_ne hne, hm1_pos o ho]
    have hm3_old (p o : ℕ) (hp : p < pos) (ho : o < nodeStride ms.elemWords) :
        msReadNode b hb ms' m3 p o =
          if oldHead ≠ 0 ∧ p = oldHead - 1 ∧ o = 1 then pos + 1
          else msReadNode b hb ms mem p o := by
      rw [hm3_node p o]
      by_cases h0 : oldHead = 0 <;> simp only [m2, h0, ↓reduceIte]
      · simp [hm1_lt p o hp ho]
      · by_cases hcond : p = oldHead - 1 ∧ o = 1
        · rcases hcond with ⟨rfl, rfl⟩; simp [msWriteNode, h0]
        · have hne : msNodeAddr b hb ms' p o ≠ msNodeAddr b hb ms' (oldHead - 1) 1 := fun h => by
            have ⟨h1, h2⟩ := msNodeAddr_inj hb ms' ho (by unfold nodeStride; omega) h
            exact hcond ⟨h1, h2⟩
          rw [msWriteNode, Function.update_of_ne hne, hm1_lt p o hp ho]
          have hnc : ¬ (oldHead ≠ 0 ∧ p = oldHead - 1 ∧ o = 1) := fun ⟨_, h1, h2⟩ => hcond ⟨h1, h2⟩
          simp [hnc]
    have hstride3 (o : ℕ) (ho : o < ms.elemWords) : 3 + o < nodeStride ms.elemWords := by
      unfold nodeStride; omega
    refine ⟨rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun o ho => ?_, fun p hp o ho => ?_⟩
    · intro q' hq'; by_cases hqq : q' = q <;> simp only [hqq, ↓reduceIte]
      · subst hqq
        exact List.nodup_cons.mpr ⟨fun hmem => absurd (hlt q' hq' pos hmem) (Nat.lt_irrefl _),
          hnodup q' hq'⟩
      · exact hnodup q' hq'
    · intro q' hq' p hp; by_cases hqq : q' = q
      · subst hqq; simp only [↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Nat.lt_succ_self pos
        · exact Nat.lt_succ_of_lt (hlt q' hq' p hp')
      · simp only [hqq, ↓reduceIte] at hp
        exact Nat.lt_succ_of_lt (hlt q' hq' p hp)
    · intro q₁ hq₁ q₂ hq₂ p hp₁ hp₂
      by_cases h1 : q₁ = q
      · subst h1; simp only [↓reduceIte] at hp₁
        by_cases h2 : q₂ = q₁
        · exact h2.symm
        · simp only [h2, ↓reduceIte] at hp₂
          rcases List.mem_cons.mp hp₁ with rfl | hp₁'
          · exact absurd (hlt q₂ hq₂ pos hp₂) (Nat.lt_irrefl _)
          · exact hdisj q₁ hq₁ q₂ hq₂ p hp₁' hp₂
      · simp only [h1, ↓reduceIte] at hp₁
        by_cases h2 : q₂ = q
        · subst h2; simp only [↓reduceIte] at hp₂
          rcases List.mem_cons.mp hp₂ with rfl | hp₂'
          · exact absurd (hlt q₁ hq₁ pos hp₁) (Nat.lt_irrefl _)
          · exact hdisj q₁ hq₁ q₂ hq₂ p hp₁ hp₂'
        · simp only [h2, ↓reduceIte] at hp₂
          exact hdisj q₁ hq₁ q₂ hq₂ p hp₁ hp₂
    · intro q' hq'
      by_cases hqq : q' = q
      · subst hqq
        simp [hm3_head q' hq', hm3_pos 1 (by unfold nodeStride; omega), nodeVal]
      · simp only [hqq, ↓reduceIte]
        have hhq' := hhead q' hq'
        cases hsq' : sets q' with
        | nil => rw [hsq'] at hhq'; rw [hm3_head q' hq']; simp [hqq, hhq']
        | cons h t =>
          rw [hsq'] at hhq'
          have hh_lt : h < pos := hlt q' hq' h (by rw [hsq']; simp)
          have hh_ne : oldHead ≠ 0 → h ≠ oldHead - 1 := by
            intro h0 hEq
            have hhq := hhead q hq
            cases hsq : sets q with
            | nil => rw [hsq] at hhq; exact absurd hhq h0
            | cons h₀ t₀ =>
              rw [hsq] at hhq
              have h1 : oldHead = h₀ + 1 := hhq.1
              have hEq' : h = h₀ := by omega
              exact hqq (hdisj q' hq' q hq h (by rw [hsq']; simp) (by rw [hsq, hEq']; simp))
          refine ⟨by rw [hm3_head q' hq']; simp [hqq, hhq'.1], ?_⟩
          rw [hm3_old h 1 hh_lt (by unfold nodeStride; omega)]
          have hnc : ¬ (oldHead ≠ 0 ∧ h = oldHead - 1) := fun ⟨h0, he⟩ => hh_ne h0 he
          simp [hnc, hhq'.2]
    · intro q' hq' p hp; by_cases hqq : q' = q <;> simp only [hqq, ↓reduceIte] at hp
      · subst hqq
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hm3_pos 0 (by unfold nodeStride; omega)]; rfl
        · rw [hm3_old p 0 (hlt q' hq' p hp') (by unfold nodeStride; omega)]
          simp [hown q' hq' p hp']
      · rw [hm3_old p 0 (hlt q' hq' p hp) (by unfold nodeStride; omega)]; simp [hown q' hq' p hp]
    · intro q' hq' i hi
      by_cases hqq : q' = q
      · subst hqq; simp only [↓reduceIte] at hi ⊢
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hcases : sets q' = [] ∨ ∃ h₀ t₀, sets q' = h₀ :: t₀ := by cases sets q' <;> simp
          rcases hcases with hsq | ⟨h₀, t₀, hsq⟩
          · simp [hsq] at hi
          · have hhq := hhead q' hq'; rw [hsq] at hhq
            have hh0_lt : h₀ < pos := hlt q' hq' h₀ (by rw [hsq]; simp)
            have hold_eq : oldHead = h₀ + 1 := hhq.1
            have h0eq : (sets q')[0]'(by simp at hi; omega) = h₀ := by simp [hsq]
            rw [h0eq]
            exact ⟨by rw [hm3_pos 2 (by unfold nodeStride; omega)]; exact hold_eq,
              by rw [hm3_old h₀ 1 hh0_lt (by unfold nodeStride; omega)]; simp [hold_eq]⟩
        | succ j =>
          have hj : j + 1 < (sets q').length := by simp at hi; omega
          have ⟨hl1, hl2⟩ := hlink q' hq' j hj
          have ha_lt : (sets q')[j]'(by omega) < pos := hlt q' hq' _ (List.getElem_mem _)
          have hc_lt : (sets q')[j + 1]'hj < pos := hlt q' hq' _ (List.getElem_mem _)
          have hc_ne_head : oldHead ≠ 0 → (sets q')[j + 1]'hj ≠ oldHead - 1 := by
            intro h0 hEq
            have hhq := hhead q' hq'
            cases hsq : sets q' with
            | nil => rw [hsq] at hhq; exact absurd hhq h0
            | cons h₀ t₀ =>
              rw [hsq] at hhq
              have h1 : oldHead = h₀ + 1 := hhq.1
              have hEq' : (sets q')[j + 1]'hj = h₀ := by omega
              have hnd := hnodup q' hq'
              rw [hsq, List.nodup_cons] at hnd
              have hmem : (sets q')[j + 1]'hj ∈ t₀ := by
                have := List.getElem_mem (l := t₀) (n := j) (by rw [hsq] at hj; simp at hj; omega)
                simp [hsq]
              exact hnd.1 (hEq' ▸ hmem)
          simp only [List.getElem_cons_succ]
          refine ⟨?_, ?_⟩
          · rw [hm3_old _ 2 ha_lt (by unfold nodeStride; omega)]; simp [hl1]
          · rw [hm3_old _ 1 hc_lt (by unfold nodeStride; omega)]
            have hnc : ¬ (oldHead ≠ 0 ∧ (sets q')[j + 1]'hj = oldHead - 1) :=
              fun ⟨h0, he⟩ => hc_ne_head h0 he
            simp [hnc, hl2]
      · simp only [hqq, ↓reduceIte] at hi ⊢
        have ⟨hl1, hl2⟩ := hlink q' hq' i hi
        have ha_lt : (sets q')[i]'(by omega) < pos := hlt q' hq' _ (List.getElem_mem _)
        have hc_lt : (sets q')[i + 1]'hi < pos := hlt q' hq' _ (List.getElem_mem _)
        have hc_ne_head : oldHead ≠ 0 → (sets q')[i + 1]'hi ≠ oldHead - 1 := by
          intro h0 hEq
          have hhq := hhead q hq
          cases hsq : sets q with
          | nil => rw [hsq] at hhq; exact absurd hhq h0
          | cons h₀ t₀ =>
            rw [hsq] at hhq
            have h1 : oldHead = h₀ + 1 := hhq.1
            have hEq' : (sets q')[i + 1]'hi = h₀ := by omega
            exact hqq (hdisj q' hq' q hq _ (List.getElem_mem _) (by rw [hsq, hEq']; simp))
        refine ⟨?_, ?_⟩
        · rw [hm3_old _ 2 ha_lt (by unfold nodeStride; omega)]; simp [hl1]
        · rw [hm3_old _ 1 hc_lt (by unfold nodeStride; omega)]
          have hnc : ¬ (oldHead ≠ 0 ∧ (sets q')[i + 1]'hi = oldHead - 1) :=
            fun ⟨h0, he⟩ => hc_ne_head h0 he
          simp [hnc, hl2]
    · intro q' hq' hne
      by_cases hqq : q' = q
      · subst hqq; simp only [↓reduceIte] at hne ⊢
        have hcases : sets q' = [] ∨ ∃ h₀ t₀, sets q' = h₀ :: t₀ := by cases sets q' <;> simp
        rcases hcases with hsq | ⟨h₀, t₀, hsq⟩
        · have hlast_eq : (pos :: sets q').getLast hne = pos := by simp [hsq]
          rw [hlast_eq, hm3_pos 2 (by unfold nodeStride; omega)]
          have hhq := hhead q' hq'; rw [hsq] at hhq; exact hhq
        · have hne0 : sets q' ≠ [] := by rw [hsq]; exact List.cons_ne_nil _ _
          have hlast_eq : (pos :: sets q').getLast hne = (sets q').getLast hne0 :=
            List.getLast_cons hne0
          rw [hlast_eq, hm3_old _ 2 (hlt q' hq' _ (List.getLast_mem hne0))
            (by unfold nodeStride; omega)]
          simp [hlast q' hq' hne0]
      · simp only [hqq, ↓reduceIte] at hne ⊢
        rw [hm3_old _ 2 (hlt q' hq' _ (List.getLast_mem hne)) (by unfold nodeStride; omega)]
        simp [hlast q' hq' hne]
    · rw [hm3_pos (3 + o) (hstride3 o ho)]
      have h1 : 3 + o ≠ 1 := by omega
      have h2 : 3 + o ≠ 2 := by omega
      simp [nodeVal, h1, h2]
    · rw [hm3_old p (3 + o) hp (hstride3 o ho)]
      have h1 : 3 + o ≠ 1 := by omega
      simp [h1]

/-- **Corollary 8 (`cor:multiSet`) — Capacity bound**:
With `|U|` unwritten blocks (`b > 2`), Lane 0 and Lane 1 each receive at least
`|U| * (b - 2) / 2` words, supporting `p ≤ |U| * (b - 2) / 2` sets and
`(|U| * (b - 2) / 2) / (s + 3)` elements of `s` words (`Ω(|U| * b / s)`). -/
theorem corollary8_multiset_capacity {s : BlockChainedState} (hs : s.Valid) {b : ℕ} (hb : 2 < b) :
    (s.unwrittenBlocks * (b - 2)) / 2 ≤ laneEnd s.numBlocks b 2 0 - laneStart s.threshold b 2 0 ∧
    (s.unwrittenBlocks * (b - 2)) / 2 ≤ laneEnd s.numBlocks b 2 1 - laneStart s.threshold b 2 1 :=
  ⟨(lemma7_lane_capacity hs hb (by decide : 0 < 2)).1,
   (lemma7_lane_capacity hs hb (by decide : 1 < 2)).1⟩

/-- Computably advance `MultiSetState` when `headBase` increases by `Δ₀` (rotating `I` in `O(Δ₀)`
copies) and `nodeBase` increases by `Δ₁`, preserving every set and payload verbatim. -/
def msAdvance (b : ℕ) (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ) (Δ₀ Δ₁ : ℕ) :
    MultiSetState × (ℕ → ℕ) :=
  let m1 := rotShiftMem (laneAddr b hb 2 0) ms.headBase ms.numSets Δ₀ mem
  let r2 := dynListAdvance (laneAddr b hb 2 1)
    ⟨ms.nodeBase, nodeStride ms.elemWords, ms.numNodes⟩ m1 Δ₁ ms.numNodes
  ({ ms with headBase := ms.headBase + Δ₀, nodeBase := ms.nodeBase + Δ₁ }, r2.2.1)

/-- `msAdvance` preserves `MultiSetRep` and every node's payload when shifting `headBase` by `Δ₀`
and `nodeBase` by `Δ₁`. -/
theorem corollary8_multiset_advance {b : ℕ} (hb : 2 < b) (ms : MultiSetState) (mem : ℕ → ℕ)
    (sets : ℕ → List ℕ) (hrep : MultiSetRep b hb ms mem sets) (Δ₀ Δ₁ : ℕ) :
    let r := msAdvance b hb ms mem Δ₀ Δ₁
    MultiSetRep b hb r.1 r.2 sets ∧
    (∀ p < ms.numNodes, ∀ o < ms.elemWords,
      msReadNode b hb r.1 r.2 p (3 + o) = msReadNode b hb ms mem p (3 + o)) := by
  have hinj0 : Function.Injective (laneAddr b hb 2 0) := fun j₁ j₂ h =>
    (lemma7_lanes_disjoint hb (by decide : 0 < 2) (by decide : 0 < 2) h).2
  have hinj1 : Function.Injective (laneAddr b hb 2 1) := fun j₁ j₂ h =>
    (lemma7_lanes_disjoint hb (by decide : 1 < 2) (by decide : 1 < 2) h).2
  set m1 := rotShiftMem (laneAddr b hb 2 0) ms.headBase ms.numSets Δ₀ mem
  set ms' : MultiSetState := { ms with headBase := ms.headBase + Δ₀, nodeBase := ms.nodeBase + Δ₁ }
  set m2 := (dynListAdvance (laneAddr b hb 2 1)
    ⟨ms.nodeBase, nodeStride ms.elemWords, ms.numNodes⟩ m1 Δ₁ ms.numNodes).2.1
  have hm1_head : ∀ q < ms.numSets,
      m1 (msHeadAddr b hb ms' q) = msReadHead b hb ms mem q := fun q hq =>
    (lemma4_static_array_advance hinj0 ms.headBase ms.numSets Δ₀ mem).1 q hq
  have hm1_node : ∀ p o, m1 (msNodeAddr b hb ms p o) = msReadNode b hb ms mem p o := fun p o =>
    (lemma4_static_array_advance hinj0 ms.headBase ms.numSets Δ₀ mem).2 _ fun s _ _ hEq => by
      have ⟨h01, _⟩ := lemma7_lanes_disjoint hb (by decide : 1 < 2) (by decide : 0 < 2) hEq
      omega
  have hm2_head : ∀ q < ms.numSets, msReadHead b hb ms' m2 q = msReadHead b hb ms mem q := by
    intro q hq
    unfold msReadHead m2 dynListAdvance
    dsimp only
    rw [writeMapped_outside fun u _ hEq => by
      have ⟨h01, _⟩ := lemma7_lanes_disjoint hb (by decide : 0 < 2) (by decide : 1 < 2) hEq
      omega]
    exact hm1_head q hq
  have hm2_node : ∀ p < ms.numNodes, ∀ o < nodeStride ms.elemWords,
      msReadNode b hb ms' m2 p o = msReadNode b hb ms mem p o := by
    intro p hp o ho
    unfold msReadNode m2 dynListAdvance
    dsimp only
    have hu_lt : p * nodeStride ms.elemWords + o <
        min ms.numNodes ms.numNodes * nodeStride ms.elemWords := by
      simp only [min_self]
      have : (p + 1) * nodeStride ms.elemWords ≤ ms.numNodes * nodeStride ms.elemWords :=
        Nat.mul_le_mul_right _ hp
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have haddr : msNodeAddr b hb ms' p o =
        laneAddr b hb 2 1 (ms.nodeBase + Δ₁ + (p * nodeStride ms.elemWords + o)) := by
      unfold msNodeAddr; dsimp only [ms']; congr 1; omega
    rw [haddr, writeMapped_self (fun u₁ _ u₂ _ h => by have := hinj1 h; omega) hu_lt]
    have haddr0 : laneAddr b hb 2 1 (ms.nodeBase + (p * nodeStride ms.elemWords + o)) =
        msNodeAddr b hb ms p o := by
      unfold msNodeAddr; congr 1; omega
    rw [haddr0]; exact hm1_node p o
  obtain ⟨hnodup, hlt, hdisj, hhead, hown, hlink, hlast⟩ := hrep
  change MultiSetRep b hb ms' m2 sets ∧
    (∀ p < ms.numNodes, ∀ o < ms.elemWords,
      msReadNode b hb ms' m2 p (3 + o) = msReadNode b hb ms mem p (3 + o))
  refine ⟨⟨hnodup, hlt, hdisj, fun q hq => ?_, fun q hq p hp => ?_,
    fun q hq i hi => ?_, fun q hq hne => ?_⟩,
    fun p hp o ho => hm2_node p hp (3 + o) (by unfold nodeStride; omega)⟩
  · have hhq := hhead q hq
    cases hsq : sets q with
    | nil => rw [hsq] at hhq; rw [hm2_head q hq]; exact hhq
    | cons h t =>
      rw [hsq] at hhq
      refine ⟨(hm2_head q hq).trans hhq.1, ?_⟩
      rw [hm2_node h (hlt q hq h (by rw [hsq]; simp)) 1 (by unfold nodeStride; omega)]; exact hhq.2
  · rw [hm2_node p (hlt q hq p hp) 0 (by unfold nodeStride; omega)]; exact hown q hq p hp
  · have ⟨hl1, hl2⟩ := hlink q hq i hi
    refine ⟨?_, ?_⟩
    · rw [hm2_node _ (hlt q hq _ (List.getElem_mem _)) 2 (by unfold nodeStride; omega)]; exact hl1
    · rw [hm2_node _ (hlt q hq _ (List.getElem_mem _)) 1 (by unfold nodeStride; omega)]; exact hl2
  · rw [hm2_node _ (hlt q hq _ (List.getLast_mem hne)) 2 (by unfold nodeStride; omega)]
    exact hlast q hq hne

/-! ## Section 6: Joint Non-Vacuity Witness -/

/-- Concrete joint non-vacuity witness on a `b = 6`, `N = 12` (`n = 72`) array starting from
adversarial memory `fun a => a + 13`, exercising Theorem 2 extra-array preservation across `write`,
Lemma 4 cyclic rotation, Lemma 5 dynamic list, Lemma 7 parallel lanes, and Corollary 8 multi-set
insertion and iteration. -/
theorem extraBuffer_nonvacuity_witness :
    let hb : 2 < 6 := by decide
    let L := BlockLayout.extraArray 6 hb
    let s0 := (BlockChainedState.init 12 7 (fun a => a + 13)).1
    let s1 := extraWrite s0 6 hb 5 999
    let s2 := (L.write s1 25 123).1
    extraRead s2 6 hb 5 = 999 ∧
    L.view s2 25 = 123 ∧
    L.view s2 0 = 7 ∧
    laneEnd 12 6 2 0 - laneStart 0 6 2 0 ≥ 24 ∧
    (let ms0 : MultiSetState := ⟨3, 2, 0, 0, 0⟩
     let m0 : ℕ → ℕ := fun _ => 0
     let r1 := msInsert 6 hb ms0 m0 1 (fun o => if o = 0 then 10 else 20)
     let r2 := msInsert 6 hb r1.1 r1.2.1 1 (fun o => if o = 0 then 30 else 40)
     msIterateSet 6 hb r2.1 r2.2.1 1 = [1, 0]) := by
  intro hb L s0 s1 s2
  have hval0 : s0.Valid := BlockChainedState.valid_init 12 7 _
  have hcap0 : 5 < extraCapacity s0 6 := by decide
  have ⟨hval1, hview1, _⟩ := (theorem2_extra_array_noninterference hval0 hb).2 5 999 hcap0
  have hcap2 : 5 < extraCapacity s2 6 := by
    have ⟨hu1, _⟩ := L.write_unwrittenBlocks_bounds hval1 25 123
    have hu_s1 : s1.unwrittenBlocks = 12 := rfl
    have hu_s2 : 11 ≤ s2.unwrittenBlocks := by
      change s1.unwrittenBlocks - 1 ≤ s2.unwrittenBlocks at hu1; omega
    unfold extraCapacity; omega
  have hread5 : extraRead s2 6 hb 5 = 999 := by
    rw [(theorem2_extra_array_noninterference hval1 hb).1 25 123 5 hcap2]
    have := extraRead_extraWrite hb (s := s0) (k := 5) (k' := 5) (val := 999)
      (by decide) (by decide)
    simpa using this
  have hv25 : L.view s2 25 = 123 := by
    rw [L.view_write hval1 (by decide) (by decide)]; simp
  have hv0 : L.view s2 0 = 7 := by
    rw [L.view_write hval1 (by decide) (by decide)]
    simp only [show (0 : ℕ) ≠ 25 by decide, ↓reduceIte]
    rw [hview1 0]
    exact L.view_init 12 7 _ (by decide)
  have hlane : laneEnd 12 6 2 0 - laneStart 0 6 2 0 ≥ 24 := by decide
  refine ⟨hread5, hv25, hv0, hlane, ?_⟩
  let ms0 : MultiSetState := ⟨3, 2, 0, 0, 0⟩
  let m0 : ℕ → ℕ := fun _ => 0
  have hrep0 : MultiSetRep 6 hb ms0 m0 (fun _ => []) := by
    refine ⟨fun _ _ => List.nodup_nil, fun _ _ _ h => by simp at h,
      fun _ _ _ _ _ h => by simp at h, fun _ _ => rfl, fun _ _ _ h => by simp at h,
      fun _ _ _ hi => by simp at hi, fun _ _ hne => absurd rfl hne⟩
  obtain ⟨hns1, hnn1, _, hrep1, _, _⟩ :=
    (corollary8_multiset_correct hb ms0 m0 _ hrep0).2 1 (by decide)
      (fun o => if o = 0 then 10 else 20)
  obtain ⟨hns2, _, _, hrep2, _, _⟩ :=
    (corollary8_multiset_correct hb _ _ _ hrep1).2 1 (by rw [hns1]; decide)
      (fun o => if o = 0 then 30 else 40)
  have hit := (corollary8_multiset_correct hb _ _ _ hrep2).1 1 (by rw [hns2, hns1]; decide)
  simpa [hnn1] using hit

end Papers.arxiv_1803_09675
