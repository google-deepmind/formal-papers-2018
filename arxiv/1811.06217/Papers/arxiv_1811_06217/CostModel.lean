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

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Time-and-Space Cost Model, Merge Sort, and Binary Search

This module provides an explicit time-and-space accounting monad `TimeSpaceM` built atop
`Cslib.Algorithms.Lean.TimeM`, together with verified `O(n log n)` merge sort (reusing
`Cslib.Algorithms.Lean.TimeM.mergeSort`), `O(log n)` array binary search (`lowerBoundTS`,
`upperBoundTS`), and helper lemmas linking explicit `Nat.clog 2` bounds to Mathlib
`Asymptotics.IsBigO`.

## Main definitions

* `TimeSpaceM`: value paired with cumulative step count `time : ℕ` and peak working space
  `space : ℕ`.
* `TimeSpaceM.withSpace`: charges live caller storage across a subroutine call.
* `mergeSortTS`, `sortByX`, `sortByYDesc`: verified `O(n log n)`-time, `O(n)`-space sorts
  delegating directly to `Cslib.Algorithms.Lean.TimeM.mergeSort`.
* `lowerBoundTS`, `upperBoundTS`: verified `O(log n)`-time, `O(1)`-space binary searches on
  sorted arrays.

## Main results

* `mergeSortTS_correct`, `mergeSortTS_time`, `mergeSortTS_space`.
* `sortByX_spec`, `sortByYDesc_spec`.
* `lowerBoundTS_spec`, `lowerBoundTS_time`, `upperBoundTS_spec`, `upperBoundTS_time`.
* `isBigO_clog_log`: `(fun n : ℕ ↦ ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ)) =O[Filter.atTop]
  (fun n : ℕ ↦ Real.log n)`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Explicit time-and-space monad -/

/-- Computation returning `ret : α` while explicitly tracking cumulative step count `time`
and peak working storage `space` (in machine words / coordinates). -/
@[ext]
structure TimeSpaceM (α : Type*) where
  /-- Computed return value. -/
  ret : α
  /-- Cumulative time cost (operations, comparisons, and tree/array steps). -/
  time : ℕ
  /-- Peak space usage (simultaneously live words / stored elements). -/
  space : ℕ

namespace TimeSpaceM

/-- Project a `TimeSpaceM` computation to `Cslib.Algorithms.Lean.TimeM`. -/
@[expose] def toTimeM {α : Type*} (m : TimeSpaceM α) : Cslib.Algorithms.Lean.TimeM ℕ α :=
  ⟨m.ret, m.time⟩

/-- Lift a `Cslib.Algorithms.Lean.TimeM` computation with explicit peak space `s`. -/
@[expose] def ofTimeM {α : Type*} (m : Cslib.Algorithms.Lean.TimeM ℕ α) (s : ℕ) :
    TimeSpaceM α :=
  ⟨m.ret, m.time, s⟩

/-- Pure value with zero time and zero space. -/
@[expose] def pure {α : Type*} (a : α) : TimeSpaceM α := ⟨a, 0, 0⟩

/-- Sequential composition adding times and taking peak space. -/
@[expose] def bind {α β : Type*} (m : TimeSpaceM α) (f : α → TimeSpaceM β) : TimeSpaceM β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time, max m.space r.space⟩

/-- Account for `live` words held by the caller throughout the execution of `m`. -/
@[expose] def withSpace {α : Type*} (live : ℕ) (m : TimeSpaceM α) : TimeSpaceM α :=
  ⟨m.ret, m.time, live + m.space⟩

/-- Charge `t` units of time. -/
@[expose] def tick (t : ℕ) : TimeSpaceM PUnit := ⟨(), t, 0⟩

/-- Charge `t` units of time and `s` units of peak space. -/
@[expose] def step (t s : ℕ) : TimeSpaceM PUnit := ⟨(), t, s⟩

instance : Pure TimeSpaceM where
  pure := TimeSpaceM.pure

instance : Bind TimeSpaceM where
  bind := TimeSpaceM.bind

instance : Functor TimeSpaceM where
  map f m := ⟨f m.ret, m.time, m.space⟩

instance : Seq TimeSpaceM where
  seq f x :=
    let r := x ()
    ⟨f.ret r.ret, f.time + r.time, max f.space r.space⟩

instance : SeqLeft TimeSpaceM where
  seqLeft x y :=
    let r := y ()
    ⟨x.ret, x.time + r.time, max x.space r.space⟩

instance : SeqRight TimeSpaceM where
  seqRight x y :=
    let r := y ()
    ⟨r.ret, x.time + r.time, max x.space r.space⟩

instance : Monad TimeSpaceM where

@[simp]
theorem ret_pure {α : Type*} (a : α) : (Pure.pure a : TimeSpaceM α).ret = a := rfl

@[simp]
theorem time_pure {α : Type*} (a : α) : (Pure.pure a : TimeSpaceM α).time = 0 := rfl

@[simp]
theorem space_pure {α : Type*} (a : α) : (Pure.pure a : TimeSpaceM α).space = 0 := rfl

@[simp]
theorem ret_bind.{u} {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) :
    (m >>= f).ret = (f m.ret).ret := rfl

@[simp]
theorem time_bind.{u} {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) :
    (m >>= f).time = m.time + (f m.ret).time := rfl

@[simp]
theorem space_bind.{u} {α β : Type u} (m : TimeSpaceM α) (f : α → TimeSpaceM β) :
    (m >>= f).space = max m.space (f m.ret).space := rfl

@[simp]
theorem ret_map.{u} {α β : Type u} (f : α → β) (m : TimeSpaceM α) :
    (f <$> m).ret = f m.ret := rfl

@[simp]
theorem time_map.{u} {α β : Type u} (f : α → β) (m : TimeSpaceM α) :
    (f <$> m).time = m.time := rfl

@[simp]
theorem space_map.{u} {α β : Type u} (f : α → β) (m : TimeSpaceM α) :
    (f <$> m).space = m.space := rfl

@[simp]
theorem ret_withSpace {α : Type*} (live : ℕ) (m : TimeSpaceM α) :
    (withSpace live m).ret = m.ret := rfl

@[simp]
theorem time_withSpace {α : Type*} (live : ℕ) (m : TimeSpaceM α) :
    (withSpace live m).time = m.time := rfl

@[simp]
theorem space_withSpace {α : Type*} (live : ℕ) (m : TimeSpaceM α) :
    (withSpace live m).space = live + m.space := rfl

@[simp]
theorem ret_tick (t : ℕ) : (tick t).ret = () := rfl

@[simp]
theorem time_tick (t : ℕ) : (tick t).time = t := rfl

@[simp]
theorem space_tick (t : ℕ) : (tick t).space = 0 := rfl

@[simp]
theorem ret_step (t s : ℕ) : (step t s).ret = () := rfl

@[simp]
theorem time_step (t s : ℕ) : (step t s).time = t := rfl

@[simp]
theorem space_step (t s : ℕ) : (step t s).space = s := rfl

instance : LawfulMonad TimeSpaceM where
  map_const := rfl
  id_map _ := rfl
  seqLeft_eq _ _ := by ext <;> simp [SeqLeft.seqLeft, Seq.seq, Functor.map]
  seqRight_eq _ _ := by ext <;> simp [SeqRight.seqRight, Seq.seq, Functor.map]
  pure_seq _ _ := by ext <;> simp [Seq.seq, Pure.pure, Functor.map, TimeSpaceM.pure]
  bind_pure_comp _ _ := by
    ext <;> simp [Bind.bind, Pure.pure, Functor.map, TimeSpaceM.bind, TimeSpaceM.pure]
  bind_map _ _ := by ext <;> simp [Seq.seq, Bind.bind, Functor.map, TimeSpaceM.bind]
  pure_bind _ _ := by ext <;> simp [Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure]
  bind_assoc _ _ _ := by ext <;> simp [Bind.bind, TimeSpaceM.bind, Nat.add_assoc, max_assoc]

end TimeSpaceM

/-! ### Verified `O(n log n)`-time, `O(n)`-space sorting via Cslib MergeSort -/

/-- Merge sort in `TimeSpaceM`, delegating directly to `Cslib.Algorithms.Lean.TimeM.mergeSort`
and charging comparison time plus linear list-copy overhead and `2n + 1` working space. -/
def mergeSortTS {α : Type} [LinearOrder α] (xs : List α) : TimeSpaceM (List α) :=
  let m := Cslib.Algorithms.Lean.TimeM.mergeSort xs
  ⟨m.ret, m.time + xs.length + 1, 2 * xs.length + 1⟩

/-- `mergeSortTS` returns a sorted permutation of `xs`. -/
theorem mergeSortTS_correct {α : Type} [LinearOrder α] (xs : List α) :
    List.Pairwise (· ≤ ·) (mergeSortTS xs).ret ∧ List.Perm (mergeSortTS xs).ret xs :=
  Cslib.Algorithms.Lean.TimeM.mergeSort_correct xs

/-- `mergeSortTS` preserves length. -/
@[simp]
theorem mergeSortTS_length {α : Type} [LinearOrder α] (xs : List α) :
    (mergeSortTS xs).ret.length = xs.length :=
  (mergeSortTS_correct xs).2.length_eq

/-- Time complexity of `mergeSortTS`: at most `n * ⌈log₂ n⌉ + n + 1`. -/
theorem mergeSortTS_time {α : Type} [LinearOrder α] (xs : List α) :
    (mergeSortTS xs).time ≤ xs.length * Nat.clog 2 xs.length + xs.length + 1 := by
  have h := Cslib.Algorithms.Lean.TimeM.mergeSort_time xs
  simp only [mergeSortTS]
  omega

/-- Space complexity of `mergeSortTS`: `2 * n + 1`. -/
@[simp]
theorem mergeSortTS_space {α : Type} [LinearOrder α] (xs : List α) :
    (mergeSortTS xs).space = 2 * xs.length + 1 := by
  simp [mergeSortTS]

/-- Sort points in `ℝ × ℝ` by nondecreasing `x`-coordinate (tie-breaking by `y`) in
`O(n log n)` time and `O(n)` space. -/
noncomputable def sortByX (pts : List (ℝ × ℝ)) : TimeSpaceM (List (ℝ × ℝ)) := do
  let tagged : List (ℝ ×ₗ ℝ) := pts.map toLex
  TimeSpaceM.step (pts.length + 1) (2 * pts.length + 1)
  let sorted ← TimeSpaceM.withSpace pts.length (mergeSortTS tagged)
  TimeSpaceM.step (pts.length + 1) (2 * pts.length + 1)
  return sorted.map ofLex

/-- Sort points in `ℝ × ℝ` by nonincreasing `y`-coordinate (tie-breaking by `x`) in
`O(n log n)` time and `O(n)` space. -/
noncomputable def sortByYDesc (pts : List (ℝ × ℝ)) : TimeSpaceM (List (ℝ × ℝ)) := do
  let tagged : List (ℝᵒᵈ ×ₗ ℝ) := pts.map (fun p => toLex (OrderDual.toDual p.2, p.1))
  TimeSpaceM.step (pts.length + 1) (2 * pts.length + 1)
  let sorted ← TimeSpaceM.withSpace pts.length (mergeSortTS tagged)
  TimeSpaceM.step (pts.length + 1) (2 * pts.length + 1)
  return sorted.map (fun q => ((ofLex q).2, OrderDual.ofDual (ofLex q).1))

/-- Sort points in `ℝ × ℝ` by nondecreasing `y`-coordinate (tie-breaking by `x`) in
`O(n log n)` time and `O(n)` space. -/
noncomputable def sortByY (pts : List (ℝ × ℝ)) : TimeSpaceM (List (ℝ × ℝ)) := do
  let tagged : List (ℝ ×ₗ ℝ) := pts.map (fun p => toLex (p.2, p.1))
  TimeSpaceM.step (pts.length + 1) (2 * pts.length + 1)
  let sorted ← TimeSpaceM.withSpace pts.length (mergeSortTS tagged)
  TimeSpaceM.step (pts.length + 1) (2 * pts.length + 1)
  return sorted.map (fun q => ((ofLex q).2, (ofLex q).1))

/-- `sortByX` returns a permutation of `pts` sorted in nondecreasing `x`-order. -/
theorem sortByX_spec (pts : List (ℝ × ℝ)) :
    List.Pairwise (fun p q => p.1 ≤ q.1) (sortByX pts).ret ∧
      List.Perm (sortByX pts).ret pts := by
  have h := mergeSortTS_correct (pts.map toLex)
  have hret : (sortByX pts).ret = (mergeSortTS (pts.map toLex)).ret.map ofLex := by
    simp [sortByX]
  rw [hret]
  constructor
  · have hp : List.Pairwise (· ≤ ·) (mergeSortTS (pts.map toLex)).ret := h.1
    rw [List.pairwise_map]
    exact hp.imp (fun {a b} hab => by
      rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq)
  · have hperm : List.Perm (((mergeSortTS (pts.map toLex)).ret).map ofLex)
        ((pts.map toLex).map ofLex) := h.2.map ofLex
    simpa [List.map_map, Function.comp_def] using hperm

/-- `sortByX` time bound: `≤ n * ⌈log₂ n⌉ + 3n + 3`. -/
theorem sortByX_time (pts : List (ℝ × ℝ)) :
    (sortByX pts).time ≤ pts.length * Nat.clog 2 pts.length + 3 * pts.length + 3 := by
  have h := mergeSortTS_time (pts.map toLex)
  simp only [List.length_map] at h
  simp only [sortByX, Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure,
    TimeSpaceM.step, TimeSpaceM.withSpace]
  omega

/-- `sortByX` space bound: `≤ 3n + 1`. -/
theorem sortByX_space (pts : List (ℝ × ℝ)) :
    (sortByX pts).space ≤ 3 * pts.length + 1 := by
  simp only [sortByX, Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure,
    TimeSpaceM.step, TimeSpaceM.withSpace, mergeSortTS_space, List.length_map]
  omega

/-- `sortByYDesc` returns a permutation of `pts` sorted in nonincreasing `y`-order. -/
theorem sortByYDesc_spec (pts : List (ℝ × ℝ)) :
    List.Pairwise (fun p q => q.2 ≤ p.2) (sortByYDesc pts).ret ∧
      List.Perm (sortByYDesc pts).ret pts := by
  let f : ℝ × ℝ → ℝᵒᵈ ×ₗ ℝ := fun p => toLex (OrderDual.toDual p.2, p.1)
  let g : ℝᵒᵈ ×ₗ ℝ → ℝ × ℝ := fun q => ((ofLex q).2, OrderDual.ofDual (ofLex q).1)
  have h := mergeSortTS_correct (pts.map f)
  have hret : (sortByYDesc pts).ret = (mergeSortTS (pts.map f)).ret.map g := by
    simp [sortByYDesc, f, g]
  rw [hret]
  constructor
  · have hp : List.Pairwise (· ≤ ·) (mergeSortTS (pts.map f)).ret := h.1
    rw [List.pairwise_map]
    exact hp.imp (fun {a b} hab => by
      rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, _⟩
      · exact le_of_lt (show OrderDual.ofDual (ofLex b).1 < OrderDual.ofDual (ofLex a).1 from hlt)
      · exact le_of_eq (congrArg OrderDual.ofDual heq).symm)
  · have hperm : List.Perm (((mergeSortTS (pts.map f)).ret).map g) ((pts.map f).map g) :=
      h.2.map g
    simpa [f, g, List.map_map, Function.comp_def] using hperm

/-- `sortByYDesc` time bound: `≤ n * ⌈log₂ n⌉ + 3n + 3`. -/
theorem sortByYDesc_time (pts : List (ℝ × ℝ)) :
    (sortByYDesc pts).time ≤ pts.length * Nat.clog 2 pts.length + 3 * pts.length + 3 := by
  have h := mergeSortTS_time (pts.map (fun p => toLex (OrderDual.toDual p.2, p.1)))
  simp only [List.length_map] at h
  simp only [sortByYDesc, Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure,
    TimeSpaceM.step, TimeSpaceM.withSpace]
  omega

/-- `sortByYDesc` space bound: `≤ 3n + 1`. -/
theorem sortByYDesc_space (pts : List (ℝ × ℝ)) :
    (sortByYDesc pts).space ≤ 3 * pts.length + 1 := by
  simp only [sortByYDesc, Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure,
    TimeSpaceM.step, TimeSpaceM.withSpace, mergeSortTS_space, List.length_map]
  omega

/-- `sortByY` returns a permutation of `pts` sorted in nondecreasing `y`-order. -/
theorem sortByY_spec (pts : List (ℝ × ℝ)) :
    List.Pairwise (fun p q => p.2 ≤ q.2) (sortByY pts).ret ∧
      List.Perm (sortByY pts).ret pts := by
  let f : ℝ × ℝ → ℝ ×ₗ ℝ := fun p => toLex (p.2, p.1)
  let g : ℝ ×ₗ ℝ → ℝ × ℝ := fun q => ((ofLex q).2, (ofLex q).1)
  have h := mergeSortTS_correct (pts.map f)
  have hret : (sortByY pts).ret = (mergeSortTS (pts.map f)).ret.map g := by
    simp [sortByY, f, g]
  rw [hret]
  constructor
  · have hp : List.Pairwise (· ≤ ·) (mergeSortTS (pts.map f)).ret := h.1
    rw [List.pairwise_map]
    exact hp.imp (fun {a b} hab => by
      rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq)
  · have hperm : List.Perm (((mergeSortTS (pts.map f)).ret).map g) ((pts.map f).map g) :=
      h.2.map g
    simpa [f, g, List.map_map, Function.comp_def] using hperm

/-- `sortByY` time bound: `≤ n * ⌈log₂ n⌉ + 3n + 3`. -/
theorem sortByY_time (pts : List (ℝ × ℝ)) :
    (sortByY pts).time ≤ pts.length * Nat.clog 2 pts.length + 3 * pts.length + 3 := by
  have h := mergeSortTS_time (pts.map (fun p => toLex (p.2, p.1)))
  simp only [List.length_map] at h
  simp only [sortByY, Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure,
    TimeSpaceM.step, TimeSpaceM.withSpace]
  omega

/-- `sortByY` space bound: `≤ 3n + 1`. -/
theorem sortByY_space (pts : List (ℝ × ℝ)) :
    (sortByY pts).space ≤ 3 * pts.length + 1 := by
  simp only [sortByY, Bind.bind, Pure.pure, TimeSpaceM.bind, TimeSpaceM.pure,
    TimeSpaceM.step, TimeSpaceM.withSpace, mergeSortTS_space, List.length_map]
  omega

/-! ### Verified `O(log n)`-time, `O(1)`-space binary search on monotone predicates -/

/-- Binary search loop finding the smallest index in `[lo, hi]` satisfying a monotone Boolean
predicate `pred : ℕ → Bool` (with convention `pred hi = true`). -/
def binSearchLoop (pred : ℕ → Bool) (lo hi : ℕ) : TimeSpaceM ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if pred mid then
      do
        TimeSpaceM.step 1 1
        binSearchLoop pred lo mid
    else
      do
        TimeSpaceM.step 1 1
        binSearchLoop pred (mid + 1) hi
  else
    ⟨lo, 1, 1⟩
termination_by hi - lo

/-- `binSearchLoop` returns an index in `[lo, hi]`. -/
theorem binSearchLoop_bounds (pred : ℕ → Bool) (lo hi : ℕ) (hle : lo ≤ hi) :
    lo ≤ (binSearchLoop pred lo hi).ret ∧ (binSearchLoop pred lo hi).ret ≤ hi := by
  fun_induction binSearchLoop pred lo hi with
  | case1 lo hi hlt mid hpred ih =>
    have h1 := ih (by omega)
    simp only [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step]
    omega
  | case2 lo hi hlt mid hpred ih =>
    have h1 := ih (by omega)
    simp only [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step]
    omega
  | case3 lo hi hnot =>
    simp only
    omega

/-- Exact specification of `binSearchLoop` for any monotone predicate `pred` on `[lo, hi)`. -/
theorem binSearchLoop_spec (pred : ℕ → Bool) (lo hi : ℕ) (hle : lo ≤ hi)
    (hmono : ∀ i j, lo ≤ i → i ≤ j → j < hi → pred i = true → pred j = true) :
    (∀ i, lo ≤ i → i < (binSearchLoop pred lo hi).ret → pred i = false) ∧
    (∀ i, (binSearchLoop pred lo hi).ret ≤ i → i < hi → pred i = true) := by
  fun_induction binSearchLoop pred lo hi with
  | case1 lo hi hlt mid hpred ih =>
    have hmidLt : mid < hi := by omega
    have hih := ih (by omega) (fun i j hi1 hij hj => hmono i j hi1 hij (by omega))
    simp only [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step]
    refine ⟨hih.1, fun i hi1 hi2 => ?_⟩
    by_cases hleMid : i < mid
    · exact hih.2 i hi1 hleMid
    · exact hmono mid i (by omega) (by omega) hi2 hpred
  | case2 lo hi hlt mid hpred ih =>
    have hmidLt : mid < hi := by omega
    have hih := ih (by omega) (fun i j hi1 hij hj => hmono i j (by omega) hij hj)
    simp only [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step]
    refine ⟨fun i hi1 hi2 => ?_, hih.2⟩
    by_cases hleMid : i ≤ mid
    · cases hpi : pred i
      · rfl
      · exfalso
        have htrue : pred mid = true := hmono i mid hi1 hleMid hmidLt hpi
        exact hpred htrue
    · exact hih.1 i (by omega) hi2
  | case3 lo hi hnot =>
    have heq : lo = hi := by omega
    subst heq
    simp only
    constructor <;> intro i h1 h2 <;> omega

/-- Time complexity of `binSearchLoop`: at most `Nat.clog 2 (hi - lo + 1) + 1`. -/
theorem binSearchLoop_time (pred : ℕ → Bool) (lo hi : ℕ) :
    (binSearchLoop pred lo hi).time ≤ Nat.clog 2 (hi - lo + 1) + 1 := by
  fun_induction binSearchLoop pred lo hi with
  | case1 lo hi hlt mid hpred ih =>
    simp only [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step]
    have hd : hi - lo + 1 ≥ 2 := by omega
    have hhalf : mid - lo + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
    have hclog : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 := by
      calc Nat.clog 2 (mid - lo + 1)
          ≤ Nat.clog 2 ((hi - lo + 1 + 1) / 2) := Nat.clog_monotone 2 hhalf
        _ ≤ Nat.clog 2 (hi - lo + 1) - 1 := Cslib.Algorithms.Lean.TimeM.clog2_half_le _
    have hpos : 1 ≤ Nat.clog 2 (hi - lo + 1) := by
      have : Nat.clog 2 2 ≤ Nat.clog 2 (hi - lo + 1) := Nat.clog_monotone 2 hd
      have h2 : Nat.clog 2 2 = 1 := by decide
      omega
    omega
  | case2 lo hi hlt mid hpred ih =>
    simp only [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step]
    have hd : hi - lo + 1 ≥ 2 := by omega
    have hhalf : hi - (mid + 1) + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
    have hclog : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 := by
      calc Nat.clog 2 (hi - (mid + 1) + 1)
          ≤ Nat.clog 2 ((hi - lo + 1 + 1) / 2) := Nat.clog_monotone 2 hhalf
        _ ≤ Nat.clog 2 (hi - lo + 1) - 1 := Cslib.Algorithms.Lean.TimeM.clog2_half_le _
    have hpos : 1 ≤ Nat.clog 2 (hi - lo + 1) := by
      have : Nat.clog 2 2 ≤ Nat.clog 2 (hi - lo + 1) := Nat.clog_monotone 2 hd
      have h2 : Nat.clog 2 2 = 1 := by decide
      omega
    omega
  | case3 lo hi hnot =>
    simp only
    omega

/-- Space complexity of `binSearchLoop`: constant `1`. -/
theorem binSearchLoop_space (pred : ℕ → Bool) (lo hi : ℕ) :
    (binSearchLoop pred lo hi).space = 1 := by
  fun_induction binSearchLoop pred lo hi with
  | case1 _ _ _ _ _ ih => simp [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step, ih]
  | case2 _ _ _ _ _ ih => simp [Bind.bind, TimeSpaceM.bind, TimeSpaceM.step, ih]
  | case3 _ _ _ => rfl

/-- First index `k ≤ arr.size` with `x ≤ arr[k]` in a sorted array `arr` (`O(log n)` time,
`O(1)` space). -/
def lowerBoundTS {α : Type*} [LinearOrder α] (arr : Array α) (x : α) : TimeSpaceM ℕ :=
  binSearchLoop (fun i => if h : i < arr.size then decide (x ≤ arr[i]) else true) 0 arr.size

/-- First index `k ≤ arr.size` with `x < arr[k]` in a sorted array `arr` (`O(log n)` time,
`O(1)` space). -/
def upperBoundTS {α : Type*} [LinearOrder α] (arr : Array α) (x : α) : TimeSpaceM ℕ :=
  binSearchLoop (fun i => if h : i < arr.size then decide (x < arr[i]) else true) 0 arr.size

/-- Correctness of `lowerBoundTS` on a sorted array. -/
theorem lowerBoundTS_spec {α : Type*} [LinearOrder α] (arr : Array α)
    (hsort : ∀ i j (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j]) (x : α) :
    (lowerBoundTS arr x).ret ≤ arr.size ∧
    (∀ i (hi : i < arr.size), i < (lowerBoundTS arr x).ret → arr[i] < x) ∧
    (∀ i (hi : i < arr.size), (lowerBoundTS arr x).ret ≤ i → x ≤ arr[i]) := by
  let pred : ℕ → Bool := fun i => if h : i < arr.size then decide (x ≤ arr[i]) else true
  have hmono : ∀ i j, 0 ≤ i → i ≤ j → j < arr.size → pred i = true → pred j = true := by
    intro i j _ hij hj hpi
    have hi : i < arr.size := lt_of_le_of_lt hij hj
    simp only [pred, hi, hj, ↓reduceDIte, decide_eq_true_eq] at hpi ⊢
    exact le_trans hpi (hsort i j hi hj hij)
  have hb := binSearchLoop_bounds pred 0 arr.size (Nat.zero_le _)
  have hs := binSearchLoop_spec pred 0 arr.size (Nat.zero_le _) hmono
  refine ⟨hb.2, ?_, ?_⟩
  · intro i hi hlt
    have hf := hs.1 i (Nat.zero_le _) hlt
    simp only [pred, hi, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hf
    exact hf
  · intro i hi hle
    have ht := hs.2 i hle hi
    simp only [pred, hi, ↓reduceDIte, decide_eq_true_eq] at ht
    exact ht

/-- Time bound for `lowerBoundTS`: `≤ Nat.clog 2 (arr.size + 1) + 1`. -/
theorem lowerBoundTS_time {α : Type*} [LinearOrder α] (arr : Array α) (x : α) :
    (lowerBoundTS arr x).time ≤ Nat.clog 2 (arr.size + 1) + 1 := by
  simpa [lowerBoundTS] using binSearchLoop_time
    (fun i => if h : i < arr.size then decide (x ≤ arr[i]) else true) 0 arr.size

/-- Space bound for `lowerBoundTS`: `1`. -/
theorem lowerBoundTS_space {α : Type*} [LinearOrder α] (arr : Array α) (x : α) :
    (lowerBoundTS arr x).space = 1 :=
  binSearchLoop_space _ 0 arr.size

/-- Correctness of `upperBoundTS` on a sorted array. -/
theorem upperBoundTS_spec {α : Type*} [LinearOrder α] (arr : Array α)
    (hsort : ∀ i j (hi : i < arr.size) (hj : j < arr.size), i ≤ j → arr[i] ≤ arr[j]) (x : α) :
    (upperBoundTS arr x).ret ≤ arr.size ∧
    (∀ i (hi : i < arr.size), i < (upperBoundTS arr x).ret → arr[i] ≤ x) ∧
    (∀ i (hi : i < arr.size), (upperBoundTS arr x).ret ≤ i → x < arr[i]) := by
  let pred : ℕ → Bool := fun i => if h : i < arr.size then decide (x < arr[i]) else true
  have hmono : ∀ i j, 0 ≤ i → i ≤ j → j < arr.size → pred i = true → pred j = true := by
    intro i j _ hij hj hpi
    have hi : i < arr.size := lt_of_le_of_lt hij hj
    simp only [pred, hi, hj, ↓reduceDIte, decide_eq_true_eq] at hpi ⊢
    exact lt_of_lt_of_le hpi (hsort i j hi hj hij)
  have hb := binSearchLoop_bounds pred 0 arr.size (Nat.zero_le _)
  have hs := binSearchLoop_spec pred 0 arr.size (Nat.zero_le _) hmono
  refine ⟨hb.2, ?_, ?_⟩
  · intro i hi hlt
    have hf := hs.1 i (Nat.zero_le _) hlt
    simp only [pred, hi, ↓reduceDIte, decide_eq_false_iff_not, not_lt] at hf
    exact hf
  · intro i hi hle
    have ht := hs.2 i hle hi
    simp only [pred, hi, ↓reduceDIte, decide_eq_true_eq] at ht
    exact ht

/-- Time bound for `upperBoundTS`: `≤ Nat.clog 2 (arr.size + 1) + 1`. -/
theorem upperBoundTS_time {α : Type*} [LinearOrder α] (arr : Array α) (x : α) :
    (upperBoundTS arr x).time ≤ Nat.clog 2 (arr.size + 1) + 1 := by
  simpa [upperBoundTS] using binSearchLoop_time
    (fun i => if h : i < arr.size then decide (x < arr[i]) else true) 0 arr.size

/-- Space bound for `upperBoundTS`: `1`. -/
theorem upperBoundTS_space {α : Type*} [LinearOrder α] (arr : Array α) (x : α) :
    (upperBoundTS arr x).space = 1 :=
  binSearchLoop_space _ 0 arr.size

/-! ### Asymptotic `IsBigO` bridge from `Nat.clog 2` to `Real.log` -/

/-- `Nat.clog 2 (n + 1) + 1 = O(Real.log n)` as `n → ∞`. -/
theorem isBigO_clog_log :
    (fun n : ℕ => ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hlogn_pos)]
  -- `Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 2` and `2 ^ Nat.log 2 n ≤ n`
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    have : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast this
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow
    rwa [Real.log_pow] at h1
  have hclog_le : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 2 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by ring
    omega
  have hcast : ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) + 3 := by
    exact_mod_cast (by omega : Nat.clog 2 (n + 1) + 1 ≤ Nat.log 2 n + 3)
  have hmul : ((Nat.log 2 n : ℝ) + 3) * Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
    linarith
  have hdiv : ((Nat.log 2 n : ℝ) + 3) ≤ 4 / Real.log 2 * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact hmul
  linarith

end Papers.arxiv_1811_06217
