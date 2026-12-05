module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Lattice

/-!
# Worst-Case $O(1)$ Max-Queue (Lemma 3 / Tarjan's Deque with Max)

This module implements a purely functional real-time max-queue (`MaxQueue α`) supporting
`pushBack`, `popFront`, and `getMax` in **worst-case $O(1)$ time** (`TimeM ℕ`), formalizing
Lemma 3 (`\label{lem:deque}`, `main.tex:415-419`) of Gawrychowski, Manea, and Serafin,
"Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

The construction augments the Hood–Melville real-time FIFO queue with suffix/prefix maxima on both
the front and rear stacks plus a cached `oldRearMax` for the frozen rear list during incremental
rotation.

## Main definitions

* `Papers.arxiv_1810_07422.optMax`, `listMax?`: maximum of a list in `Option α`.
* `Papers.arxiv_1810_07422.MaxStack`: stack with $O(1)$ running maximum.
* `Papers.arxiv_1810_07422.MaxQueue`: real-time max-queue data structure.
* `Papers.arxiv_1810_07422.MaxQueue.empty`, `MaxQueue.pushBack`, `MaxQueue.popFront`,
  `MaxQueue.getMax`: $O(1)$-time operations in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main results

* `Papers.arxiv_1810_07422.MaxQueue.valid_empty`: the empty queue is valid and represents `[]`.
* `Papers.arxiv_1810_07422.MaxQueue.pushBack_spec`: `pushBack` appends to the back, preserves
  validity, and runs in at most `5` ticks worst-case.
* `Papers.arxiv_1810_07422.MaxQueue.popFront_spec`: `popFront` removes from the front, preserves
  validity, and runs in at most `5` ticks worst-case.
* `Papers.arxiv_1810_07422.MaxQueue.getMax_spec`: `getMax` returns `listMax? q.toList` in `1`
  tick worst-case.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section ListMax

variable {α : Type*} [LinearOrder α]

/-- Maximum of two `Option α` values (`none` acts as `-∞`). -/
@[expose] def optMax (a b : Option α) : Option α :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (max x y)

@[simp] theorem optMax_none_left (b : Option α) : optMax none b = b := rfl

@[simp] theorem optMax_none_right (a : Option α) : optMax a none = a := by
  cases a <;> rfl

@[simp] theorem optMax_some_some (x y : α) : optMax (some x) (some y) = some (max x y) := rfl

theorem optMax_assoc (a b c : Option α) : optMax (optMax a b) c = optMax a (optMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [max_assoc]

theorem optMax_comm (a b : Option α) : optMax a b = optMax b a := by
  cases a <;> cases b <;> simp [max_comm]

/-- Maximum element of a list (`none` iff the list is empty). -/
@[expose] def listMax? : List α → Option α
  | [] => none
  | x :: xs => optMax (some x) (listMax? xs)

@[simp] theorem listMax?_nil : listMax? ([] : List α) = none := rfl

@[simp] theorem listMax?_cons (x : α) (xs : List α) :
    listMax? (x :: xs) = optMax (some x) (listMax? xs) := rfl

theorem listMax?_append (xs ys : List α) :
    listMax? (xs ++ ys) = optMax (listMax? xs) (listMax? ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, optMax_assoc]

theorem listMax?_reverse (xs : List α) : listMax? xs.reverse = listMax? xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, listMax?_append, ih, listMax?_cons, listMax?_cons, listMax?_nil,
      optMax_none_right, optMax_comm]

theorem listMax?_eq_none_iff {xs : List α} : listMax? xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons x xs =>
    simp only [listMax?_cons, reduceCtorEq, iff_false]
    cases listMax? xs <;> simp

theorem listMax?_eq_some_iff {xs : List α} {m : α} :
    listMax? xs = some m ↔ m ∈ xs ∧ ∀ x ∈ xs, x ≤ m := by
  induction xs generalizing m with
  | nil => simp
  | cons y ys ih =>
    cases h : listMax? ys with
    | none =>
      have hnil : ys = [] := listMax?_eq_none_iff.mp h
      subst hnil
      simp only [listMax?_cons, listMax?_nil, optMax_none_right, Option.some.injEq,
        List.mem_singleton, forall_eq]
      exact ⟨fun h1 => ⟨h1.symm, h1.le⟩, fun h1 => h1.1.symm⟩
    | some m' =>
      have ⟨hm'mem, hm'ge⟩ := (ih (m := m')).mp h
      simp only [listMax?_cons, h, optMax_some_some, Option.some.injEq, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · intro heq
        subst heq
        refine ⟨?_, le_max_left _ _, fun x hx => le_trans (hm'ge x hx) (le_max_right _ _)⟩
        rcases le_total y m' with hle | hle
        · exact .inr (by rwa [max_eq_right hle])
        · exact .inl (max_eq_left hle)
      · rintro ⟨rfl | hmem, hy, hys⟩
        · exact max_eq_left (hys m' hm'mem)
        · exact le_antisymm (max_le hy (hys m' hm'mem))
            (le_trans (hm'ge m hmem) (le_max_right _ _))

end ListMax

section MaxStack

variable {α : Type*} [LinearOrder α]

/-- A stack storing `(element, running_max)` pairs for $O(1)$ `push`, `pop`, and `max?`. -/
abbrev MaxStack (α : Type*) := List (α × α)

/-- Underlying list of elements in a `MaxStack`. -/
@[expose] def maxStackToList (s : MaxStack α) : List α := s.map Prod.fst

/-- Current maximum of a `MaxStack` in $O(1)$ time. -/
@[expose] def maxStackMax? : MaxStack α → Option α
  | [] => none
  | (_, m) :: _ => some m

/-- Push an element onto a `MaxStack` in $O(1)$ time. -/
@[expose] def maxStackPush (x : α) (s : MaxStack α) : MaxStack α :=
  let m := match maxStackMax? s with
    | none => x
    | some m₀ => max x m₀
  (x, m) :: s

/-- Validity invariant of a `MaxStack`: every node caches the exact suffix maximum. -/
def MaxStackValid : MaxStack α → Prop
  | [] => True
  | (x, m) :: t => MaxStackValid t ∧ some m = listMax? (x :: maxStackToList t)

theorem maxStackValid_nil : MaxStackValid ([] : MaxStack α) := trivial

theorem maxStackMax?_eq_listMax? {s : MaxStack α} (hs : MaxStackValid s) :
    maxStackMax? s = listMax? (maxStackToList s) := by
  cases s with
  | nil => rfl
  | cons p t =>
    rcases p with ⟨x, m⟩
    exact hs.2

theorem maxStackValid_tail {s : MaxStack α} (hs : MaxStackValid s) : MaxStackValid s.tail := by
  cases s with
  | nil => trivial
  | cons p t => exact hs.1

omit [LinearOrder α] in
@[simp] theorem maxStackToList_nil : maxStackToList ([] : MaxStack α) = [] := rfl

omit [LinearOrder α] in
@[simp] theorem maxStackToList_cons (p : α × α) (t : MaxStack α) :
    maxStackToList (p :: t) = p.1 :: maxStackToList t := rfl

@[simp] theorem maxStackToList_push (x : α) (s : MaxStack α) :
    maxStackToList (maxStackPush x s) = x :: maxStackToList s := rfl

theorem maxStackValid_push {x : α} {s : MaxStack α} (hs : MaxStackValid s) :
    MaxStackValid (maxStackPush x s) := by
  refine ⟨hs, ?_⟩
  rw [listMax?_cons, ← maxStackMax?_eq_listMax? hs]
  cases maxStackMax? s <;> rfl

omit [LinearOrder α] in
@[simp] theorem length_maxStackToList (s : MaxStack α) : (maxStackToList s).length = s.length := by
  simp [maxStackToList]

end MaxStack

section RealTimeMaxQueue

variable {α : Type*} [LinearOrder α]

/-- Incremental Hood–Melville rotation state augmented with a cached `oldRearMax`. -/
inductive RotState (α : Type*) where
  | idle
  | reversing (ok : ℕ) (f f' r : List α) (r' : MaxStack α) (oldRearMax : Option α)
  | appending (ok : ℕ) (f' : List α) (r' : MaxStack α) (oldRearMax : Option α)
  | done (newFront : MaxStack α)

/-- Cached maximum of the frozen old rear during rotation (`none` when idle/done). -/
@[expose] def RotState.oldRearMax? : RotState α → Option α
  | .idle => none
  | .reversing _ _ _ _ _ m => m
  | .appending _ _ _ m => m
  | .done _ => none

/-- Remaining rotation steps to reach `done`. -/
@[expose] def RotState.steps : RotState α → ℕ
  | .idle => 0
  | .reversing ok f _ _ _ _ => f.length + 1 + ok
  | .appending ok _ _ _ => ok
  | .done _ => 0

/-- Target front list being built by a non-idle rotation state. -/
@[expose] def RotState.target : RotState α → List α
  | .idle => []
  | .reversing ok f f' r r' _ =>
      (f'.reverse ++ f).drop (f'.length + f.length - ok) ++ (r.reverse ++ maxStackToList r')
  | .appending ok f' r' _ => (f'.take ok).reverse ++ maxStackToList r'
  | .done nf => maxStackToList nf

/-- Execute a single $O(1)$ incremental rotation step. -/
@[expose] def RotState.exec : RotState α → RotState α
  | .reversing ok (x :: f) f' (y :: r) r' m =>
      .reversing ok f (x :: f') r (maxStackPush y r') m
  | .reversing ok [] f' [y] r' m =>
      if ok = 0 then .done (maxStackPush y r') else .appending ok f' (maxStackPush y r') m
  | .appending (ok + 1) (x :: f') r' m =>
      if ok = 0 then .done (maxStackPush x r') else .appending ok f' (maxStackPush x r') m
  | .appending 0 _ r' _ => .done r'
  | s => s

/-- Adjust rotation state when one element is popped from the live front. -/
@[expose] def RotState.invalidate : RotState α → RotState α
  | .reversing (ok + 1) f f' r r' m => .reversing ok f f' r r' m
  | .appending (ok + 1) f' r' m =>
      if ok = 0 then .done r' else .appending ok f' r' m
  | .done (_ :: nf) => .done nf
  | s => s

/-- Internal invariant of a rotation state given the current live `front` list and frozen
`oldRear` list. -/
def RotState.ValidFor (frontList oldRear : List α) : RotState α → Prop
  | .idle => oldRear = []
  | .reversing ok f f' r r' m =>
      r.length = f.length + 1 ∧
      ok = frontList.length ∧
      ok ≤ f'.length + f.length ∧
      (f'.reverse ++ f).drop (f'.length + f.length - ok) = frontList ∧
      r.reverse ++ maxStackToList r' = oldRear ∧
      MaxStackValid r' ∧
      m = listMax? oldRear
  | .appending ok f' r' m =>
      0 < ok ∧
      ok ≤ f'.length ∧
      (f'.take ok).reverse ++ maxStackToList r' = frontList ++ oldRear ∧
      MaxStackValid r' ∧
      m = listMax? oldRear ∧
      optMax (listMax? frontList) m = listMax? (frontList ++ oldRear)
  | .done nf =>
      MaxStackValid nf ∧ maxStackToList nf = frontList ++ oldRear

private theorem drop_succ_eq_tail_drop {β : Type*} (l : List β) (k : ℕ) :
    l.drop (k + 1) = (l.drop k).tail := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' => exact ih k'

private theorem reverse_take_eq_drop_reverse {β : Type*} (l : List β) (k : ℕ) :
    (l.take k).reverse = l.reverse.drop (l.length - k) := by
  have h1 : l.reverse = (l.drop k).reverse ++ (l.take k).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hlen : (l.drop k).reverse.length = l.length - k := by simp
  rw [h1, ← hlen, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]

private theorem tail_reverse_take_succ {β : Type*} (l : List β) (k : ℕ) (hk : k + 1 ≤ l.length) :
    ((l.take (k + 1)).reverse).tail = (l.take k).reverse := by
  rw [reverse_take_eq_drop_reverse l (k + 1), reverse_take_eq_drop_reverse l k]
  have hsub : l.length - k = (l.length - (k + 1)) + 1 := by omega
  rw [hsub, drop_succ_eq_tail_drop]

private theorem RotState.validFor_exec {frontList oldRear : List α} {s : RotState α}
    (hs : s.ValidFor frontList oldRear) :
    s.exec.ValidFor frontList oldRear ∧
      (s.steps > 0 → s.exec.steps + 1 ≤ s.steps) ∧
      (s.steps = 0 → s.exec = s) := by
  cases s with
  | idle => exact ⟨hs, by simp [RotState.steps], fun _ => rfl⟩
  | done nf => exact ⟨hs, by simp [RotState.steps], fun _ => rfl⟩
  | reversing ok f f' r r' m =>
    rcases hs with ⟨hrlen, hok, hokle, hdrop, hrear, hr'v, hm⟩
    cases f with
    | nil =>
      cases r with
      | nil => simp at hrlen
      | cons y rtail =>
        cases rtail with
        | cons z zs => simp at hrlen
        | nil =>
          simp only [RotState.exec]
          have hpush_valid : MaxStackValid (maxStackPush y r') := maxStackValid_push hr'v
          have hpush_list : maxStackToList (maxStackPush y r') = oldRear := by
            simpa [maxStackToList_push] using hrear
          by_cases hok0 : ok = 0
          · subst hok0
            simp only [ite_true, RotState.ValidFor, RotState.steps]
            have hf_nil : frontList = [] := List.eq_nil_of_length_eq_zero hok.symm
            refine ⟨⟨hpush_valid, by simpa [hf_nil] using hpush_list⟩, by omega, by simp⟩
          · simp only [hok0, ite_false, RotState.ValidFor, RotState.steps]
            have hrev : (f'.take ok).reverse = frontList := by
              rw [reverse_take_eq_drop_reverse f' ok]
              simpa using hdrop
            refine ⟨⟨by omega, by simpa using hokle, by rw [hrev, hpush_list], hpush_valid, hm,
              by rw [listMax?_append, hm]⟩, by simp; omega, by simp⟩
    | cons x ft =>
      cases r with
      | nil => simp at hrlen
      | cons y rt =>
        simp only [RotState.exec, RotState.ValidFor, RotState.steps]
        have happ : (x :: f').reverse ++ ft = f'.reverse ++ (x :: ft) := by simp
        have hlen_eq : (x :: f').length + ft.length = f'.length + (x :: ft).length := by
          simp; omega
        have hrear' : rt.reverse ++ maxStackToList (maxStackPush y r') = oldRear := by
          simpa [maxStackToList_push, List.append_assoc] using hrear
        refine ⟨⟨by simp at hrlen; omega, hok, by omega, ?_, hrear', maxStackValid_push hr'v, hm⟩,
          by simp; omega, by simp⟩
        rw [happ, hlen_eq]
        exact hdrop
  | appending ok f' r' m =>
    rcases hs with ⟨hokpos, hokle, htarget, hr'v, hm, hmax⟩
    cases ok with
    | zero => omega
    | succ ok' =>
      cases f' with
      | nil => simp at hokle
      | cons x ft =>
        simp only [RotState.exec]
        have hpush_valid : MaxStackValid (maxStackPush x r') := maxStackValid_push hr'v
        have htarget' : (ft.take ok').reverse ++ maxStackToList (maxStackPush x r') =
            frontList ++ oldRear := by
          simpa [maxStackToList_push, List.take_succ_cons, List.reverse_cons,
            List.append_assoc] using htarget
        by_cases hok0 : ok' = 0
        · subst hok0
          simp only [ite_true, RotState.ValidFor, RotState.steps]
          refine ⟨⟨hpush_valid, by simpa using htarget'⟩, by omega, by omega⟩
        · simp only [hok0, ite_false, RotState.ValidFor, RotState.steps]
          refine ⟨⟨by omega, by simp at hokle; omega, htarget', hpush_valid, hm, hmax⟩,
            by omega, by omega⟩

private theorem RotState.validFor_invalidate {x : α} {ft oldRear : List α} {s : RotState α}
    (hs : s.ValidFor (x :: ft) oldRear) :
    s.invalidate.ValidFor ft oldRear ∧ s.invalidate.steps ≤ s.steps := by
  cases s with
  | idle => exact ⟨hs, le_rfl⟩
  | done nf =>
    rcases hs with ⟨hnfv, hnfl⟩
    cases nf with
    | nil => simp [maxStackToList] at hnfl
    | cons p nft =>
      simp only [RotState.invalidate, RotState.ValidFor, RotState.steps]
      refine ⟨⟨hnfv.1, ?_⟩, le_rfl⟩
      have := congrArg List.tail hnfl
      simpa [maxStackToList] using this
  | reversing ok f f' r r' m =>
    rcases hs with ⟨hrlen, hok, hokle, hdrop, hrear, hr'v, hm⟩
    cases ok with
    | zero => simp at hok
    | succ ok' =>
      simp only [RotState.invalidate, RotState.ValidFor, RotState.steps]
      have hok' : ok' = ft.length := by simp at hok; omega
      have hdrop' : (f'.reverse ++ f).drop (f'.length + f.length - ok') = ft := by
        have hsub : f'.length + f.length - ok' = (f'.length + f.length - (ok' + 1)) + 1 := by
          omega
        rw [hsub, drop_succ_eq_tail_drop, hdrop]
        rfl
      exact ⟨⟨hrlen, hok', by omega, hdrop', hrear, hr'v, hm⟩, by omega⟩
  | appending ok f' r' m =>
    rcases hs with ⟨hokpos, hokle, htarget, hr'v, hm, _⟩
    cases ok with
    | zero => omega
    | succ ok' =>
      simp only [RotState.invalidate]
      have htail : (f'.take ok').reverse ++ maxStackToList r' = ft ++ oldRear := by
        have hne : (f'.take (ok' + 1)).reverse ≠ [] := by
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_reverse, List.length_take, List.length_nil] at hlen
          omega
        have h1 := congrArg List.tail htarget
        rw [List.tail_append_of_ne_nil hne, tail_reverse_take_succ f' ok' hokle] at h1
        simpa using h1
      by_cases hok0 : ok' = 0
      · subst hok0
        simp only [ite_true, RotState.ValidFor, RotState.steps]
        exact ⟨⟨hr'v, by simpa using htail⟩, by omega⟩
      · simp only [hok0, ite_false, RotState.ValidFor, RotState.steps]
        exact ⟨⟨by omega, by omega, htail, hr'v, hm, by rw [listMax?_append, hm]⟩, by omega⟩

/-- Worst-case $O(1)$ real-time max-queue (`\label{lem:deque}`, `main.tex:415-419`). -/
structure MaxQueue (α : Type*) where
  /-- Length of the front segment (including frozen `oldRear` during rotation). -/
  lenF : ℕ
  /-- Live front stack with cached suffix maxima. -/
  front : MaxStack α
  /-- Incremental rotation state. -/
  state : RotState α
  /-- Length of the rear stack. -/
  lenR : ℕ
  /-- Live rear stack (in reverse order) with cached prefix maxima. -/
  rear : MaxStack α

/-- Abstract FIFO sequence stored in a `MaxQueue`. -/
def MaxQueue.toList (q : MaxQueue α) : List α :=
  match q.state with
  | .idle => maxStackToList q.front ++ (maxStackToList q.rear).reverse
  | s => s.target ++ (maxStackToList q.rear).reverse

/-- Complete validity invariant of `MaxQueue`. -/
def MaxQueue.Valid (q : MaxQueue α) : Prop :=
  ∃ oldRear : List α,
    MaxStackValid q.front ∧
    MaxStackValid q.rear ∧
    q.lenR = q.rear.length ∧
    q.lenR ≤ q.lenF ∧
    q.lenF = q.front.length + oldRear.length ∧
    q.state.ValidFor (maxStackToList q.front) oldRear ∧
    q.state.steps ≤ 2 * q.front.length ∧
    q.state.steps ≤ 2 * (q.lenF - q.lenR) ∧
    (∀ nf, q.state ≠ .done nf)

/-- Empty `MaxQueue`. -/
@[expose] def MaxQueue.empty : MaxQueue α :=
  ⟨0, [], .idle, 0, []⟩

theorem MaxQueue.valid_empty : (MaxQueue.empty : MaxQueue α).Valid :=
  ⟨[], maxStackValid_nil, maxStackValid_nil, rfl, le_rfl, rfl, rfl, le_rfl, le_rfl,
    fun _ h => by cases h⟩

omit [LinearOrder α] in
theorem MaxQueue.toList_empty : (MaxQueue.empty : MaxQueue α).toList = [] := by
  simp [MaxQueue.empty, MaxQueue.toList]

private theorem MaxQueue.toList_eq_of_valid {q : MaxQueue α} {oldRear : List α}
    (hv : q.state.ValidFor (maxStackToList q.front) oldRear) :
    q.toList = maxStackToList q.front ++ oldRear ++ (maxStackToList q.rear).reverse := by
  cases hs : q.state with
  | idle =>
    rw [hs] at hv
    have hold : oldRear = [] := hv
    simp [MaxQueue.toList, hs, hold]
  | reversing ok f f' r r' m =>
    rw [hs] at hv
    rcases hv with ⟨_, _, _, hdrop, hrear, _, _⟩
    simp [MaxQueue.toList, hs, RotState.target, hdrop, hrear]
  | appending ok f' r' m =>
    rw [hs] at hv
    rcases hv with ⟨_, _, htarget, _, _, _⟩
    simp [MaxQueue.toList, hs, RotState.target, htarget]
  | done nf =>
    rw [hs] at hv
    simp [MaxQueue.toList, hs, RotState.target, hv.2]

/-- Execute one rotation step and install `newFront` immediately if `done` (`1` tick). -/
def MaxQueue.exec1 (q : MaxQueue α) : TimeM ℕ (MaxQueue α) := do
  TimeM.tick 1
  match q.state.exec with
  | .done nf => return { q with front := nf, state := .idle }
  | s' => return { q with state := s' }

/-- Advance rotation twice (or trigger a new rotation if `lenR > lenF`), in at most `4` ticks. -/
def MaxQueue.check (q : MaxQueue α) : TimeM ℕ (MaxQueue α) := do
  if q.lenR ≤ q.lenF then
    let q1 ← q.exec1
    q1.exec1
  else
    TimeM.tick 1
    let s0 := RotState.reversing q.front.length (maxStackToList q.front) []
      (maxStackToList q.rear) [] (maxStackMax? q.rear)
    let q0 : MaxQueue α := ⟨q.lenF + q.lenR, q.front, s0, 0, []⟩
    let q1 ← q0.exec1
    q1.exec1

/-- Push an element to the back of the queue in worst-case $O(1)$ time. -/
def MaxQueue.pushBack (q : MaxQueue α) (x : α) : TimeM ℕ (MaxQueue α) := do
  TimeM.tick 1
  let q' : MaxQueue α := { q with lenR := q.lenR + 1, rear := maxStackPush x q.rear }
  q'.check

/-- Pop the front element of the queue (returning `none` if empty) in worst-case $O(1)$ time. -/
def MaxQueue.popFront (q : MaxQueue α) : TimeM ℕ (Option α × MaxQueue α) := do
  TimeM.tick 1
  match q.front with
  | [] => return (none, q)
  | (x, _) :: ft =>
    let s1 := q.state.invalidate
    let q1 : MaxQueue α := match s1 with
      | .done nf => { q with lenF := q.lenF - 1, front := nf, state := .idle }
      | _ => { q with lenF := q.lenF - 1, front := ft, state := s1 }
    let q2 ← q1.check
    return (some x, q2)

/-- Return the maximum element currently in the queue (`none` iff empty) in worst-case $O(1)$
time. -/
def MaxQueue.getMax (q : MaxQueue α) : TimeM ℕ (Option α) := do
  TimeM.tick 1
  return optMax (optMax (maxStackMax? q.front) q.state.oldRearMax?) (maxStackMax? q.rear)

private theorem exec1_spec (q : MaxQueue α) (oldRear : List α)
    (hfront : MaxStackValid q.front) (hrear : MaxStackValid q.rear)
    (hlenR : q.lenR = q.rear.length) (hle : q.lenR ≤ q.lenF)
    (hlenF : q.lenF = q.front.length + oldRear.length)
    (hstate : q.state.ValidFor (maxStackToList q.front) oldRear) :
    ∃ oldRear',
      (q.exec1).time = 1 ∧
      (q.exec1).ret.toList = q.toList ∧
      MaxStackValid (q.exec1).ret.front ∧
      MaxStackValid (q.exec1).ret.rear ∧
      (q.exec1).ret.lenR = (q.exec1).ret.rear.length ∧
      (q.exec1).ret.lenR ≤ (q.exec1).ret.lenF ∧
      (q.exec1).ret.lenF = (q.exec1).ret.front.length + oldRear'.length ∧
      (q.exec1).ret.state.ValidFor (maxStackToList (q.exec1).ret.front) oldRear' ∧
      (∀ nf, (q.exec1).ret.state ≠ .done nf) ∧
      ((q.exec1).ret.state.steps + 1 ≤ q.state.steps ∨ (q.exec1).ret.state = .idle) ∧
      q.front.length ≤ (q.exec1).ret.front.length ∧
      (q.exec1).ret.lenF - (q.exec1).ret.lenR = q.lenF - q.lenR := by
  have hto := MaxQueue.toList_eq_of_valid hstate
  have ⟨hvf', hdec, hzero⟩ := RotState.validFor_exec hstate
  cases hex : q.state.exec with
  | done nf =>
    rw [hex] at hvf'
    have hlen_nf : nf.length = q.front.length + oldRear.length := by
      have := congrArg List.length hvf'.2
      simpa [length_maxStackToList] using this
    have hret : (q.exec1).ret = { q with front := nf, state := .idle } := by
      simp [MaxQueue.exec1, hex]
    have htime : (q.exec1).time = 1 := by simp [MaxQueue.exec1, hex]
    refine ⟨[], htime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hret]; simp only [MaxQueue.toList, hvf'.2]; exact hto.symm
    · rw [hret]; exact hvf'.1
    · rw [hret]; exact hrear
    · rw [hret]; exact hlenR
    · rw [hret]; exact hle
    · rw [hret]; simp [hlen_nf, hlenF]
    · rw [hret]; exact rfl
    · rw [hret]; intro _ h; cases h
    · rw [hret]; exact .inr rfl
    · rw [hret]; simp [hlen_nf]
    · rw [hret]
  | idle =>
    rw [hex] at hvf'
    have hret : (q.exec1).ret = { q with state := .idle } := by simp [MaxQueue.exec1, hex]
    have htime : (q.exec1).time = 1 := by simp [MaxQueue.exec1, hex]
    refine ⟨oldRear, htime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hret]; exact (MaxQueue.toList_eq_of_valid (q := { q with state := .idle }) hvf').trans
        hto.symm
    · rw [hret]; exact hfront
    · rw [hret]; exact hrear
    · rw [hret]; exact hlenR
    · rw [hret]; exact hle
    · rw [hret]; exact hlenF
    · rw [hret]; exact hvf'
    · rw [hret]; intro _ h; cases h
    · rw [hret]; exact .inr rfl
    · rw [hret]
    · rw [hret]
  | reversing ok f f' r r' m =>
    rw [hex] at hvf' hdec hzero
    have hsteps_pos : 0 < q.state.steps := by
      by_contra h0
      have hz := hzero (by omega)
      cases hs : q.state with
      | idle => rw [hs] at hz; cases hz
      | done nf => rw [hs] at hz; cases hz
      | reversing ok₀ f₀ f₀' r₀ r₀' m₀ => simp [hs, RotState.steps] at h0
      | appending ok₀ f₀' r₀' m₀ =>
        rw [hs] at hstate; have := hstate.1; simp [hs, RotState.steps] at h0; omega
    have hret : (q.exec1).ret = { q with state := .reversing ok f f' r r' m } := by
      simp [MaxQueue.exec1, hex]
    have htime : (q.exec1).time = 1 := by simp [MaxQueue.exec1, hex]
    refine ⟨oldRear, htime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hret]
      exact (MaxQueue.toList_eq_of_valid
        (q := { q with state := .reversing ok f f' r r' m }) hvf').trans hto.symm
    · rw [hret]; exact hfront
    · rw [hret]; exact hrear
    · rw [hret]; exact hlenR
    · rw [hret]; exact hle
    · rw [hret]; exact hlenF
    · rw [hret]; exact hvf'
    · rw [hret]; intro _ h; cases h
    · rw [hret]; exact .inl (hdec hsteps_pos)
    · rw [hret]
    · rw [hret]
  | appending ok f' r' m =>
    rw [hex] at hvf' hdec hzero
    have hsteps_pos : 0 < q.state.steps := by
      by_contra h0
      have hz := hzero (by omega)
      cases hs : q.state with
      | idle => rw [hs] at hz; cases hz
      | done nf => rw [hs] at hz; cases hz
      | reversing ok₀ f₀ f₀' r₀ r₀' m₀ => simp [hs, RotState.steps] at h0
      | appending ok₀ f₀' r₀' m₀ =>
        rw [hs] at hstate; have := hstate.1; simp [hs, RotState.steps] at h0; omega
    have hret : (q.exec1).ret = { q with state := .appending ok f' r' m } := by
      simp [MaxQueue.exec1, hex]
    have htime : (q.exec1).time = 1 := by simp [MaxQueue.exec1, hex]
    refine ⟨oldRear, htime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hret]
      exact (MaxQueue.toList_eq_of_valid
        (q := { q with state := .appending ok f' r' m }) hvf').trans hto.symm
    · rw [hret]; exact hfront
    · rw [hret]; exact hrear
    · rw [hret]; exact hlenR
    · rw [hret]; exact hle
    · rw [hret]; exact hlenF
    · rw [hret]; exact hvf'
    · rw [hret]; intro _ h; cases h
    · rw [hret]; exact .inl (hdec hsteps_pos)
    · rw [hret]
    · rw [hret]

private theorem exec2_valid (q : MaxQueue α) (oldRear : List α)
    (hfront : MaxStackValid q.front) (hrear : MaxStackValid q.rear)
    (hlenR : q.lenR = q.rear.length) (hle : q.lenR ≤ q.lenF)
    (hlenF : q.lenF = q.front.length + oldRear.length)
    (hstate : q.state.ValidFor (maxStackToList q.front) oldRear)
    (hs1 : q.state.steps ≤ 2 * q.front.length + 2)
    (hs2 : q.state.steps ≤ 2 * (q.lenF - q.lenR) + 2) :
    let m := q.exec1 >>= MaxQueue.exec1
    m.time = 2 ∧ m.ret.toList = q.toList ∧ m.ret.Valid := by
  obtain ⟨r1, ht1, hto1, hf1, hr1, hlR1, hle1, hlF1, hst1, _, hdec1, hflen1, hdiff1⟩ :=
    exec1_spec q oldRear hfront hrear hlenR hle hlenF hstate
  obtain ⟨r2, ht2, hto2, hf2, hr2, hlR2, hle2, hlF2, hst2, hnd2, hdec2, hflen2, hdiff2⟩ :=
    exec1_spec (q.exec1).ret r1 hf1 hr1 hlR1 hle1 hlF1 hst1
  refine ⟨by simp [ht1, ht2], by simp [hto2, hto1], ⟨r2, hf2, hr2, hlR2, hle2, hlF2, hst2,
    ?_, ?_, hnd2⟩⟩
  · rcases hdec2 with hd2 | hid2
    · rcases hdec1 with hd1 | hid1
      · simp only [TimeM.ret_bind]; omega
      · simp only [hid1, RotState.steps] at hd2; omega
    · simp only [TimeM.ret_bind, hid2, RotState.steps]; omega
  · rcases hdec2 with hd2 | hid2
    · rcases hdec1 with hd1 | hid1
      · simp only [TimeM.ret_bind]; omega
      · simp only [hid1, RotState.steps] at hd2; omega
    · simp only [TimeM.ret_bind, hid2, RotState.steps]; omega

/-- **Lemma 3 (`pushBack`)**: pushing to the back appends `x`, preserves `Valid`, and takes at
most `5` ticks worst-case. -/
theorem MaxQueue.pushBack_spec {q : MaxQueue α} (hq : q.Valid) (x : α) :
    (q.pushBack x).ret.Valid ∧
      (q.pushBack x).ret.toList = q.toList ++ [x] ∧
      (q.pushBack x).time ≤ 5 := by
  rcases hq with ⟨oldRear, hfront, hrear, hlenR, hle, hlenF, hstate, hs1, hs2, hnd⟩
  have hto := MaxQueue.toList_eq_of_valid hstate
  let q' : MaxQueue α := { q with lenR := q.lenR + 1, rear := maxStackPush x q.rear }
  have hto' : q'.toList = q.toList ++ [x] := by
    rw [MaxQueue.toList_eq_of_valid (q := q') hstate, hto]
    simp [q', maxStackToList_push, List.append_assoc]
  have hrlen_push : (maxStackPush x q.rear).length = q.rear.length + 1 := rfl
  by_cases hlt : q.lenR < q.lenF
  · have hle' : q'.lenR ≤ q'.lenF := by simp [q']; omega
    have hdiff_eq : q'.lenF - q'.lenR + 1 = q.lenF - q.lenR := by simp [q']; omega
    have hrun := exec2_valid q' oldRear hfront (maxStackValid_push hrear)
      (by simp [q', hrlen_push, hlenR]) hle' hlenF hstate (by simp [q']; omega)
      (by simp [q']; omega)
    refine ⟨?_, ?_, ?_⟩
    · simpa [MaxQueue.pushBack, MaxQueue.check, q', hle'] using hrun.2.2
    · simpa [MaxQueue.pushBack, MaxQueue.check, q', hle', hto'] using hrun.2.1
    · have htime : (q.pushBack x).time = 1 + (q'.exec1 >>= MaxQueue.exec1).time := by
        simp [MaxQueue.pushBack, MaxQueue.check, q', hle']
      rw [htime, hrun.1]; omega
  · have heq : q.lenR = q.lenF := by omega
    have hst0 : q.state.steps = 0 := by omega
    have hidle : q.state = .idle := by
      cases hs : q.state with
      | idle => rfl
      | reversing ok f f' r r' m => simp [hs, RotState.steps] at hst0
      | appending ok f' r' m =>
        rw [hs] at hstate; simp [RotState.ValidFor] at hstate
        simp [hs, RotState.steps] at hst0; omega
      | done nf => exact absurd hs (hnd nf)
    have hold : oldRear = [] := by rw [hidle] at hstate; exact hstate
    have hlenF' : q.lenF = q.front.length := by rw [hlenF, hold]; simp
    have hlenR' : q'.rear.length = q.front.length + 1 := by
      simp [q', hrlen_push, ← hlenR, heq, hlenF']
    let s0 := RotState.reversing q'.front.length (maxStackToList q'.front) []
      (maxStackToList q'.rear) [] (maxStackMax? q'.rear)
    let q0 : MaxQueue α := ⟨q'.lenF + q'.lenR, q'.front, s0, 0, []⟩
    have hs0 : s0.ValidFor (maxStackToList q0.front) (maxStackToList q'.rear).reverse := by
      refine ⟨by simpa [length_maxStackToList] using hlenR',
        by simp [q0, length_maxStackToList], by simp [length_maxStackToList],
        by simp [q0, length_maxStackToList], by simp, maxStackValid_nil, ?_⟩
      rw [listMax?_reverse, maxStackMax?_eq_listMax? (maxStackValid_push hrear)]
    have hq0_to : q0.toList = q.toList ++ [x] := by
      rw [MaxQueue.toList_eq_of_valid hs0, hto, hold]
      simp [q0, q', maxStackToList_push, List.append_assoc]
    have hrun := exec2_valid q0 (maxStackToList q'.rear).reverse hfront maxStackValid_nil rfl
      (Nat.zero_le _)
      (by simp [q0, q', length_maxStackToList, hlenF', ← hlenR, heq]) hs0
      (by simp [q0, s0, RotState.steps, length_maxStackToList]; omega)
      (by simp [q0, q', s0, RotState.steps, length_maxStackToList, hlenF', heq]; omega)
    have hnotle : ¬ q'.lenR ≤ q'.lenF := by simp [q']; omega
    refine ⟨?_, ?_, ?_⟩
    · simpa [MaxQueue.pushBack, MaxQueue.check, q', hnotle, q0, s0] using hrun.2.2
    · rw [← hq0_to]
      simpa [MaxQueue.pushBack, MaxQueue.check, q', hnotle, q0, s0] using hrun.2.1
    · have htime : (q.pushBack x).time = 1 + (1 + (q0.exec1 >>= MaxQueue.exec1).time) := by
        simp [MaxQueue.pushBack, MaxQueue.check, q', hnotle, q0, s0]
      rw [htime, hrun.1]; omega

/-- **Lemma 3 (`popFront`)**: popping from the front returns `q.toList.head?`, updates the queue
to `q.toList.tail`, preserves `Valid`, and takes at most `5` ticks worst-case. -/
theorem MaxQueue.popFront_spec {q : MaxQueue α} (hq : q.Valid) :
    (q.popFront).ret.2.Valid ∧
      (q.popFront).ret.1 = q.toList.head? ∧
      (q.popFront).ret.2.toList = q.toList.tail ∧
      (q.popFront).time ≤ 5 := by
  rcases hq with ⟨oldRear, hfront, hrear, hlenR, hle, hlenF, hstate, hs1, hs2, hnd⟩
  have hto := MaxQueue.toList_eq_of_valid hstate
  cases hf : q.front with
  | nil =>
    have hst0 : q.state.steps = 0 := by rw [hf] at hs1; simp at hs1; omega
    have hidle : q.state = .idle := by
      cases hs : q.state with
      | idle => rfl
      | reversing ok f f' r r' m => simp [hs, RotState.steps] at hst0
      | appending ok f' r' m =>
        rw [hs] at hstate; simp [RotState.ValidFor] at hstate
        simp [hs, RotState.steps] at hst0; omega
      | done nf => exact absurd hs (hnd nf)
    have hold : oldRear = [] := by rw [hidle] at hstate; exact hstate
    have hlenF0 : q.lenF = 0 := by rw [hlenF, hf, hold]; rfl
    have hr0 : q.rear = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hqnil : q.toList = [] := by rw [hto, hf, hold, hr0]; rfl
    have hqv : q.Valid :=
      ⟨oldRear, hfront, hrear, hlenR, hle, hlenF, hstate, hs1, hs2, hnd⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [MaxQueue.popFront, hf] using hqv
    · simp [MaxQueue.popFront, hf, hqnil]
    · simp [MaxQueue.popFront, hf, hqnil]
    · simp [MaxQueue.popFront, hf]
  | cons p ft =>
    rcases p with ⟨x, m⟩
    have hftv : MaxStackValid ft := by rw [hf] at hfront; exact hfront.1
    have hinv := RotState.validFor_invalidate (x := x) (ft := maxStackToList ft)
      (by simpa [hf, maxStackToList] using hstate)
    have hto_cons : q.toList = x :: (maxStackToList ft ++ oldRear ++
        (maxStackToList q.rear).reverse) := by
      simpa [hf, maxStackToList] using hto
    let s1 := q.state.invalidate
    let q1 : MaxQueue α := match s1 with
      | .done nf => { q with lenF := q.lenF - 1, front := nf, state := .idle }
      | _ => { q with lenF := q.lenF - 1, front := ft, state := s1 }
    have hq1_props : ∃ r1, MaxStackValid q1.front ∧ q1.lenF = q1.front.length + r1.length ∧
        q1.state.ValidFor (maxStackToList q1.front) r1 ∧ q1.toList = q.toList.tail ∧
        q1.state.steps ≤ 2 * q1.front.length + 2 ∧
        q1.state.steps ≤ 2 * (q.lenF - q.lenR) ∧
        (∀ nf, q1.state ≠ .done nf) := by
      cases hs1_eq : s1 with
      | done nf =>
        have hvf : (RotState.done nf).ValidFor (maxStackToList ft) oldRear := hs1_eq ▸ hinv.1
        have hlen_nf : nf.length = ft.length + oldRear.length := by
          have := congrArg List.length hvf.2
          simpa [length_maxStackToList] using this
        refine ⟨[], by simpa [q1, hs1_eq] using hvf.1,
          by simp [q1, hs1_eq, hlenF, hf, hlen_nf], by simp [q1, hs1_eq, RotState.ValidFor],
          by rw [hto_cons]; simp [q1, hs1_eq, MaxQueue.toList, hvf.2],
          by simp [q1, hs1_eq, RotState.steps], by simp [q1, hs1_eq, RotState.steps],
          fun _ h => by simp [q1, hs1_eq] at h⟩
      | idle =>
        have hvf : (RotState.idle).ValidFor (maxStackToList ft) oldRear := hs1_eq ▸ hinv.1
        refine ⟨oldRear, by simpa [q1, hs1_eq] using hftv,
          by simp [q1, hs1_eq, hlenF, hf], by simpa [q1, hs1_eq] using hvf,
          by rw [MaxQueue.toList_eq_of_valid (q := q1) (by simpa [q1, hs1_eq] using hvf), hto_cons]
             simp [q1, hs1_eq],
          by simp [q1, hs1_eq, RotState.steps], by simp [q1, hs1_eq, RotState.steps],
          fun _ h => by simp [q1, hs1_eq] at h⟩
      | reversing ok f f' r r' rm =>
        have hvf : (RotState.reversing ok f f' r r' rm).ValidFor (maxStackToList ft) oldRear :=
          hs1_eq ▸ hinv.1
        have hst_le : (RotState.reversing ok f f' r r' rm).steps ≤ q.state.steps :=
          hs1_eq ▸ hinv.2
        refine ⟨oldRear, by simpa [q1, hs1_eq] using hftv,
          by simp [q1, hs1_eq, hlenF, hf], by simpa [q1, hs1_eq] using hvf,
          by rw [MaxQueue.toList_eq_of_valid (q := q1) (by simpa [q1, hs1_eq] using hvf), hto_cons]
             simp [q1, hs1_eq],
          by simp only [q1, hs1_eq]; rw [hf] at hs1; simp at hs1; omega,
          by simp only [q1, hs1_eq]; omega,
          fun _ h => by simp [q1, hs1_eq] at h⟩
      | appending ok f' r' rm =>
        have hvf : (RotState.appending ok f' r' rm).ValidFor (maxStackToList ft) oldRear :=
          hs1_eq ▸ hinv.1
        have hst_le : (RotState.appending ok f' r' rm).steps ≤ q.state.steps :=
          hs1_eq ▸ hinv.2
        refine ⟨oldRear, by simpa [q1, hs1_eq] using hftv,
          by simp [q1, hs1_eq, hlenF, hf], by simpa [q1, hs1_eq] using hvf,
          by rw [MaxQueue.toList_eq_of_valid (q := q1) (by simpa [q1, hs1_eq] using hvf), hto_cons]
             simp [q1, hs1_eq],
          by simp only [q1, hs1_eq]; rw [hf] at hs1; simp at hs1; omega,
          by simp only [q1, hs1_eq]; omega,
          fun _ h => by simp [q1, hs1_eq] at h⟩
    obtain ⟨r1, hq1fv, hq1lenF, hq1st, hq1to, hq1s1, hq1s2, hq1nd⟩ := hq1_props
    have hq1lenR : q1.lenR = q.lenR := by cases hs1_eq : s1 <;> simp [q1, hs1_eq]
    have hq1rear : q1.rear = q.rear := by cases hs1_eq : s1 <;> simp [q1, hs1_eq]
    have hq1lenFv : q1.lenF = q.lenF - 1 := by cases hs1_eq : s1 <;> simp [q1, hs1_eq]
    by_cases hlt : q.lenR < q.lenF
    · have hle1 : q1.lenR ≤ q1.lenF := by omega
      have hrun := exec2_valid q1 r1 hq1fv (hq1rear ▸ hrear) (by rw [hq1lenR, hq1rear]; exact hlenR)
        hle1 hq1lenF hq1st hq1s1 (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [MaxQueue.popFront, hf, s1, q1, MaxQueue.check, hle1] using hrun.2.2
      · simp [MaxQueue.popFront, hf, hto_cons]
      · simpa [MaxQueue.popFront, hf, s1, q1, MaxQueue.check, hle1, hq1to] using hrun.2.1
      · have htime : (q.popFront).time = 1 + (q1.exec1 >>= MaxQueue.exec1).time := by
          simp [MaxQueue.popFront, hf, s1, q1, MaxQueue.check, hle1]
        rw [htime, hrun.1]; omega
    · have heq : q.lenR = q.lenF := by omega
      have hst0 : q1.state.steps = 0 := by omega
      have hidle : q1.state = .idle := by
        cases hs : q1.state with
        | idle => rfl
        | reversing ok f f' r r' rm => simp [hs, RotState.steps] at hst0
        | appending ok f' r' rm =>
          rw [hs] at hq1st; simp [RotState.ValidFor] at hq1st
          simp [hs, RotState.steps] at hst0; omega
        | done nf => exact absurd hs (hq1nd nf)
      have hr1nil : r1 = [] := by rw [hidle] at hq1st; exact hq1st
      have hq1f_len : q1.lenF = q1.front.length := by rw [hq1lenF, hr1nil]; simp
      have hposF : 0 < q.lenF := by rw [hlenF, hf]; simp only [List.length_cons]; omega
      have hq1r_len : q1.rear.length = q1.front.length + 1 := by
        rw [hq1rear, ← hlenR, heq, ← hq1f_len, hq1lenFv]; omega
      let s0 := RotState.reversing q1.front.length (maxStackToList q1.front) []
        (maxStackToList q1.rear) [] (maxStackMax? q1.rear)
      let q0 : MaxQueue α := ⟨q1.lenF + q1.lenR, q1.front, s0, 0, []⟩
      have hs0 : s0.ValidFor (maxStackToList q0.front) (maxStackToList q1.rear).reverse := by
        refine ⟨by simpa [length_maxStackToList] using hq1r_len,
          by simp [q0, length_maxStackToList], by simp [length_maxStackToList],
          by simp [q0, length_maxStackToList], by simp, maxStackValid_nil, ?_⟩
        rw [listMax?_reverse, maxStackMax?_eq_listMax? (hq1rear ▸ hrear)]
      have hq0_to : q0.toList = q.toList.tail := by
        rw [MaxQueue.toList_eq_of_valid hs0, ← hq1to, MaxQueue.toList_eq_of_valid hq1st, hr1nil]
        simp [q0]
      have hrun := exec2_valid q0 (maxStackToList q1.rear).reverse hq1fv maxStackValid_nil rfl
        (Nat.zero_le _)
        (by simp [q0, length_maxStackToList, hq1f_len, hq1lenR, hq1rear, hlenR]) hs0
        (by simp [q0, s0, RotState.steps, length_maxStackToList]; omega)
        (by simp [q0, s0, RotState.steps, length_maxStackToList, hq1f_len, hq1lenR, heq]; omega)
      have hnotle : ¬ q1.lenR ≤ q1.lenF := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [MaxQueue.popFront, hf, s1, q1, MaxQueue.check, hnotle, q0, s0] using hrun.2.2
      · simp [MaxQueue.popFront, hf, hto_cons]
      · rw [← hq0_to]
        simpa [MaxQueue.popFront, hf, s1, q1, MaxQueue.check, hnotle, q0, s0] using hrun.2.1
      · have htime : (q.popFront).time = 1 + (1 + (q0.exec1 >>= MaxQueue.exec1).time) := by
          simp [MaxQueue.popFront, hf, s1, q1, MaxQueue.check, hnotle, q0, s0]
        rw [htime, hrun.1]; omega

/-- **Lemma 3 (`getMax`)**: returning the maximum element of the queue agrees with
`listMax? q.toList` and runs in `1` tick worst-case. -/
theorem MaxQueue.getMax_spec {q : MaxQueue α} (hq : q.Valid) :
    (q.getMax).ret = listMax? q.toList ∧ (q.getMax).time = 1 := by
  rcases hq with ⟨oldRear, hfront, hrear, _, _, _, hstate, _, _, hnd⟩
  have hto := MaxQueue.toList_eq_of_valid hstate
  refine ⟨?_, by simp [MaxQueue.getMax]⟩
  simp only [MaxQueue.getMax, TimeM.ret_bind, TimeM.ret_pure]
  rw [hto, listMax?_append, listMax?_append, listMax?_reverse,
    maxStackMax?_eq_listMax? hfront, maxStackMax?_eq_listMax? hrear]
  cases hs : q.state with
  | idle =>
    rw [hs] at hstate
    have hold : oldRear = [] := hstate
    simp [RotState.oldRearMax?, hold]
  | reversing ok f f' r r' m =>
    rw [hs] at hstate
    simp [RotState.oldRearMax?, hstate.2.2.2.2.2.2]
  | appending ok f' r' m =>
    rw [hs] at hstate
    simp [RotState.oldRearMax?, hstate.2.2.2.2.1]
  | done nf => exact absurd hs (hnd nf)

end RealTimeMaxQueue

end Papers.arxiv_1810_07422
