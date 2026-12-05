module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Abstract Generalized 2048 Games: Core Definitions

This module formalizes the abstract generalized 2048 game `AGG(n, A, a)` from Section 2
(`main.tex:126-137`) and eager sequences from Section 3 (`main.tex:150-153`) of David Eppstein,
*"Making Change in 2048"* (`arXiv:1804.07396`), together with the reachability, threshold,
and gap definitions `Reachable`, `ReachableSingle`, `single`, `total`, `nextElem`, `gap`, and
`minGapExceeding`.

## Main definitions

* `Position n A` — an assignment of either an allowable tile value in `A` or no tile (`none`)
  to each of `n` cells (`Fin n`).
* `MergeOp n A P Q` — a simultaneous valid merge of pairwise disjoint sets of nonempty cells
  whose summed values belong to `A`.
* `Step n A a P Q` — a single step of `AGG(n, A, a)`: placing a tile of value `a` in an empty
  cell followed by a `MergeOp`, with eager predicate `Step.IsEager`.
* `Play n A a P Q` — a finite sequence of valid steps from `P` to `Q`, with `Play.IsEager`.
* `Reachable n A a P`, `ReachableSingle n A x` — reachability from the all-empty position.
* `single n A`, `total n A` — `Single(n, A)` and `Total(n, A)` in `ℕ∞`.
* `nextElem A x`, `gap A x`, `minGapExceeding A t` — consecutive gaps in `A` in `ℕ∞`.
-/

public section

namespace Papers.arxiv_1804_07396

/-- Left inverse to `Fin.succAbove c` on indices `i ≠ c`, mapping `{i : Fin (n + 1) // i ≠ c}`
onto `Fin n`. -/
def finRemove {n : ℕ} {c i : Fin (n + 1)} (h : i ≠ c) : Fin n :=
  if hlt : i.1 < c.1 then ⟨i.1, by omega⟩
  else ⟨i.1 - 1, by have := Fin.val_ne_of_ne h; omega⟩

theorem succAbove_finRemove {n : ℕ} {c i : Fin (n + 1)} (h : i ≠ c) :
    c.succAbove (finRemove h) = i := by
  have hne : i.1 ≠ c.1 := Fin.val_ne_of_ne h
  ext
  unfold finRemove Fin.succAbove
  by_cases hlt : i.1 < c.1
  · simp only [hlt, ↓reduceDIte]
    have hlt' : i < c := hlt
    simp [hlt']
  · simp only [hlt, ↓reduceDIte]
    have hnot : ¬ (⟨i.1 - 1, by omega⟩ : Fin n).castSucc < c := by
      change ¬ (i.1 - 1 < c.1); omega
    simp only [hnot, ↓reduceIte, Fin.val_succ]
    omega

theorem finRemove_succAbove {n : ℕ} (c : Fin (n + 1)) (j : Fin n) :
    finRemove (Fin.succAbove_ne c j) = j := by
  ext
  unfold finRemove Fin.succAbove
  by_cases h : j.castSucc < c
  · have hlt : j.1 < c.1 := h
    simp [h, hlt]
  · have hge : c.1 ≤ j.1 := not_lt.mp h
    have hnot : ¬ (j.1 + 1 < c.1) := by omega
    simp [h, hnot]

/-- A position of the abstract generalized 2048 game `AGG(n, A, a)` on `n` cells with allowable
tile value set `A`: each cell is either empty (`none`) or holds a tile with value in `A`. -/
@[ext]
structure Position (n : ℕ) (A : Set ℕ) where
  /-- The tile value (or `none` for an empty cell) at each cell index. -/
  cells : Fin n → Option ℕ
  /-- Every occupied cell contains an allowable tile value from `A`. -/
  valid : ∀ i v, cells i = some v → v ∈ A

namespace Position

variable {n : ℕ} {A : Set ℕ}

/-- The numeric tile value in cell `i`, using `0` for an empty cell. -/
def tileVal (P : Position n A) (i : Fin n) : ℕ :=
  (P.cells i).getD 0

theorem tileVal_eq_getD (P : Position n A) (i : Fin n) :
    P.tileVal i = (P.cells i).getD 0 := by rfl

@[simp]
theorem tileVal_of_none {P : Position n A} {i : Fin n} (h : P.cells i = none) :
    P.tileVal i = 0 := by
  simp [tileVal, h]

@[simp]
theorem tileVal_of_some {P : Position n A} {i : Fin n} {v : ℕ} (h : P.cells i = some v) :
    P.tileVal i = v := by
  simp [tileVal, h]

theorem tileVal_mem_of_ne_none {P : Position n A} {i : Fin n} (h : P.cells i ≠ none) :
    P.tileVal i ∈ A := by
  cases hc : P.cells i with
  | none => exact absurd hc h
  | some v =>
    rw [tileVal_of_some hc]
    exact P.valid i v hc

theorem tileVal_pos_of_ne_none (hpos : ∀ x ∈ A, 0 < x) {P : Position n A} {i : Fin n}
    (h : P.cells i ≠ none) : 0 < P.tileVal i :=
  hpos _ (P.tileVal_mem_of_ne_none h)

theorem cells_eq_some_tileVal {P : Position n A} {i : Fin n} (h : P.cells i ≠ none) :
    P.cells i = some (P.tileVal i) := by
  cases hc : P.cells i with
  | none => exact absurd hc h
  | some v => simp [tileVal_of_some hc]

theorem ne_none_of_tileVal_pos {P : Position n A} {i : Fin n} (h : 0 < P.tileVal i) :
    P.cells i ≠ none := by
  intro hc
  rw [tileVal_of_none hc] at h
  exact Nat.lt_irrefl 0 h

/-- The total value of all tiles on the board. -/
def totalValue (P : Position n A) : ℕ :=
  ∑ i : Fin n, P.tileVal i

theorem totalValue_eq_sum (P : Position n A) :
    P.totalValue = ∑ i : Fin n, P.tileVal i := by rfl

/-- The multiset of values of all nonempty tiles in `P`. -/
def tileMultiset (P : Position n A) : Multiset ℕ :=
  (Finset.univ.val.map P.cells).filterMap id

theorem tileMultiset_eq (P : Position n A) :
    P.tileMultiset = (Finset.univ.val.map P.cells).filterMap id := by rfl

/-- The initial (all-empty) position of `AGG(n, A, a)`. -/
def empty (n : ℕ) (A : Set ℕ) : Position n A where
  cells := fun _ ↦ none
  valid := fun _ _ h ↦ by cases h

@[simp]
theorem empty_cells (i : Fin n) : (empty n A).cells i = none := by rfl

theorem empty_tileVal (i : Fin n) : (empty n A).tileVal i = 0 := by rfl

@[simp]
theorem empty_totalValue : (empty n A).totalValue = 0 := by
  simp [totalValue]

@[simp]
theorem empty_tileMultiset : (empty n A).tileMultiset = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro v hv
  simp only [tileMultiset, Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, empty_cells, id_eq] at hv
  rcases hv with ⟨_, ⟨_, h⟩, h2⟩
  rw [← h] at h2
  cases h2

theorem totalValue_eq_zero_iff (hpos : ∀ x ∈ A, 0 < x) (P : Position n A) :
    P.totalValue = 0 ↔ P = empty n A := by
  constructor
  · intro h
    ext i : 2
    rw [empty_cells]
    by_contra hne
    have hlt : 0 < P.tileVal i := P.tileVal_pos_of_ne_none hpos hne
    have hle : P.tileVal i ≤ P.totalValue :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  · rintro rfl
    exact empty_totalValue

/-- The position with a single tile of value `x` in cell `c` and all other cells empty. -/
def singleTile (c : Fin n) (x : ℕ) (hx : x ∈ A) : Position n A where
  cells := fun i ↦ if i = c then some x else none
  valid := by
    intro i v h
    by_cases hic : i = c
    · simp only [hic, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hx
    · simp [hic] at h

@[simp]
theorem singleTile_cells_self (c : Fin n) (x : ℕ) (hx : x ∈ A) :
    (singleTile c x hx).cells c = some x := by
  simp [singleTile]

@[simp]
theorem singleTile_cells_ne {c i : Fin n} (h : i ≠ c) (x : ℕ) (hx : x ∈ A) :
    (singleTile c x hx).cells i = none := by
  simp [singleTile, h]

@[simp]
theorem singleTile_totalValue (c : Fin n) (x : ℕ) (hx : x ∈ A) :
    (singleTile c x hx).totalValue = x := by
  simp only [totalValue, tileVal, singleTile]
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hic
    simp [hic]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- Placing a tile of value `a ∈ A` into cell `c`. -/
def placeTile (P : Position n A) (c : Fin n) (a : ℕ) (ha : a ∈ A) : Position n A where
  cells := Function.update P.cells c (some a)
  valid := by
    intro i v h
    by_cases hic : i = c
    · subst hic
      simp only [Function.update_self, Option.some.injEq] at h
      exact h ▸ ha
    · rw [Function.update_of_ne hic] at h
      exact P.valid i v h

@[simp]
theorem placeTile_cells_self (P : Position n A) (c : Fin n) (a : ℕ) (ha : a ∈ A) :
    (P.placeTile c a ha).cells c = some a := by
  simp [placeTile]

@[simp]
theorem placeTile_cells_ne (P : Position n A) {c i : Fin n} (h : i ≠ c) (a : ℕ) (ha : a ∈ A) :
    (P.placeTile c a ha).cells i = P.cells i := by
  simp [placeTile, h]

theorem placeTile_tileVal_self (P : Position n A) (c : Fin n) (a : ℕ) (ha : a ∈ A) :
    (P.placeTile c a ha).tileVal c = a := by
  simp [tileVal]

@[simp]
theorem placeTile_tileVal_ne (P : Position n A) {c i : Fin n} (h : i ≠ c) (a : ℕ) (ha : a ∈ A) :
    (P.placeTile c a ha).tileVal i = P.tileVal i := by
  simp [tileVal, h]

theorem placeTile_totalValue (P : Position n A) {c : Fin n} (hc : P.cells c = none)
    (a : ℕ) (ha : a ∈ A) :
    (P.placeTile c a ha).totalValue = P.totalValue + a := by
  unfold totalValue
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ P.tileVal (Finset.mem_univ c)]
  rw [placeTile_tileVal_self, tileVal_of_none hc, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact placeTile_tileVal_ne P (Finset.ne_of_mem_erase hi) a ha

/-- Permuting the cells of a position by `σ : Equiv.Perm (Fin n)` (putting old cell `σ⁻¹ i`
into new cell `i`). -/
def perm (P : Position n A) (σ : Equiv.Perm (Fin n)) : Position n A where
  cells := fun i ↦ P.cells (σ.symm i)
  valid := fun i v h ↦ P.valid (σ.symm i) v h

@[simp]
theorem perm_cells (P : Position n A) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (P.perm σ).cells i = P.cells (σ.symm i) := by rfl

@[simp]
theorem perm_tileVal (P : Position n A) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (P.perm σ).tileVal i = P.tileVal (σ.symm i) := by rfl

@[simp]
theorem perm_one (P : Position n A) : P.perm 1 = P := by
  ext i : 2; rfl

@[simp]
theorem perm_mul (P : Position n A) (σ τ : Equiv.Perm (Fin n)) :
    (P.perm τ).perm σ = P.perm (σ * τ) := by
  ext i : 2; rfl

@[simp]
theorem perm_empty (σ : Equiv.Perm (Fin n)) : (empty n A).perm σ = empty n A := by
  ext i : 2; simp [perm_cells]

@[simp]
theorem perm_singleTile (c : Fin n) (x : ℕ) (hx : x ∈ A) (σ : Equiv.Perm (Fin n)) :
    (singleTile c x hx).perm σ = singleTile (σ c) x hx := by
  ext i : 2
  simp only [perm_cells, singleTile, Equiv.symm_apply_eq]

theorem perm_totalValue (P : Position n A) (σ : Equiv.Perm (Fin n)) :
    (P.perm σ).totalValue = P.totalValue := by
  unfold totalValue
  exact Fintype.sum_equiv σ.symm _ _ (fun _ ↦ rfl)

theorem perm_tileMultiset (P : Position n A) (σ : Equiv.Perm (Fin n)) :
    (P.perm σ).tileMultiset = P.tileMultiset := by
  unfold tileMultiset
  congr 1
  have hcells : (P.perm σ).cells = P.cells ∘ σ.symm := funext fun _ ↦ rfl
  rw [hcells, ← Multiset.map_map]
  have huniv : Finset.univ.val.map σ.symm = Finset.univ.val := by
    simp
  rw [huniv]

/-- Removing cell `c` from an `(n + 1)`-cell position to obtain an `n`-cell position on the
remaining cells indexed via `c.succAbove`. -/
def removeCell (P : Position (n + 1) A) (c : Fin (n + 1)) : Position n A where
  cells := fun i ↦ P.cells (c.succAbove i)
  valid := fun i v h ↦ P.valid (c.succAbove i) v h

@[simp]
theorem removeCell_cells (P : Position (n + 1) A) (c : Fin (n + 1)) (i : Fin n) :
    (P.removeCell c).cells i = P.cells (c.succAbove i) := by rfl

@[simp]
theorem removeCell_tileVal (P : Position (n + 1) A) (c : Fin (n + 1)) (i : Fin n) :
    (P.removeCell c).tileVal i = P.tileVal (c.succAbove i) := by rfl

/-- Embedding an `n`-cell position into `n + 1` cells by placing `o` in cell `c`
and placing `P` on the remaining cells via `c.succAbove`. -/
def insertCell (P : Position n A) (c : Fin (n + 1)) (o : Option ℕ)
    (ho : ∀ v, o = some v → v ∈ A) : Position (n + 1) A where
  cells := c.insertNth o P.cells
  valid := by
    intro i v h
    by_cases hic : i = c
    · subst hic
      simp only [Fin.insertNth_apply_same] at h
      exact ho v h
    · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
      simp only [Fin.insertNth_apply_succAbove] at h
      exact P.valid j v h

@[simp]
theorem insertCell_cells_same (P : Position n A) (c : Fin (n + 1)) (o : Option ℕ)
    (ho : ∀ v, o = some v → v ∈ A) : (P.insertCell c o ho).cells c = o := by
  simp [insertCell]

@[simp]
theorem insertCell_cells_succAbove (P : Position n A) (c : Fin (n + 1)) (o : Option ℕ)
    (ho : ∀ v, o = some v → v ∈ A) (i : Fin n) :
    (P.insertCell c o ho).cells (c.succAbove i) = P.cells i := by
  simp [insertCell]

@[simp]
theorem removeCell_insertCell (P : Position n A) (c : Fin (n + 1)) (o : Option ℕ)
    (ho : ∀ v, o = some v → v ∈ A) : (P.insertCell c o ho).removeCell c = P := by
  ext i : 2
  simp

theorem insertCell_removeCell (P : Position (n + 1) A) (c : Fin (n + 1)) :
    (P.removeCell c).insertCell c (P.cells c) (P.valid c) = P := by
  ext i : 2
  by_cases hic : i = c
  · subst hic; simp
  · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩; simp

theorem insertCell_empty_some (c : Fin (n + 1)) (x : ℕ) (hx : x ∈ A) :
    (empty n A).insertCell c (some x) (fun _ h ↦ Option.some.inj h ▸ hx) =
      singleTile c x hx := by
  ext i : 2
  by_cases hic : i = c
  · subst hic; simp
  · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
    simp [Fin.succAbove_ne]

theorem totalValue_eq_add_removeCell (P : Position (n + 1) A) (c : Fin (n + 1)) :
    P.totalValue = P.tileVal c + (P.removeCell c).totalValue := by
  unfold totalValue
  exact Fin.sum_univ_succAbove P.tileVal c

/-- The tile values of `P` sorted in non-decreasing order (`0` for empty cells). -/
def sortedValues (P : Position n A) : Fin n → ℕ :=
  fun i ↦ P.tileVal (Tuple.sort P.tileVal i)

theorem sortedValues_apply (P : Position n A) (i : Fin n) :
    P.sortedValues i = P.tileVal (Tuple.sort P.tileVal i) := by rfl

theorem sortedValues_monotone (P : Position n A) : Monotone P.sortedValues :=
  Tuple.monotone_sort P.tileVal

theorem sortedValues_perm (P : Position n A) (σ : Equiv.Perm (Fin n)) :
    (P.perm σ).sortedValues = P.sortedValues := by
  have h : (P.perm σ).tileVal = P.tileVal ∘ σ.symm := funext fun _ ↦ rfl
  funext i
  simp only [sortedValues, h]
  exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := P.tileVal) (σ := σ.symm)) i

theorem sortedValues_sum (P : Position n A) :
    ∑ i : Fin n, P.sortedValues i = P.totalValue := by
  unfold sortedValues totalValue
  exact Fintype.sum_equiv (Tuple.sort P.tileVal) _ _ (fun _ ↦ rfl)

theorem sortedValues_empty : (empty n A).sortedValues = fun _ ↦ 0 := by
  funext i
  simp [sortedValues]

theorem tileMultiset_sum (P : Position n A) : P.tileMultiset.sum = P.totalValue := by
  classical
  unfold tileMultiset totalValue tileVal
  have haux : ∀ s : Multiset (Fin n),
      ((s.map P.cells).filterMap id).sum = (s.map (fun i ↦ (P.cells i).getD 0)).sum := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · simp
    · intro a s ih
      cases hc : P.cells a with
      | none => simp [hc, ih]
      | some v => simp [hc, ih]
  rw [haux Finset.univ.val]
  rfl

/-- Constructing a position from a tuple `v : Fin n → ℕ` whose nonzero entries lie in `A`. -/
def ofValues (v : Fin n → ℕ) (hv : ∀ i, v i = 0 ∨ v i ∈ A) : Position n A where
  cells := fun i ↦ if v i = 0 then none else some (v i)
  valid := by
    intro i w hw
    by_cases h0 : v i = 0
    · simp [h0] at hw
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hw
      rcases hv i with h | h
      · exact absurd h h0
      · exact hw ▸ h

@[simp]
theorem ofValues_tileVal (v : Fin n → ℕ) (hv : ∀ i, v i = 0 ∨ v i ∈ A) (i : Fin n) :
    (ofValues v hv).tileVal i = v i := by
  by_cases h0 : v i = 0 <;> simp [ofValues, tileVal, h0]

end Position

/-- A simultaneous merge operation from position `P` to position `Q` in `AGG(n, A)`:
each nonempty cell `i` is assigned to a target nonempty cell `target i` in its merge group
(`target (target i) = target i`), each merge group's total value belongs to `A` and is stored in
its target cell, and the remaining cells in each group become empty. Empty cells of `P` satisfy
`target i = i` as a canonical normalization. -/
@[ext]
structure MergeOp (n : ℕ) (A : Set ℕ) (P Q : Position n A) where
  /-- Target cell of each cell's merge group. -/
  target : Fin n → Fin n
  /-- Every nonempty cell merges into a nonempty cell of `P`. -/
  target_occupied : ∀ i, P.cells i ≠ none → P.cells (target i) ≠ none
  /-- `target` is idempotent on nonempty cells of `P`. -/
  target_idem : ∀ i, P.cells i ≠ none → target (target i) = target i
  /-- Empty cells are fixed by `target` (canonical normalization). -/
  target_of_none : ∀ i, P.cells i = none → target i = i
  /-- Every merge group's summed value belongs to `A`. -/
  sum_mem : ∀ j, P.cells j ≠ none → target j = j →
    (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ target i = j), P.tileVal i) ∈ A
  /-- `Q` stores each merge group's total value at its target cell and empties all other cells. -/
  result_eq : ∀ j, Q.cells j =
    if P.cells j ≠ none ∧ target j = j then
      some (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ target i = j), P.tileVal i)
    else none

namespace MergeOp

variable {n : ℕ} {A : Set ℕ} {P Q : Position n A}

/-- The identity (no-op) merge operation on any position `P`. -/
def id (P : Position n A) : MergeOp n A P P where
  target := _root_.id
  target_occupied := fun _ h ↦ h
  target_idem := fun _ _ ↦ rfl
  target_of_none := fun _ _ ↦ rfl
  sum_mem := by
    intro j hj _
    have hfilt : Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ _root_.id i = j) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hj, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]
    exact P.tileVal_mem_of_ne_none hj
  result_eq := by
    intro j
    by_cases hj : P.cells j = none
    · simp [hj]
    · have hfilt : Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ _root_.id i = j) = {j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hj, rfl⟩⟩
      rw [hfilt, Finset.sum_singleton]
      split_ifs with h
      · exact P.cells_eq_some_tileVal hj
      · exact absurd ⟨hj, rfl⟩ h

theorem cells_ne_none_iff (m : MergeOp n A P Q) (j : Fin n) :
    Q.cells j ≠ none ↔ P.cells j ≠ none ∧ m.target j = j := by
  rw [m.result_eq j]
  split_ifs with h <;> simp [h]

theorem tileVal_eq (m : MergeOp n A P Q) {j : Fin n} (hj : Q.cells j ≠ none) :
    Q.tileVal j =
      ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m.target i = j), P.tileVal i := by
  have h := (m.cells_ne_none_iff j).mp hj
  rw [Position.tileVal, m.result_eq j]
  split_ifs
  rfl

/-- Merging preserves the total tile value of a position. -/
theorem totalValue_eq (m : MergeOp n A P Q) : Q.totalValue = P.totalValue := by
  have hQ : Q.totalValue = ∑ j ∈ Finset.univ.filter (fun j ↦ P.cells j ≠ none ∧ m.target j = j),
      ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ m.target i = j), P.tileVal i := by
    unfold Position.totalValue
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j ↦ P.cells j ≠ none ∧ m.target j = j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬(P.cells j ≠ none ∧ m.target j = j)),
        Q.tileVal j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Position.tileVal, m.result_eq j]
      split_ifs
      rfl
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact m.tileVal_eq ((m.cells_ne_none_iff j).mpr hj)
  have hP : P.totalValue = ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none), P.tileVal i := by
    unfold Position.totalValue
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ P.cells i ≠ none)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬P.cells i ≠ none), P.tileVal i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact Position.tileVal_of_none hi
    rw [hzero, add_zero]
  rw [hQ, hP, ← Finset.sum_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hi, _⟩; exact hi
    · intro hi
      exact ⟨m.target i, ⟨m.target_occupied i hi, m.target_idem i hi⟩, hi, rfl⟩
  · intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

end MergeOp

/-- A single step of the abstract generalized 2048 game `AGG(n, A, a)` from position `P` to
position `Q`: place a tile of value `a ∈ A` in an empty cell `place`, then perform a valid
simultaneous merge `merge`. -/
@[ext]
structure Step (n : ℕ) (A : Set ℕ) (a : ℕ) (P Q : Position n A) where
  /-- The empty cell into which the new tile of value `a` is placed. -/
  place : Fin n
  /-- The chosen cell is empty in `P`. -/
  place_empty : P.cells place = none
  /-- The newly placed tile value belongs to `A`. -/
  ha : a ∈ A
  /-- The simultaneous merge operation performed after placement. -/
  merge : MergeOp n A (P.placeTile place a ha) Q

namespace Step

variable {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q : Position n A}

/-- A step is *eager* if every nontrivial merge group contains the newly placed tile `place`
(i.e. no merge of previously existing tiles was delayed from an earlier step). -/
def IsEager (s : Step n A a P Q) : Prop :=
  ∀ i : Fin n, (P.placeTile s.place a s.ha).cells i ≠ none →
    s.merge.target i ≠ i → s.merge.target i = s.merge.target s.place

theorem isEager_iff (s : Step n A a P Q) :
    s.IsEager ↔ ∀ i : Fin n, (P.placeTile s.place a s.ha).cells i ≠ none →
      s.merge.target i ≠ i → s.merge.target i = s.merge.target s.place := by rfl

/-- A step increases the total tile value by `a`. -/
theorem totalValue_eq (s : Step n A a P Q) : Q.totalValue = P.totalValue + a := by
  rw [s.merge.totalValue_eq, Position.placeTile_totalValue P s.place_empty a s.ha]

/-- A single step with no merge (placing `a` in empty cell `c`). -/
def placeOnly (P : Position n A) (c : Fin n) (hc : P.cells c = none) (a : ℕ) (ha : a ∈ A) :
    Step n A a P (P.placeTile c a ha) where
  place := c
  place_empty := hc
  ha := ha
  merge := MergeOp.id (P.placeTile c a ha)

end Step

/-- A finite sequence of valid steps in `AGG(n, A, a)` from position `P` to position `Q`. -/
inductive Play (n : ℕ) (A : Set ℕ) (a : ℕ) : Position n A → Position n A → Type
  /-- The empty (0-step) sequence staying at position `P`. -/
  | nil (P : Position n A) : Play n A a P P
  /-- A step `P → Q` followed by a play `Q → R`. -/
  | cons {P Q R : Position n A} (s : Step n A a P Q) (rest : Play n A a Q R) :
      Play n A a P R

namespace Play

variable {n : ℕ} {A : Set ℕ} {a : ℕ}

/-- The number of steps in a play. -/
def length : {P Q : Position n A} → Play n A a P Q → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.length + 1

@[simp]
theorem length_nil (P : Position n A) : (Play.nil (a := a) P).length = 0 := by rfl

@[simp]
theorem length_cons {P Q R : Position n A} (s : Step n A a P Q) (rest : Play n A a Q R) :
    (Play.cons s rest).length = rest.length + 1 := by rfl

/-- Concatenation of two plays. -/
def append : {P Q R : Position n A} → Play n A a P Q → Play n A a Q R → Play n A a P R
  | _, _, _, .nil _, p₂ => p₂
  | _, _, _, .cons s rest, p₂ => .cons s (rest.append p₂)

@[simp]
theorem length_append {P Q R : Position n A} (p₁ : Play n A a P Q) (p₂ : Play n A a Q R) :
    (p₁.append p₂).length = p₁.length + p₂.length := by
  induction p₁ with
  | nil _ => simp [append]
  | cons s rest ih => simp [append, ih]; omega

/-- Appending a single step to the end of a play. -/
def snoc {P Q R : Position n A} (p : Play n A a P Q) (s : Step n A a Q R) : Play n A a P R :=
  p.append (.cons s (.nil R))

@[simp]
theorem length_snoc {P Q R : Position n A} (p : Play n A a P Q) (s : Step n A a Q R) :
    (p.snoc s).length = p.length + 1 := by
  simp [snoc]

/-- A play is *eager* if every step in the play is eager. -/
def IsEager : {P Q : Position n A} → Play n A a P Q → Prop
  | _, _, .nil _ => True
  | _, _, .cons s rest => s.IsEager ∧ rest.IsEager

@[simp]
theorem isEager_nil (P : Position n A) : (Play.nil (a := a) P).IsEager := by trivial

@[simp]
theorem isEager_cons {P Q R : Position n A} (s : Step n A a P Q) (rest : Play n A a Q R) :
    (Play.cons s rest).IsEager ↔ s.IsEager ∧ rest.IsEager := by rfl

theorem isEager_append {P Q R : Position n A} {p₁ : Play n A a P Q} {p₂ : Play n A a Q R}
    (h₁ : p₁.IsEager) (h₂ : p₂.IsEager) : (p₁.append p₂).IsEager := by
  induction p₁ with
  | nil _ => exact h₂
  | cons s rest ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem isEager_snoc {P Q R : Position n A} {p : Play n A a P Q} {s : Step n A a Q R}
    (hp : p.IsEager) (hs : s.IsEager) : (p.snoc s).IsEager :=
  isEager_append hp ⟨hs, trivial⟩

/-- Every play increases the total tile value by `a * length`. -/
theorem totalValue_eq : {P Q : Position n A} → (p : Play n A a P Q) →
    Q.totalValue = P.totalValue + a * p.length
  | _, _, .nil _ => by simp
  | _, _, .cons s rest => by
    rw [totalValue_eq rest, s.totalValue_eq, length_cons]
    ring

/-- Taking the first `k` steps of a play (with `k ≤ p.length`). -/
theorem exists_prefix : {P Q : Position n A} → (p : Play n A a P Q) → {k : ℕ} →
    k ≤ p.length → ∃ R : Position n A, ∃ p₁ : Play n A a P R, p₁.length = k
  | P, _, _, 0, _ => ⟨P, .nil P, rfl⟩
  | _, _, .nil _, k + 1, hk => by simp at hk
  | _, _, .cons s rest, k + 1, hk => by
    have hk' : k ≤ rest.length := Nat.le_of_succ_le_succ hk
    rcases exists_prefix rest hk' with ⟨R, p₁, hlen⟩
    exact ⟨R, .cons s p₁, by simp [hlen]⟩

/-- Splitting a non-empty play into its prefix of length `p.length - 1` and its final step. -/
theorem split_last : {P Q : Position n A} → (p : Play n A a P Q) → 0 < p.length →
    ∃ R : Position n A, ∃ p' : Play n A a P R, ∃ s : Step n A a R Q,
      p'.length + 1 = p.length ∧ (p.IsEager → p'.IsEager ∧ s.IsEager)
  | _, _, .nil _, h => absurd h (Nat.lt_irrefl 0)
  | P, Q, .cons s (.nil _), _ =>
    ⟨P, .nil P, s, rfl, fun h ↦ ⟨trivial, h.1⟩⟩
  | _, _, .cons s (.cons s' rest), _ => by
    rcases split_last (.cons s' rest) (Nat.succ_pos _) with ⟨R, p', slast, hlen, heag⟩
    refine ⟨R, .cons s p', slast, by simp [hlen], fun h ↦ ?_⟩
    have ⟨hp', hsl⟩ := heag h.2
    exact ⟨⟨h.1, hp'⟩, hsl⟩

end Play

/-- A position `P` is reachable in `AGG(n, A, a)` if there is a finite sequence of steps from
the all-empty initial position to `P`. -/
def Reachable (n : ℕ) (A : Set ℕ) (a : ℕ) (P : Position n A) : Prop :=
  Nonempty (Play n A a (Position.empty n A) P)

theorem reachable_iff (n : ℕ) (A : Set ℕ) (a : ℕ) (P : Position n A) :
    Reachable n A a P ↔ Nonempty (Play n A a (Position.empty n A) P) := by rfl

theorem reachable_empty (n : ℕ) (A : Set ℕ) (a : ℕ) :
    Reachable n A a (Position.empty n A) :=
  ⟨Play.nil _⟩

theorem reachable_step {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q : Position n A}
    (h : Reachable n A a P) (s : Step n A a P Q) :
    Reachable n A a Q := by
  rcases h with ⟨p⟩
  exact ⟨p.snoc s⟩

theorem reachable_totalValue_le {n : ℕ} {A : Set ℕ} {P : Position n A}
    (h : Reachable n A 1 P) {k : ℕ} (hk : k ≤ P.totalValue) :
    ∃ Q : Position n A, Reachable n A 1 Q ∧ Q.totalValue = k := by
  rcases h with ⟨p⟩
  have hlen : p.length = P.totalValue := by
    have htv := p.totalValue_eq
    rw [Position.empty_totalValue, zero_add, one_mul] at htv
    exact htv.symm
  rw [← hlen] at hk
  rcases p.exists_prefix hk with ⟨Q, p₁, hp₁⟩
  refine ⟨Q, ⟨p₁⟩, ?_⟩
  have htv := p₁.totalValue_eq
  rw [Position.empty_totalValue, zero_add, one_mul, hp₁] at htv
  exact htv

/-- Value `x` is reachable as a single tile in `AGG(n, A)` (one cell holding `x` and `n - 1`
empty cells). -/
def ReachableSingle (n : ℕ) (A : Set ℕ) (x : ℕ) : Prop :=
  ∃ (c : Fin n) (hx : x ∈ A), Reachable n A 1 (Position.singleTile c x hx)

theorem reachableSingle_iff (n : ℕ) (A : Set ℕ) (x : ℕ) :
    ReachableSingle n A x ↔
      ∃ (c : Fin n) (hx : x ∈ A), Reachable n A 1 (Position.singleTile c x hx) := by
  rfl

theorem reachableSingle_one {n : ℕ} {A : Set ℕ} (hn : 0 < n) (h1 : 1 ∈ A) :
    ReachableSingle n A 1 := by
  let c : Fin n := ⟨0, hn⟩
  refine ⟨c, h1, ?_⟩
  have hstep : Step n A 1 (Position.empty n A) (Position.singleTile c 1 h1) := by
    have heq : (Position.empty n A).placeTile c 1 h1 = Position.singleTile c 1 h1 := by
      ext i : 2
      by_cases hic : i = c <;> simp [hic]
    exact heq ▸ Step.placeOnly (Position.empty n A) c rfl 1 h1
  exact reachable_step (reachable_empty n A 1) hstep

theorem reachableSingle_zero (A : Set ℕ) (x : ℕ) : ¬ ReachableSingle 0 A x := by
  rintro ⟨c, _, _⟩
  exact Fin.elim0 c

/-- The single-tile reachability threshold `Single(n, A) ∈ ℕ∞`, defined as the supremum of all
tile values `x ∈ A` reachable as a single tile in `AGG(n, A)`. In particular `single 0 A = 0`. -/
noncomputable def single (n : ℕ) (A : Set ℕ) : ℕ∞ :=
  ⨆ x ∈ {x : ℕ | ReachableSingle n A x}, (x : ℕ∞)

/-- The maximum achievable total tile value `Total(n, A) ∈ ℕ∞` across all reachable positions of
`AGG(n, A)`. -/
noncomputable def total (n : ℕ) (A : Set ℕ) : ℕ∞ :=
  ⨆ P ∈ {P : Position n A | Reachable n A 1 P}, (P.totalValue : ℕ∞)

@[simp]
theorem single_zero (A : Set ℕ) : single 0 A = 0 := by
  unfold single
  have hempty : {x : ℕ | ReachableSingle 0 A x} = ∅ := by
    ext x
    simp [reachableSingle_zero]
  rw [hempty]
  simp

@[simp]
theorem total_zero (A : Set ℕ) : total 0 A = 0 := by
  unfold total
  apply le_antisymm
  · refine iSup₂_le fun P _ ↦ ?_
    have hP : P = Position.empty 0 A := by ext i; exact Fin.elim0 i
    simp [hP]
  · exact bot_le

theorem le_single_of_reachableSingle {n : ℕ} {A : Set ℕ} {x : ℕ} (h : ReachableSingle n A x) :
    (x : ℕ∞) ≤ single n A :=
  le_iSup₂ (f := fun (y : ℕ) (_ : y ∈ {y : ℕ | ReachableSingle n A y}) ↦ (y : ℕ∞)) x h

theorem single_le_iff {n : ℕ} {A : Set ℕ} {b : ℕ∞} :
    single n A ≤ b ↔ ∀ x : ℕ, ReachableSingle n A x → (x : ℕ∞) ≤ b := by
  unfold single
  simp only [iSup_le_iff, Set.mem_ofPred_eq]

theorem le_total_of_reachable {n : ℕ} {A : Set ℕ} {P : Position n A} (h : Reachable n A 1 P) :
    (P.totalValue : ℕ∞) ≤ total n A :=
  le_iSup₂ (f := fun (Q : Position n A) (_ : Q ∈ {Q : Position n A | Reachable n A 1 Q}) ↦
    (Q.totalValue : ℕ∞)) P h

theorem total_le_iff {n : ℕ} {A : Set ℕ} {b : ℕ∞} :
    total n A ≤ b ↔ ∀ P : Position n A, Reachable n A 1 P → (P.totalValue : ℕ∞) ≤ b := by
  unfold total
  simp only [iSup_le_iff, Set.mem_ofPred_eq]

/-- The next larger element of `A` strictly above `x`, or `⊤` if `x` is an upper bound of `A`. -/
noncomputable def nextElem (A : Set ℕ) (x : ℕ) : ℕ∞ :=
  ⨅ z ∈ {z ∈ A | x < z}, (z : ℕ∞)

/-- The gap between `x` and the next larger element of `A` (`⊤` if `x` is maximal in `A`). -/
noncomputable def gap (A : Set ℕ) (x : ℕ) : ℕ∞ :=
  nextElem A x - (x : ℕ∞)

/-- The smallest member of `A` whose gap to the next larger member of `A` strictly exceeds `t`,
or `⊤` if no such member exists. -/
noncomputable def minGapExceeding (A : Set ℕ) (t : ℕ∞) : ℕ∞ :=
  ⨅ x ∈ {x ∈ A | t < gap A x}, (x : ℕ∞)

theorem nextElem_eq_of_isLeast {A : Set ℕ} {x y : ℕ} (hy : IsLeast {z ∈ A | x < z} y) :
    nextElem A x = (y : ℕ∞) := by
  unfold nextElem
  apply le_antisymm
  · exact iInf₂_le y hy.1
  · refine le_iInf₂ fun z hz ↦ ?_
    exact Nat.cast_le.mpr (hy.2 hz)

theorem nextElem_eq_top_iff {A : Set ℕ} {x : ℕ} :
    nextElem A x = ⊤ ↔ ∀ z ∈ A, z ≤ x := by
  unfold nextElem
  constructor
  · intro h z hz
    by_contra hlt
    have hle : (⨅ w ∈ {w ∈ A | x < w}, (w : ℕ∞)) ≤ (z : ℕ∞) :=
      iInf₂_le z ⟨hz, Nat.lt_of_not_ge hlt⟩
    rw [h] at hle
    exact (ENat.natCast_lt_top z).not_ge hle
  · intro h
    have hempty : {z ∈ A | x < z} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      exact h z
    rw [hempty]
    simp

theorem lt_nextElem_iff {A : Set ℕ} {x m : ℕ} :
    (m : ℕ∞) < nextElem A x ↔ ∀ z ∈ A, x < z → m < z := by
  constructor
  · intro h z hz hxz
    have hle : nextElem A x ≤ (z : ℕ∞) :=
      iInf₂_le (f := fun (w : ℕ) (_ : w ∈ {w ∈ A | x < w}) ↦ (w : ℕ∞)) z ⟨hz, hxz⟩
    exact Nat.cast_lt.mp (lt_of_lt_of_le h hle)
  · intro h
    by_cases hne : ({z ∈ A | x < z} : Set ℕ).Nonempty
    · classical
      let y := Nat.find hne
      have hy_mem : y ∈ {z ∈ A | x < z} := Nat.find_spec hne
      have hy_least : IsLeast {z ∈ A | x < z} y :=
        ⟨hy_mem, fun z hz ↦ Nat.find_min' hne hz⟩
      rw [nextElem_eq_of_isLeast hy_least]
      exact Nat.cast_lt.mpr (h y hy_mem.1 hy_mem.2)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have htop : nextElem A x = ⊤ := by unfold nextElem; rw [hne]; simp
      rw [htop]
      exact ENat.natCast_lt_top m

theorem gap_eq_of_isLeast {A : Set ℕ} {x y : ℕ} (hy : IsLeast {z ∈ A | x < z} y) :
    gap A x = ((y - x : ℕ) : ℕ∞) := by
  unfold gap
  rw [nextElem_eq_of_isLeast hy, ← ENat.natCast_sub]

theorem gap_eq_top_of_forall_le {A : Set ℕ} {x : ℕ} (h : ∀ z ∈ A, z ≤ x) :
    gap A x = ⊤ := by
  unfold gap
  rw [nextElem_eq_top_iff.mpr h]
  exact WithTop.top_sub_coe

theorem add_lt_nextElem_iff_lt_gap {A : Set ℕ} {x u : ℕ} :
    ((x + u : ℕ) : ℕ∞) < nextElem A x ↔ (u : ℕ∞) < gap A x := by
  by_cases hne : ({z ∈ A | x < z} : Set ℕ).Nonempty
  · classical
    let y := Nat.find hne
    have hy_mem : y ∈ {z ∈ A | x < z} := Nat.find_spec hne
    have hy_least : IsLeast {z ∈ A | x < z} y :=
      ⟨hy_mem, fun z hz ↦ Nat.find_min' hne hz⟩
    rw [nextElem_eq_of_isLeast hy_least, gap_eq_of_isLeast hy_least, Nat.cast_lt, Nat.cast_lt]
    have hxy : x < y := hy_mem.2
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ z ∈ A, z ≤ x := by
      intro z hz
      by_contra hlt
      have : z ∈ ({w ∈ A | x < w} : Set ℕ) := ⟨hz, Nat.lt_of_not_ge hlt⟩
      rw [hne] at this
      exact this
    rw [nextElem_eq_top_iff.mpr hall, gap_eq_top_of_forall_le hall]
    simp

theorem minGapExceeding_top (A : Set ℕ) : minGapExceeding A ⊤ = ⊤ := by
  unfold minGapExceeding
  have hempty : {x ∈ A | (⊤ : ℕ∞) < gap A x} = ∅ := by
    ext x; simp
  rw [hempty]
  simp

theorem minGapExceeding_eq_of_isLeast {A : Set ℕ} {t : ℕ∞} {x : ℕ}
    (hx : IsLeast {z ∈ A | t < gap A z} x) :
    minGapExceeding A t = (x : ℕ∞) := by
  unfold minGapExceeding
  apply le_antisymm
  · exact iInf₂_le x hx.1
  · refine le_iInf₂ fun z hz ↦ ?_
    exact Nat.cast_le.mpr (hx.2 hz)

theorem minGapExceeding_eq_top_iff {A : Set ℕ} {t : ℕ∞} :
    minGapExceeding A t = ⊤ ↔ ∀ x ∈ A, gap A x ≤ t := by
  unfold minGapExceeding
  constructor
  · intro h x hx
    by_contra hlt
    have hle : (⨅ z ∈ {z ∈ A | t < gap A z}, (z : ℕ∞)) ≤ (x : ℕ∞) :=
      iInf₂_le x ⟨hx, lt_of_not_ge hlt⟩
    rw [h] at hle
    exact (ENat.natCast_lt_top x).not_ge hle
  · intro h
    have hempty : {x ∈ A | t < gap A x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      exact h x
    rw [hempty]
    simp

theorem minGapExceeding_le_of_mem {A : Set ℕ} {t : ℕ∞} {x : ℕ} (hx : x ∈ A) (hgap : t < gap A x) :
    minGapExceeding A t ≤ (x : ℕ∞) :=
  iInf₂_le (f := fun (z : ℕ) (_ : z ∈ {z ∈ A | t < gap A z}) ↦ (z : ℕ∞)) x ⟨hx, hgap⟩

theorem le_minGapExceeding_iff {A : Set ℕ} {t b : ℕ∞} :
    b ≤ minGapExceeding A t ↔ ∀ x ∈ A, t < gap A x → b ≤ (x : ℕ∞) := by
  unfold minGapExceeding
  simp only [le_iInf_iff, Set.mem_ofPred_eq, and_imp]

end Papers.arxiv_1804_07396
