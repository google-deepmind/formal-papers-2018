module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.OptimalStrategy
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange

/-!
# Simulation of Sliding-Tile Games by Abstract Generalized Games

This module formalizes Observation (simulation by abstract games) from Section 2
(`main.tex:139-144`) of David Eppstein, *"Making Change in 2048"* (`arXiv:1804.07396`):
with the newly placed tile value fixed to `a ∈ A`, every move of a 2D sliding-tile game
(including 2048, Threes, Fives, and 987) is simulated by a step of `AGG(h * w, A, a)` up to
cell permutation, so every upper bound on move count, total value, or maximum single tile value
in `AGG(h * w, A, 1)` applies directly to the sliding-tile game.

## Main definitions

* `GridPosition h w A` — an `h × w` board whose occupied cells carry values in `A`.
* `Direction` — the four cardinal tilt directions (`left`, `right`, `up`, `down`).
* `mergeAdjacent compat` — standard sliding-tile line merge of adjacent compatible pairs.
* `SlidingStep`, `SlidingPlay` — steps and plays of a 2D sliding-tile game with pair-merge rule
  `compat`.
* Concrete tile sets and merge rules for 2048, Threes, Fives, and 987.

## Main results

* `slidingStep_simulates_agg` and `slidingPlay_simulates_agg` — every reachable board in a
  sliding-tile game maps to a reachable position in `AGG(h * w, A, a)` of the same step length.
* `slidingPlay_length_le_total`, `slidingPlay_totalValue_le_total`, and
  `slidingPlay_tile_le_single` — upper bounds on moves, total score, and single tile values
  inherited from `AGG(h * w, A)`.
-/

public section

namespace Papers.arxiv_1804_07396

/-- An `h × w` grid board with allowable tile value set `A`. -/
@[ext]
structure GridPosition (h w : ℕ) (A : Set ℕ) where
  /-- Tile value (or `none` if empty) at row `r`, column `c`. -/
  board : Fin h → Fin w → Option ℕ
  /-- Every occupied cell holds a value in `A`. -/
  valid : ∀ r c v, board r c = some v → v ∈ A

namespace GridPosition

variable {h w : ℕ} {A : Set ℕ}

/-- The all-empty `h × w` grid board. -/
def empty (h w : ℕ) (A : Set ℕ) : GridPosition h w A where
  board := fun _ _ ↦ none
  valid := fun _ _ _ hv ↦ by cases hv

/-- Placing a tile of value `a ∈ A` at coordinates `(r, c)`. -/
def placeTile (G : GridPosition h w A) (r : Fin h) (c : Fin w) (a : ℕ) (ha : a ∈ A) :
    GridPosition h w A where
  board := fun r' c' ↦ if r' = r ∧ c' = c then some a else G.board r' c'
  valid := by
    intro r' c' v hv
    by_cases hrc : r' = r ∧ c' = c
    · rcases hrc with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Option.some.injEq] at hv
      exact hv ▸ ha
    · simp only [hrc, ↓reduceIte] at hv
      exact G.valid r' c' v hv

/-- Flattening an `h × w` grid board to an `(h * w)`-cell abstract game position via
`finProdFinEquiv`. -/
def toPosition (G : GridPosition h w A) : Position (h * w) A where
  cells := fun i ↦ G.board (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  valid := fun _ v hv ↦ G.valid _ _ v hv

@[simp]
theorem toPosition_empty :
    (GridPosition.empty h w A).toPosition = Position.empty (h * w) A := by
  ext i : 2
  rw [Position.empty_cells]
  rfl

@[simp]
theorem toPosition_cells (G : GridPosition h w A) (r : Fin h) (c : Fin w) :
    G.toPosition.cells (finProdFinEquiv (r, c)) = G.board r c := by
  change G.board (finProdFinEquiv.symm (finProdFinEquiv (r, c))).1
    (finProdFinEquiv.symm (finProdFinEquiv (r, c))).2 = G.board r c
  rw [Equiv.symm_apply_apply]

theorem toPosition_placeTile (G : GridPosition h w A) (r : Fin h) (c : Fin w)
    (a : ℕ) (ha : a ∈ A) :
    (G.placeTile r c a ha).toPosition = G.toPosition.placeTile (finProdFinEquiv (r, c)) a ha := by
  ext i : 2
  rcases finProdFinEquiv.surjective i with ⟨⟨r', c'⟩, rfl⟩
  rw [toPosition_cells]
  by_cases hrc : r' = r ∧ c' = c
  · rcases hrc with ⟨rfl, rfl⟩
    simp [placeTile]
  · have hne : finProdFinEquiv (r', c') ≠ finProdFinEquiv (r, c) := by
      intro heq
      have hp := finProdFinEquiv.injective heq
      exact hrc ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    rw [Position.placeTile_cells_ne _ hne a ha, toPosition_cells]
    simp [placeTile, hrc]

end GridPosition

/-- The four cardinal tilt directions of a 2D sliding-tile board. -/
inductive Direction
  /-- Tilt left (merge along each row from left to right). -/
  | left
  /-- Tilt right (merge along each row from right to left). -/
  | right
  /-- Tilt up (merge along each column from top to bottom). -/
  | up
  /-- Tilt down (merge along each column from bottom to top). -/
  | down
  deriving DecidableEq

/-- Standard sliding-tile merge along a single compressed list of nonempty tile values:
adjacent compatible pairs `(x, y)` merge into `x + y`, with each tile merging at most once. -/
def mergeAdjacent (compat : ℕ → ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if compat x y then (x + y) :: mergeAdjacent compat rest
    else x :: mergeAdjacent compat (y :: rest)

theorem mergeAdjacent_length_le (compat : ℕ → ℕ → Bool) :
    ∀ l : List ℕ, (mergeAdjacent compat l).length ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    simp only [mergeAdjacent]
    split_ifs
    · have ih := mergeAdjacent_length_le compat rest
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mergeAdjacent_length_le compat (y :: rest)
      simp only [List.length_cons] at ih ⊢
      omega

theorem mergeAdjacent_mem {A : Set ℕ} {compat : ℕ → ℕ → Bool}
    (hcompat : ∀ x y, compat x y = true → x + y ∈ A) :
    ∀ {l : List ℕ}, (∀ v ∈ l, v ∈ A) → ∀ v ∈ mergeAdjacent compat l, v ∈ A
  | [], _, _, hv => by simp [mergeAdjacent] at hv
  | [x], hl, v, hv => by
    simp only [mergeAdjacent, List.mem_singleton] at hv
    exact hv ▸ hl x (by simp)
  | x :: y :: rest, hl, v, hv => by
    simp only [mergeAdjacent] at hv
    split_ifs at hv with hxy
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | hrest
      · exact hcompat x y hxy
      · exact mergeAdjacent_mem hcompat (fun w hw ↦ hl w (by simp [hw])) v hrest
    · simp only [List.mem_cons] at hv
      rcases hv with hvx | hrest
      · exact hvx ▸ hl x (by simp)
      · exact mergeAdjacent_mem hcompat (fun w hw ↦ hl w (by simp [hw])) v hrest

/-- Sliding a single 1D line `f : Fin m → Option ℕ` toward index `0` (if `rev = false`) or toward
index `m - 1` (if `rev = true`), merging adjacent compatible pairs. -/
def slideLine {m : ℕ} (compat : ℕ → ℕ → Bool) (rev : Bool) (f : Fin m → Option ℕ) :
    Fin m → Option ℕ :=
  let order : List (Fin m) := if rev then (List.finRange m).reverse else List.finRange m
  let vals : List ℕ := order.filterMap f
  let merged : List ℕ := mergeAdjacent compat vals
  fun i ↦
    let idx : ℕ := if rev then m - 1 - i.1 else i.1
    merged[idx]?

/-- Applying a cardinal tilt `dir` to an `h × w` board with merge compatibility rule `compat`. -/
def tiltBoard {h w : ℕ} {A : Set ℕ} (compat : ℕ → ℕ → Bool)
    (hcompat : ∀ x y, compat x y = true → x + y ∈ A)
    (dir : Direction) (G : GridPosition h w A) : GridPosition h w A where
  board :=
    match dir with
    | .left => fun r ↦ slideLine compat false (G.board r)
    | .right => fun r ↦ slideLine compat true (G.board r)
    | .up => fun r c ↦ slideLine compat false (fun r' ↦ G.board r' c) r
    | .down => fun r c ↦ slideLine compat true (fun r' ↦ G.board r' c) r
  valid := by
    have hline : ∀ {m : ℕ} (rev : Bool) (f : Fin m → Option ℕ),
        (∀ i v, f i = some v → v ∈ A) → ∀ i v, slideLine compat rev f i = some v → v ∈ A := by
      intro m rev f hf i v hv
      unfold slideLine at hv
      have hmem : v ∈ mergeAdjacent compat ((if rev then (List.finRange m).reverse
          else List.finRange m).filterMap f) := List.mem_of_getElem? hv
      refine mergeAdjacent_mem hcompat ?_ v hmem
      intro u hu
      rw [List.mem_filterMap] at hu
      rcases hu with ⟨j, _, hj⟩
      exact hf j u hj
    cases dir with
    | left => intro r c v hv; exact hline false (G.board r) (G.valid r) c v hv
    | right => intro r c v hv; exact hline true (G.board r) (G.valid r) c v hv
    | up =>
      intro r c v hv
      exact hline false (fun r' ↦ G.board r' c) (fun r' ↦ G.valid r' c) r v hv
    | down =>
      intro r c v hv
      exact hline true (fun r' ↦ G.board r' c) (fun r' ↦ G.valid r' c) r v hv

/-- A single move in a 2D sliding-tile game with allowable tile values `A`, fixed newly placed
tile value `a ∈ A`, and pair-merge rule `compat`: place `a` in an empty cell `(r, c)`, then tilt
the board in one of the four cardinal directions. -/
structure SlidingStep {h w : ℕ} {A : Set ℕ} (compat : ℕ → ℕ → Bool)
    (hcompat : ∀ x y, compat x y = true → x + y ∈ A) (a : ℕ)
    (G G' : GridPosition h w A) where
  /-- Row of the empty cell receiving the new tile `a`. -/
  row : Fin h
  /-- Column of the empty cell receiving the new tile `a`. -/
  col : Fin w
  /-- The chosen cell is empty in `G`. -/
  empty_cell : G.board row col = none
  /-- The newly placed tile value `a` belongs to `A`. -/
  ha : a ∈ A
  /-- The cardinal direction in which the board is tilted. -/
  dir : Direction
  /-- `G'` is the result of placing `a` at `(row, col)` and tilting in direction `dir`. -/
  result_eq : G' = tiltBoard compat hcompat dir (G.placeTile row col a ha)

/-- A finite sequence of moves in a 2D sliding-tile game. -/
inductive SlidingPlay {h w : ℕ} {A : Set ℕ} (compat : ℕ → ℕ → Bool)
    (hcompat : ∀ x y, compat x y = true → x + y ∈ A) (a : ℕ) :
    GridPosition h w A → GridPosition h w A → Type
  /-- Zero moves staying at `G`. -/
  | nil (G : GridPosition h w A) : SlidingPlay compat hcompat a G G
  /-- One sliding step followed by a sliding play. -/
  | cons {G₁ G₂ G₃ : GridPosition h w A}
      (s : SlidingStep compat hcompat a G₁ G₂)
      (rest : SlidingPlay compat hcompat a G₂ G₃) :
      SlidingPlay compat hcompat a G₁ G₃

namespace SlidingPlay

/-- Number of moves in a sliding play. -/
def length {h w : ℕ} {A : Set ℕ} {compat : ℕ → ℕ → Bool}
    {hcompat : ∀ x y, compat x y = true → x + y ∈ A} {a : ℕ} :
    {G₁ G₂ : GridPosition h w A} → SlidingPlay compat hcompat a G₁ G₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.length + 1

end SlidingPlay

/-! ### Simulating line merges by `MergeOp` -/

/-- Pairwise-merge target map along a `Nodup` list of `(cell, value)` pairs along a single line. -/
private def lineTarget {α : Type*} [DecidableEq α] (compat : ℕ → ℕ → Bool) :
    List (α × ℕ) → α → α
  | [] => id
  | [_] => id
  | (i, x) :: (j, y) :: rest =>
    if compat x y then Function.update (lineTarget compat rest) j i
    else lineTarget compat ((j, y) :: rest)

private theorem lineTarget_of_notMem {α : Type*} [DecidableEq α] (compat : ℕ → ℕ → Bool) :
    ∀ (l : List (α × ℕ)) {k : α}, k ∉ l.map Prod.fst → lineTarget compat l k = k
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | (i, x) :: (j, y) :: rest, k, hk => by
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    simp only [lineTarget]
    split_ifs
    · rw [Function.update_of_ne hk.2.1]
      exact lineTarget_of_notMem compat rest hk.2.2
    · exact lineTarget_of_notMem compat ((j, y) :: rest) (by simp [hk.2.1, hk.2.2])

/-- Specification of `lineTarget` on a `Nodup` list of `(cell, value)` pairs: it is idempotent,
preserves membership in the list, each surviving fiber has size 1 or 2 with sum in `A`, and the
multiset of merged fiber sums equals `mergeAdjacent compat (l.map Prod.snd)`. -/
private theorem lineTarget_spec {α : Type*} [DecidableEq α] {A : Set ℕ}
    (compat : ℕ → ℕ → Bool) (hcompat : ∀ x y, compat x y = true → x + y ∈ A) :
    ∀ (l : List (α × ℕ)) (f : α → ℕ),
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, f p.1 = p.2 ∧ p.2 ∈ A) →
      (∀ p ∈ l, lineTarget compat l p.1 ∈ l.map Prod.fst) ∧
      (∀ p ∈ l, lineTarget compat l (lineTarget compat l p.1) = lineTarget compat l p.1) ∧
      (∀ p ∈ l, lineTarget compat l p.1 = p.1 →
        (∑ q ∈ (l.map Prod.fst).toFinset.filter (fun k ↦ lineTarget compat l k = p.1), f q) ∈ A) ∧
      (((l.map Prod.fst).filter (fun k ↦ decide (lineTarget compat l k = k))).map
        (fun k ↦ ∑ q ∈ (l.map Prod.fst).toFinset.filter (fun r ↦ lineTarget compat l r = k),
          f q) : Multiset ℕ) = (mergeAdjacent compat (l.map Prod.snd) : Multiset ℕ)
  | [], _, _, _ => by simp [mergeAdjacent]
  | [(i, x)], f, _, hval => by
    have hi := hval (i, x) (by simp)
    have hfilt : (([(i, x)].map Prod.fst).toFinset.filter
        (fun k ↦ lineTarget compat [(i, x)] k = i)) = {i} := by
      ext q
      simp [lineTarget]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp [lineTarget]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp [lineTarget]
    · intro p hp _
      simp only [List.mem_singleton] at hp; subst hp
      rw [hfilt, Finset.sum_singleton, hi.1]
      exact hi.2
    · simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, lineTarget,
        id_eq, decide_true, ↓reduceIte, mergeAdjacent, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq]
      have hfilt' : ({i} : Finset α).filter (fun r ↦ r = i) = {i} := by
        ext q; simp
      rw [hfilt', Finset.sum_singleton, hi.1]
  | (i, x) :: (j, y) :: rest, f, hnd, hval => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hij, hi_rest⟩, hj_rest, hnd_rest⟩
    have hi_val := hval (i, x) (by simp)
    have hj_val := hval (j, y) (by simp)
    have hrest_val : ∀ p ∈ rest, f p.1 = p.2 ∧ p.2 ∈ A :=
      fun p hp ↦ hval p (by simp [hp])
    by_cases hxy : compat x y = true
    · have hih := lineTarget_spec compat hcompat rest f hnd_rest hrest_val
      rcases hih with ⟨hmem_r, hidem_r, hsum_r, hms_r⟩
      have ht_eq : lineTarget compat ((i, x) :: (j, y) :: rest) =
          Function.update (lineTarget compat rest) j i := by
        simp [lineTarget, hxy]
      have hti : lineTarget compat ((i, x) :: (j, y) :: rest) i = i := by
        rw [ht_eq, Function.update_of_ne hij, lineTarget_of_notMem compat rest hi_rest]
      have htj : lineTarget compat ((i, x) :: (j, y) :: rest) j = i := by
        rw [ht_eq, Function.update_self]
      have htr : ∀ k ∈ rest.map Prod.fst,
          lineTarget compat ((i, x) :: (j, y) :: rest) k = lineTarget compat rest k := by
        intro k hk
        have hkj : k ≠ j := fun h ↦ hj_rest (h ▸ hk)
        rw [ht_eq, Function.update_of_ne hkj]
      have htr_ne_i : ∀ k ∈ rest.map Prod.fst, lineTarget compat rest k ≠ i := by
        intro k hk
        rw [List.mem_map] at hk
        rcases hk with ⟨p, hp, rfl⟩
        intro heq
        exact hi_rest (heq ▸ hmem_r p hp)
      have htr_ne_j : ∀ k ∈ rest.map Prod.fst, lineTarget compat rest k ≠ j := by
        intro k hk
        rw [List.mem_map] at hk
        rcases hk with ⟨p, hp, rfl⟩
        intro heq
        exact hj_rest (heq ▸ hmem_r p hp)
      have hfilt_i : (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
          (fun k ↦ lineTarget compat ((i, x) :: (j, y) :: rest) k = i) = {i, j} := by
        ext k
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
          List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hk | hk | hk, htk⟩
          · exact Or.inl hk
          · exact Or.inr hk
          · rw [htr k hk] at htk
            exact absurd htk (htr_ne_i k hk)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hti⟩
          · exact ⟨Or.inr (Or.inl rfl), htj⟩
      have hfilt_r : ∀ k ∈ rest.map Prod.fst,
          (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
            (fun r ↦ lineTarget compat ((i, x) :: (j, y) :: rest) r = k) =
          (rest.map Prod.fst).toFinset.filter (fun r ↦ lineTarget compat rest r = k) := by
        intro k hk
        have hki : k ≠ i := fun h ↦ hi_rest (h ▸ hk)
        ext r
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
          List.mem_toFinset]
        constructor
        · rintro ⟨rfl | rfl | hr, htr'⟩
          · rw [hti] at htr'; exact absurd htr'.symm hki
          · rw [htj] at htr'; exact absurd htr'.symm hki
          · rw [htr r hr] at htr'; exact ⟨hr, htr'⟩
        · rintro ⟨hr, htr'⟩
          exact ⟨Or.inr (Or.inr hr), by rwa [htr r hr]⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · rw [hti]; simp
        · rw [htj]; simp
        · rw [htr p.1 (List.mem_map_of_mem hp)]
          simp [hmem_r p hp]
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · rw [hti, hti]
        · rw [htj, hti]
        · have hp_mem := List.mem_map_of_mem (f := Prod.fst) hp
          rw [htr p.1 hp_mem, htr _ (hmem_r p hp), hidem_r p hp]
      · intro p hp hfix
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · rw [hfilt_i, Finset.sum_pair hij, hi_val.1, hj_val.1]
          exact hcompat x y hxy
        · rw [htj] at hfix; exact absurd hfix hij
        · have hp_mem := List.mem_map_of_mem (f := Prod.fst) hp
          rw [htr p.1 hp_mem] at hfix
          rw [hfilt_r p.1 hp_mem]
          exact hsum_r p hp hfix
      · have hflt_eq : (rest.map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((i, x) :: (j, y) :: rest) k = k)) =
          (rest.map Prod.fst).filter (fun k ↦ decide (lineTarget compat rest k = k)) := by
          refine List.filter_congr fun k hk ↦ ?_
          rw [htr k hk]
        have hmap_eq : ((rest.map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat rest k = k))).map
            (fun k ↦ ∑ q ∈ (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
              (fun r ↦ lineTarget compat ((i, x) :: (j, y) :: rest) r = k), f q) =
          ((rest.map Prod.fst).filter (fun k ↦ decide (lineTarget compat rest k = k))).map
            (fun k ↦ ∑ q ∈ (rest.map Prod.fst).toFinset.filter
              (fun r ↦ lineTarget compat rest r = k), f q) := by
          refine List.map_congr_left fun k hk ↦ ?_
          rw [List.mem_filter] at hk
          rw [hfilt_r k hk.1]
        have hhead : (∑ q ∈ (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
            (fun r ↦ lineTarget compat ((i, x) :: (j, y) :: rest) r = i), f q) = x + y := by
          rw [hfilt_i, Finset.sum_pair hij, hi_val.1, hj_val.1]
        have hfull : ((((i, x) :: (j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((i, x) :: (j, y) :: rest) k = k))) =
          i :: (rest.map Prod.fst).filter (fun k ↦ decide (lineTarget compat rest k = k)) := by
          rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
          simp only [hti, htj, decide_true, ↓reduceIte,
            show decide (i = j) = false from decide_eq_false hij, Bool.false_eq_true, hflt_eq]
        rw [hfull, List.map_cons, hhead, hmap_eq]
        simp only [List.map_cons, mergeAdjacent, hxy, ↓reduceIte]
        exact congrArg ((x + y) ::ₘ ·) hms_r
    · -- `compat x y = false`: `i` stays fixed alone, recurse on `(j, y) :: rest`.
      have hnd_tail : (((j, y) :: rest).map Prod.fst).Nodup := by
        simp [hj_rest, hnd_rest]
      have htail_val : ∀ p ∈ (j, y) :: rest, f p.1 = p.2 ∧ p.2 ∈ A :=
        fun p hp ↦ hval p (by simp [hp])
      have hih := lineTarget_spec compat hcompat ((j, y) :: rest) f hnd_tail htail_val
      rcases hih with ⟨hmem_t, hidem_t, hsum_t, hms_t⟩
      have ht_eq : lineTarget compat ((i, x) :: (j, y) :: rest) =
          lineTarget compat ((j, y) :: rest) := by
        simp [lineTarget, hxy]
      have hi_not_tail : i ∉ ((j, y) :: rest).map Prod.fst := by simp [hij, hi_rest]
      have hti : lineTarget compat ((i, x) :: (j, y) :: rest) i = i := by
        rw [ht_eq, lineTarget_of_notMem compat _ hi_not_tail]
      have htt_ne_i : ∀ k ∈ ((j, y) :: rest).map Prod.fst,
          lineTarget compat ((j, y) :: rest) k ≠ i := by
        intro k hk
        rw [List.mem_map] at hk
        rcases hk with ⟨p, hp, rfl⟩
        intro heq
        exact hi_not_tail (heq ▸ hmem_t p hp)
      have hfilt_i : (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
          (fun k ↦ lineTarget compat ((i, x) :: (j, y) :: rest) k = i) = {i} := by
        ext k
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
          List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hk | hk, htk⟩
          · exact hk
          · rw [ht_eq] at htk
            exact absurd htk (htt_ne_i k (by simpa using hk))
        · rintro rfl; exact ⟨Or.inl rfl, hti⟩
      have hfilt_t : ∀ k ∈ ((j, y) :: rest).map Prod.fst,
          (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
            (fun r ↦ lineTarget compat ((i, x) :: (j, y) :: rest) r = k) =
          (((j, y) :: rest).map Prod.fst).toFinset.filter
            (fun r ↦ lineTarget compat ((j, y) :: rest) r = k) := by
        intro k hk
        have hki : k ≠ i := fun h ↦ hi_not_tail (h ▸ hk)
        ext r
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
          List.mem_toFinset]
        constructor
        · rintro ⟨rfl | hr, htr'⟩
          · rw [hti] at htr'; exact absurd htr'.symm hki
          · rw [ht_eq] at htr'; exact ⟨hr, htr'⟩
        · rintro ⟨hr, htr'⟩
          exact ⟨Or.inr hr, by rwa [ht_eq]⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hti]; simp
        · rw [ht_eq]; exact List.mem_cons_of_mem i (hmem_t p hp)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hti, hti]
        · rw [ht_eq]; exact hidem_t p hp
      · intro p hp hfix
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hfilt_i, Finset.sum_singleton, hi_val.1]; exact hi_val.2
        · rw [ht_eq] at hfix
          rw [hfilt_t p.1 (List.mem_map_of_mem hp)]
          exact hsum_t p hp hfix
      · have hhead : (∑ q ∈ (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
            (fun r ↦ lineTarget compat ((i, x) :: (j, y) :: rest) r = i), f q) = x := by
          rw [hfilt_i, Finset.sum_singleton, hi_val.1]
        have hflt_eq : ((((j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((i, x) :: (j, y) :: rest) k = k))) =
          ((((j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((j, y) :: rest) k = k))) := by
          simp [ht_eq]
        have hmap_eq : ((((j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((i, x) :: (j, y) :: rest) k = k))).map
            (fun k ↦ ∑ q ∈ (((i, x) :: (j, y) :: rest).map Prod.fst).toFinset.filter
              (fun r ↦ lineTarget compat ((i, x) :: (j, y) :: rest) r = k), f q) =
          ((((j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((j, y) :: rest) k = k))).map
            (fun k ↦ ∑ q ∈ (((j, y) :: rest).map Prod.fst).toFinset.filter
              (fun r ↦ lineTarget compat ((j, y) :: rest) r = k), f q) := by
          rw [hflt_eq]
          refine List.map_congr_left fun k hk ↦ ?_
          rw [List.mem_filter] at hk
          rw [hfilt_t k hk.1]
        have hfull : ((((i, x) :: (j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((i, x) :: (j, y) :: rest) k = k))) =
          i :: (((j, y) :: rest).map Prod.fst).filter
            (fun k ↦ decide (lineTarget compat ((i, x) :: (j, y) :: rest) k = k)) := by
          rw [List.map_cons, List.filter_cons]
          simp [hti]
        rw [hfull, List.map_cons, hhead, hmap_eq]
        simp only [List.map_cons, mergeAdjacent, hxy, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (x ::ₘ ·) hms_t

/-- The multiset of nonempty values of `slideLine compat rev f` equals
`mergeAdjacent compat (order.filterMap f)`. -/
private theorem slideLine_multiset {m : ℕ} (compat : ℕ → ℕ → Bool) (rev : Bool)
    (f : Fin m → Option ℕ) :
    ((Finset.univ.val.map (slideLine compat rev f)).filterMap id) =
      (mergeAdjacent compat ((if rev then (List.finRange m).reverse
        else List.finRange m).filterMap f) : Multiset ℕ) := by
  set order : List (Fin m) := if rev then (List.finRange m).reverse else List.finRange m
  set merged : List ℕ := mergeAdjacent compat (order.filterMap f)
  have hlen : merged.length ≤ m := by
    calc merged.length ≤ (order.filterMap f).length := mergeAdjacent_length_le compat _
      _ ≤ order.length := List.length_filterMap_le f order
      _ = m := by
        dsimp only [order]
        split_ifs <;> simp
  have hperm_univ :
      (Finset.univ.val : Multiset (Fin m)) = (List.finRange m : Multiset (Fin m)) := by
    classical
    ext x
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ x), Multiset.coe_count,
        List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange x)]
  rw [hperm_univ]
  have hmap_idx : ((List.finRange m).map (fun i : Fin m ↦ if rev then m - 1 - i.1 else i.1) :
      Multiset ℕ) = (List.range m : Multiset ℕ) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk₁ _
        simp only [List.length_map, List.length_finRange] at hk₁
        simp
    · simp only [↓reduceIte]
      have hrev : (List.finRange m).map (fun i : Fin m ↦ m - 1 - i.1) = (List.range m).reverse := by
        apply List.ext_getElem
        · simp
        · intro k hk₁ _
          simp only [List.length_map, List.length_finRange] at hk₁
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_reverse,
            List.length_range, List.getElem_range, Fin.val_cast]
      rw [hrev, ← Multiset.coe_reverse]
      exact congrArg (Coe.coe : List ℕ → Multiset ℕ) (List.reverse_reverse _)
  have hfilter : ((List.finRange m : Multiset (Fin m)).map (slideLine compat rev f)).filterMap id =
      (((List.finRange m).map (fun i : Fin m ↦ if rev then m - 1 - i.1 else i.1) :
        Multiset ℕ).filterMap (fun k ↦ merged[k]?)) := by
    rw [Multiset.map_coe, Multiset.filterMap_coe, Multiset.filterMap_coe]
    congr 1
    rw [List.filterMap_map, List.filterMap_map]
    rfl
  rw [hfilter, hmap_idx, Multiset.filterMap_coe]
  congr 1
  -- `(List.range m).filterMap (merged[·]?) = merged` since `merged.length ≤ m`.
  have haux : ∀ (l : List ℕ) (k : ℕ), l.length ≤ k →
      (List.range k).filterMap (fun idx ↦ l[idx]?) = l := by
    intro l k hlk
    induction k generalizing l with
    | zero =>
      cases l with
      | nil => rfl
      | cons _ _ => simp at hlk
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      by_cases hlt : k < l.length
      · have hle_eq : l.length = k + 1 := by omega
        have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
        rw [hget]
        have hdrop : l.take k ++ [l[k]] = l := by
          have h := List.take_append_getElem hlt
          rw [← hle_eq, List.take_length] at h
          exact h
        have hsame : (List.range k).filterMap (fun idx ↦ l[idx]?) =
            (List.range k).filterMap (fun idx ↦ (l.take k)[idx]?) := by
          refine List.filterMap_congr fun idx hidx ↦ ?_
          rw [List.mem_range] at hidx
          rw [List.getElem?_take_of_lt hidx]
        rw [hsame, ih (l.take k) (by simp), hdrop]
      · have hle' : l.length ≤ k := by omega
        rw [List.getElem?_eq_none hle', List.append_nil]
        exact ih l hle'
  exact haux merged m hlen

/-- Simulating a single 1D line tilt as a `MergeOp` on `Fin m` preserving tile multiset. -/
private theorem exists_mergeOp_of_slideLine {m : ℕ} {A : Set ℕ} (compat : ℕ → ℕ → Bool)
    (hcompat : ∀ x y, compat x y = true → x + y ∈ A) (rev : Bool)
    (P : Position m A) :
    ∃ (Q : Position m A), Nonempty (MergeOp m A P Q) ∧
      Q.tileMultiset =
        (mergeAdjacent compat ((if rev then (List.finRange m).reverse
          else List.finRange m).filterMap P.cells) : Multiset ℕ) := by
  let order : List (Fin m) := if rev then (List.finRange m).reverse else List.finRange m
  let pairs : List (Fin m × ℕ) := order.filterMap fun i ↦ (P.cells i).map (i, ·)
  have hpairs_fst_mem : ∀ i : Fin m, i ∈ pairs.map Prod.fst ↔ P.cells i ≠ none := by
    intro i
    simp only [pairs, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨⟨i', v⟩, ⟨j, _, hj⟩, rfl⟩
      cases hc : P.cells j with
      | none => simp [hc] at hj
      | some w =>
        simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨rfl, rfl⟩
        simp [hc]
    · intro hi
      cases hc : P.cells i with
      | none => exact absurd hc hi
      | some v =>
        refine ⟨(i, v), ⟨i, ?_, by simp [hc]⟩, rfl⟩
        dsimp only [order]
        split_ifs <;> simp
  have hpairs_nd : (pairs.map Prod.fst).Nodup := by
    have hsub : List.Sublist (pairs.map Prod.fst) order := by
      have haux : ∀ l : List (Fin m),
          List.Sublist ((l.filterMap fun i ↦ (P.cells i).map (i, ·)).map Prod.fst) l := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          cases hc : P.cells a with
          | none =>
            simp only [List.filterMap_cons, hc, Option.map_none]
            exact ih.trans (List.sublist_cons_self a t)
          | some v =>
            simp only [List.filterMap_cons, hc, Option.map_some, List.map_cons]
            exact ih.cons_cons a
      exact haux order
    have hnd_order : order.Nodup := by
      dsimp only [order]
      split_ifs
      · exact List.nodup_reverse.mpr (List.nodup_finRange m)
      · exact List.nodup_finRange m
    exact hsub.nodup hnd_order
  have hpairs_val : ∀ p ∈ pairs, P.tileVal p.1 = p.2 ∧ p.2 ∈ A := by
    intro p hp
    simp only [pairs, List.mem_filterMap] at hp
    rcases hp with ⟨j, _, hj⟩
    cases hc : P.cells j with
    | none => simp [hc] at hj
    | some v =>
      simp only [hc, Option.map_some, Option.some.injEq] at hj
      subst hj
      exact ⟨Position.tileVal_of_some hc, P.valid j v hc⟩
  have hpairs_snd : pairs.map Prod.snd = order.filterMap P.cells := by
    have haux : ∀ l : List (Fin m),
        (l.filterMap fun i ↦ (P.cells i).map (i, ·)).map Prod.snd = l.filterMap P.cells := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        cases hc : P.cells a <;> simp [hc, ih]
    exact haux order
  rcases lineTarget_spec compat hcompat pairs P.tileVal hpairs_nd hpairs_val with
    ⟨hmem, hidem, hsum, hms⟩
  let tgt := lineTarget compat pairs
  have hfinset_eq :
      (pairs.map Prod.fst).toFinset = Finset.univ.filter (fun i ↦ P.cells i ≠ none) := by
    ext i
    simp [hpairs_fst_mem]
  have hfilt_eq : ∀ j : Fin m,
      (pairs.map Prod.fst).toFinset.filter (fun k ↦ tgt k = j) =
      Finset.univ.filter (fun k ↦ P.cells k ≠ none ∧ tgt k = j) := by
    intro j
    rw [hfinset_eq, Finset.filter_filter]
  have hmem_pair : ∀ i, P.cells i ≠ none → ∃ v, (i, v) ∈ pairs := by
    intro i hi
    have h := (hpairs_fst_mem i).mpr hi
    rw [List.mem_map] at h
    rcases h with ⟨⟨i', v⟩, hp, rfl⟩
    exact ⟨v, hp⟩
  have hsum_A : ∀ j, P.cells j ≠ none → tgt j = j →
      (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = j), P.tileVal i) ∈ A := by
    intro j hj htj
    rcases hmem_pair j hj with ⟨v, hp⟩
    rw [← hfilt_eq j]
    exact hsum (j, v) hp htj
  let Q : Position m A :=
    { cells := fun j ↦
        if P.cells j ≠ none ∧ tgt j = j then
          some (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = j), P.tileVal i)
        else none
      valid := by
        intro j v hv
        split_ifs at hv with hc
        cases hv
        exact hsum_A j hc.1 hc.2 }
  let mop : MergeOp m A P Q :=
    { target := tgt
      target_occupied := fun i hi ↦ by
        rcases hmem_pair i hi with ⟨v, hp⟩
        exact (hpairs_fst_mem _).mp (hmem (i, v) hp)
      target_idem := fun i hi ↦ by
        rcases hmem_pair i hi with ⟨v, hp⟩
        exact hidem (i, v) hp
      target_of_none := fun i hi ↦
        lineTarget_of_notMem compat pairs (mt (hpairs_fst_mem i).mp (not_not.mpr hi))
      sum_mem := hsum_A
      result_eq := fun _ ↦ rfl }
  refine ⟨Q, ⟨mop⟩, ?_⟩
  rw [Position.tileMultiset_eq, ← hpairs_snd, ← hms]
  have hQ_ms : (Finset.univ.val.map Q.cells).filterMap id =
      (((Finset.univ.filter (fun j ↦ P.cells j ≠ none ∧ tgt j = j)).val).map
        (fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = j),
          P.tileVal i)) := by
    have haux : ∀ s : Finset (Fin m),
        (s.val.map Q.cells).filterMap id =
        ((s.filter (fun j ↦ P.cells j ≠ none ∧ tgt j = j)).val).map
          (fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = j),
            P.tileVal i) := by
      intro s
      classical
      refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.filterMap_cons,
          Finset.filter_insert]
      by_cases hc : P.cells a ≠ none ∧ tgt a = a
      · have hQa : Q.cells a =
            some (∑ i ∈ Finset.univ.filter (fun i ↦ P.cells i ≠ none ∧ tgt i = a),
              P.tileVal i) := by
          change (if P.cells a ≠ none ∧ tgt a = a then _ else none) = _
          exact ite_eq_left_of_eq_true _ _ (eq_true hc)
        have hnot : a ∉ s.filter (fun j ↦ P.cells j ≠ none ∧ tgt j = j) := by simp [ha]
        rw [hQa, id_eq, ite_eq_left_of_eq_true _ _ (eq_true hc),
            Finset.insert_val_of_notMem hnot, Multiset.map_cons, ih]
        simp only [Option.map_some, Option.getD_some, Multiset.singleton_add]
      · have hQa : Q.cells a = none := by
          change (if P.cells a ≠ none ∧ tgt a = a then _ else none) = none
          exact ite_eq_right_of_eq_false _ _ (eq_false hc)
        rw [hQa, id_eq, ite_eq_right_of_eq_false _ _ (eq_false hc), ih]
        simp only [Option.map_none, Option.getD_none, zero_add]
    exact haux Finset.univ
  rw [hQ_ms]
  have hset_eq : (Finset.univ.filter (fun j ↦ P.cells j ≠ none ∧ tgt j = j)).val =
      ((pairs.map Prod.fst).filter (fun k ↦ decide (tgt k = k)) : Multiset (Fin m)) := by
    classical
    have hnd_rhs : ((pairs.map Prod.fst).filter (fun k ↦ decide (tgt k = k))).Nodup :=
      hpairs_nd.filter _
    ext x
    by_cases hx : P.cells x ≠ none ∧ tgt x = x
    · have hL : x ∈ (Finset.univ.filter (fun j ↦ P.cells j ≠ none ∧ tgt j = j)).val := by
        simpa [Finset.mem_val] using hx
      have hR : x ∈ (pairs.map Prod.fst).filter (fun k ↦ decide (tgt k = k)) := by
        simp [List.mem_filter, hpairs_fst_mem, hx]
      rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hL, Multiset.coe_count,
          List.count_eq_one_of_mem hnd_rhs hR]
    · have hL : x ∉ (Finset.univ.filter (fun j ↦ P.cells j ≠ none ∧ tgt j = j)).val := by
        simpa [Finset.mem_val] using hx
      have hR : x ∉ (pairs.map Prod.fst).filter (fun k ↦ decide (tgt k = k)) := by
        simp [List.mem_filter, hpairs_fst_mem, hx]
      rw [Multiset.count_eq_zero_of_notMem hL, Multiset.coe_count, List.count_eq_zero.mpr hR]
  rw [hset_eq, Multiset.map_coe]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  rw [hfilt_eq k]

/-- Combining row-wise (or column-wise) `MergeOp`s on a grid into a single `MergeOp` on
`Fin (h * w)`. -/
private theorem exists_mergeOp_of_tilt {h w : ℕ} {A : Set ℕ}
    (compat : ℕ → ℕ → Bool) (hcompat : ∀ x y, compat x y = true → x + y ∈ A)
    (dir : Direction) (G : GridPosition h w A) :
    ∃ (Q : Position (h * w) A), Nonempty (MergeOp (h * w) A G.toPosition Q) ∧
      Q.tileMultiset = (tiltBoard compat hcompat dir G).toPosition.tileMultiset := by
  -- Helper lifting a family of `MergeOp`s along an equivalence `Fin k × Fin m ≃ Fin (h * w)`.
  have hcombine : ∀ {k m : ℕ} (e : Fin k × Fin m ≃ Fin (h * w)) (rev : Bool),
      (∀ r c, (tiltBoard compat hcompat dir G).toPosition.cells (e (r, c)) =
        slideLine compat rev (fun c' ↦ G.toPosition.cells (e (r, c'))) c) →
      ∃ Q : Position (h * w) A, Nonempty (MergeOp (h * w) A G.toPosition Q) ∧
        Q.tileMultiset = (tiltBoard compat hcompat dir G).toPosition.tileMultiset := by
    intro k m e rev hdir
    let rowPos : Fin k → Position m A := fun r ↦
      { cells := fun c ↦ G.toPosition.cells (e (r, c))
        valid := fun c v hv ↦ G.toPosition.valid _ v hv }
    have hrow : ∀ r : Fin k, ∃ Qr : Position m A, Nonempty (MergeOp m A (rowPos r) Qr) ∧
        Qr.tileMultiset =
          (mergeAdjacent compat ((if rev then (List.finRange m).reverse
            else List.finRange m).filterMap (rowPos r).cells) : Multiset ℕ) :=
      fun r ↦ exists_mergeOp_of_slideLine compat hcompat rev (rowPos r)
    choose Qr hmr hms_r using hrow
    have hm : ∀ r : Fin k, MergeOp m A (rowPos r) (Qr r) := fun r ↦ Classical.choice (hmr r)
    let tgt : Fin (h * w) → Fin (h * w) := fun i ↦
      Prod.casesOn (e.symm i) (fun r c ↦ e (r, (hm r).target c))
    have htgt_apply : ∀ (r : Fin k) (c : Fin m), tgt (e (r, c)) = e (r, (hm r).target c) := by
      intro r c
      dsimp only [tgt]
      rw [Equiv.symm_apply_apply]
    have hsum_row : ∀ (r : Fin k) (c : Fin m),
        (∑ i ∈ Finset.univ.filter (fun i ↦ G.toPosition.cells i ≠ none ∧ tgt i = e (r, c)),
          G.toPosition.tileVal i) =
        ∑ c' ∈ Finset.univ.filter (fun c' ↦ (rowPos r).cells c' ≠ none ∧ (hm r).target c' = c),
          (rowPos r).tileVal c' := by
      intro r c
      refine Finset.sum_bij (fun i _ ↦ (e.symm i).2) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases e.surjective i with ⟨⟨r', c'⟩, rfl⟩
        rw [Equiv.symm_apply_apply]
        rw [htgt_apply] at hi
        have hp := e.injective hi.2
        have hr : r' = r := congrArg Prod.fst hp
        have hc : (hm r').target c' = c := congrArg Prod.snd hp
        subst hr
        exact ⟨hi.1, hc⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        rcases e.surjective i₁ with ⟨⟨r₁, c₁⟩, rfl⟩
        rcases e.surjective i₂ with ⟨⟨r₂, c₂⟩, rfl⟩
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq
        rw [htgt_apply] at hi₁ hi₂
        have hr1 : r₁ = r := congrArg Prod.fst (e.injective hi₁.2)
        have hr2 : r₂ = r := congrArg Prod.fst (e.injective hi₂.2)
        subst hr1; subst hr2; subst heq; rfl
      · intro c' hc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        refine ⟨e (r, c'), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc'.1, by rw [htgt_apply, hc'.2]⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases e.surjective i with ⟨⟨r', c'⟩, rfl⟩
        rw [Equiv.symm_apply_apply]
        rw [htgt_apply] at hi
        have hr : r' = r := congrArg Prod.fst (e.injective hi.2)
        subst hr
        rw [Position.tileVal_eq_getD, Position.tileVal_eq_getD]
    let Q : Position (h * w) A :=
      { cells := fun i ↦ Prod.casesOn (e.symm i) (fun r c ↦ (Qr r).cells c)
        valid := by
          intro i v hv
          rcases e.surjective i with ⟨⟨r, c⟩, rfl⟩
          rw [Equiv.symm_apply_apply] at hv
          exact (Qr r).valid c v hv }
    have hQ_apply : ∀ (r : Fin k) (c : Fin m), Q.cells (e (r, c)) = (Qr r).cells c := by
      intro r c
      dsimp only [Q]
      rw [Equiv.symm_apply_apply]
    let mop : MergeOp (h * w) A G.toPosition Q :=
      { target := tgt
        target_occupied := by
          intro i hi
          rcases e.surjective i with ⟨⟨r, c⟩, rfl⟩
          rw [htgt_apply r c]
          exact (hm r).target_occupied c hi
        target_idem := by
          intro i hi
          rcases e.surjective i with ⟨⟨r, c⟩, rfl⟩
          rw [htgt_apply r c, htgt_apply r ((hm r).target c)]
          exact congrArg (fun x ↦ e (r, x)) ((hm r).target_idem c hi)
        target_of_none := by
          intro i hi
          rcases e.surjective i with ⟨⟨r, c⟩, rfl⟩
          rw [htgt_apply r c, (hm r).target_of_none c hi]
        sum_mem := by
          intro j hj htj
          rcases e.surjective j with ⟨⟨r, c⟩, rfl⟩
          rw [htgt_apply r c] at htj
          have hc : (hm r).target c = c := congrArg Prod.snd (e.injective htj)
          rw [hsum_row r c]
          exact (hm r).sum_mem c hj hc
        result_eq := by
          intro j
          rcases e.surjective j with ⟨⟨r, c⟩, rfl⟩
          rw [hQ_apply, (hm r).result_eq c]
          have hiff : (G.toPosition.cells (e (r, c)) ≠ none ∧ tgt (e (r, c)) = e (r, c)) ↔
              ((rowPos r).cells c ≠ none ∧ (hm r).target c = c) := by
            refine and_congr_right fun _ ↦ ?_
            rw [htgt_apply r c]
            exact ⟨fun h ↦ congrArg Prod.snd (e.injective h), fun h ↦ by rw [h]⟩
          by_cases hc : (rowPos r).cells c ≠ none ∧ (hm r).target c = c
          · have hc' := hiff.mpr hc
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
                ite_eq_left_of_eq_true _ _ (eq_true hc'), hsum_row r c]
          · have hc' := mt hiff.mp hc
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
                ite_eq_right_of_eq_false _ _ (eq_false hc')] }
    refine ⟨Q, ⟨mop⟩, ?_⟩
    -- Compare tile multisets row by row via `e`.
    have hmap_sum : ∀ (s : Finset (Fin k)) (f : Fin k → Multiset (Fin k × Fin m))
        (g : Fin k × Fin m → Option ℕ), (∑ r ∈ s, f r).map g = ∑ r ∈ s, (f r).map g := by
      intro s f g
      classical
      refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
    have hfilterMap_sum : ∀ (s : Finset (Fin k)) (f : Fin k → Multiset (Option ℕ))
        (g : Option ℕ → Option ℕ), (∑ r ∈ s, f r).filterMap g = ∑ r ∈ s, (f r).filterMap g := by
      intro s f g
      classical
      refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, Multiset.filterMap_add, ih, Finset.sum_insert ha]
    have hms_decomp : ∀ (P : Position (h * w) A),
        P.tileMultiset = ∑ r : Fin k,
          ((Finset.univ.val.map (fun c : Fin m ↦ P.cells (e (r, c)))).filterMap id) := by
      intro P
      rw [Position.tileMultiset_eq]
      have huniv : (Finset.univ : Finset (Fin (h * w))).val =
          (Finset.univ : Finset (Fin k × Fin m)).val.map e := by
        have := congrArg Finset.val (Finset.map_univ_equiv e)
        exact this.symm
      rw [huniv, Multiset.map_map]
      have hprod : (Finset.univ : Finset (Fin k × Fin m)).val =
          ∑ r : Fin k, (Finset.univ : Finset (Fin m)).val.map (fun c ↦ (r, c)) := by
        classical
        ext ⟨r, c⟩
        rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_univ _),
            Multiset.count_sum', Finset.sum_eq_single r]
        · have hinj : Function.Injective (fun c' : Fin m ↦ (r, c')) := fun _ _ h ↦
            congrArg Prod.snd h
          have hnd : ((Finset.univ : Finset (Fin m)).val.map (fun c' ↦ (r, c'))).Nodup :=
            (Finset.nodup _).map hinj
          exact (Multiset.count_eq_one_of_mem hnd
            (Multiset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩)).symm
        · intro x _ hxr
          refine Multiset.count_eq_zero_of_notMem ?_
          simp only [Multiset.mem_map, Prod.mk.injEq, not_exists, not_and]
          intro _ _ h _
          exact hxr h
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hprod, hmap_sum, hfilterMap_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Multiset.map_map]
      rfl
    rw [hms_decomp Q, hms_decomp (tiltBoard compat hcompat dir G).toPosition]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hL : ((Finset.univ.val.map (fun c : Fin m ↦ Q.cells (e (r, c)))).filterMap id) =
        (Qr r).tileMultiset := by
      rw [Position.tileMultiset_eq]
      congr 2
      funext c
      exact hQ_apply r c
    have hR : ((Finset.univ.val.map (fun c : Fin m ↦
          (tiltBoard compat hcompat dir G).toPosition.cells (e (r, c)))).filterMap id) =
        ((Finset.univ.val.map (slideLine compat rev (rowPos r).cells)).filterMap id) := by
      congr 2
      funext c
      exact hdir r c
    rw [hL, hR, hms_r r, slideLine_multiset compat rev (rowPos r).cells]
  cases dir with
  | left =>
    exact hcombine finProdFinEquiv false (fun r c ↦ by simp [tiltBoard])
  | right =>
    exact hcombine finProdFinEquiv true (fun r c ↦ by simp [tiltBoard])
  | up =>
    exact hcombine ((Equiv.prodComm (Fin w) (Fin h)).trans finProdFinEquiv) false
      (fun c r ↦ by simp [tiltBoard])
  | down =>
    exact hcombine ((Equiv.prodComm (Fin w) (Fin h)).trans finProdFinEquiv) true
      (fun c r ↦ by simp [tiltBoard])

/-! ### Observation (simulation by abstract games, `main.tex:139-144`) -/

/-- Observation (`main.tex:139-144`, single-step simulation): every step `G → G'` of a 2D
sliding-tile game on an `h × w` grid is simulated by a step of `AGG(h * w, A, a)` up to a cell
permutation of `Fin (h * w)`. -/
theorem slidingStep_simulates_agg {h w : ℕ} {A : Set ℕ} (hpos : ∀ x ∈ A, 0 < x)
    {compat : ℕ → ℕ → Bool} {hcompat : ∀ x y, compat x y = true → x + y ∈ A} {a : ℕ}
    {G G' : GridPosition h w A} (s : SlidingStep compat hcompat a G G') :
    ∃ (Q : Position (h * w) A) (σ : Equiv.Perm (Fin (h * w))),
      Nonempty (Step (h * w) A a G.toPosition Q) ∧ Q.perm σ = G'.toPosition := by
  let G₁ := G.placeTile s.row s.col a s.ha
  rcases exists_mergeOp_of_tilt compat hcompat s.dir G₁ with ⟨Q, ⟨mop⟩, hms⟩
  have hpt : G₁.toPosition = G.toPosition.placeTile (finProdFinEquiv (s.row, s.col)) a s.ha :=
    GridPosition.toPosition_placeTile G s.row s.col a s.ha
  have hemp : G.toPosition.cells (finProdFinEquiv (s.row, s.col)) = none := by
    rw [GridPosition.toPosition_cells]
    exact s.empty_cell
  let aggStep : Step (h * w) A a G.toPosition Q :=
    ⟨finProdFinEquiv (s.row, s.col), hemp, s.ha, mop.castLeft hpt⟩
  rw [← s.result_eq] at hms
  have hsort := (Position.tileMultiset_eq_iff_sortedValues_eq hpos Q G'.toPosition).mp hms
  rcases Position.exists_perm_of_sortedValues_eq hpos hsort with ⟨σ, hσ⟩
  exact ⟨Q, σ, ⟨aggStep⟩, hσ⟩

private def playCastLeft {n : ℕ} {A : Set ℕ} {a : ℕ} {P₁ P₂ Q : Position n A}
    (h : P₁ = P₂) (p : Play n A a P₁ Q) : Play n A a P₂ Q := h ▸ p

private theorem playCastLeft_length {n : ℕ} {A : Set ℕ} {a : ℕ} {P₁ P₂ Q : Position n A}
    (h : P₁ = P₂) (p : Play n A a P₁ Q) : (playCastLeft h p).length = p.length := by
  cases h; rfl

private def playCastRight {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q₁ Q₂ : Position n A}
    (h : Q₁ = Q₂) (p : Play n A a P Q₁) : Play n A a P Q₂ := h ▸ p

private theorem playCastRight_length {n : ℕ} {A : Set ℕ} {a : ℕ} {P Q₁ Q₂ : Position n A}
    (h : Q₁ = Q₂) (p : Play n A a P Q₁) : (playCastRight h p).length = p.length := by
  cases h; rfl

/-- Observation (`main.tex:139-144`, multi-step simulation): every board `G` reachable in `k`
moves of a 2D sliding-tile game on an `h × w` grid yields a reachable position `G.toPosition`
in `AGG(h * w, A, a)` reached in the exact same number `k` of steps. -/
theorem slidingPlay_simulates_agg {h w : ℕ} {A : Set ℕ} (hpos : ∀ x ∈ A, 0 < x)
    {compat : ℕ → ℕ → Bool} {hcompat : ∀ x y, compat x y = true → x + y ∈ A} {a : ℕ}
    {G : GridPosition h w A} (p : SlidingPlay compat hcompat a (GridPosition.empty h w A) G) :
    ∃ q : Play (h * w) A a (Position.empty (h * w) A) G.toPosition, q.length = p.length := by
  suffices haux : ∀ {G₁ G₂ : GridPosition h w A} (p : SlidingPlay compat hcompat a G₁ G₂) (k : ℕ),
      (∃ q₁ : Play (h * w) A a (Position.empty (h * w) A) G₁.toPosition, q₁.length = k) →
      ∃ q₂ : Play (h * w) A a (Position.empty (h * w) A) G₂.toPosition,
        q₂.length = k + p.length by
    have hinit : ∃ q₀ : Play (h * w) A a (Position.empty (h * w) A)
        (GridPosition.empty h w A).toPosition, q₀.length = 0 := by
      refine ⟨playCastRight GridPosition.toPosition_empty.symm (Play.nil _), ?_⟩
      rw [playCastRight_length, Play.length_nil]
    simpa using haux p 0 hinit
  intro G₁ G₂ p
  induction p with
  | nil G₁ =>
    intro k ⟨q₁, hq₁⟩
    exact ⟨q₁, by simpa [SlidingPlay.length] using hq₁⟩
  | cons s rest ih =>
    intro k ⟨q₁, hq₁⟩
    rcases slidingStep_simulates_agg hpos s with ⟨Q, σ, ⟨aggStep⟩, hσ⟩
    let qMid : Play (h * w) A a (Position.empty (h * w) A) _ :=
      playCastLeft (Position.perm_empty σ) (playCastRight hσ ((q₁.snoc aggStep).perm σ))
    have hqMid_len : qMid.length = k + 1 := by
      dsimp only [qMid]
      rw [playCastLeft_length, playCastRight_length, Play.length_perm, Play.length_snoc, hq₁]
    rcases ih (k + 1) ⟨qMid, hqMid_len⟩ with ⟨q₂, hq₂⟩
    exact ⟨q₂, by rw [hq₂, SlidingPlay.length]; omega⟩

/-- Observation (`main.tex:139-144`, move-count upper bound): the number of moves in any play of
a 2D sliding-tile game with initial tile value `1` on an `h × w` grid is bounded above by
`Total(h * w, A)`. -/
theorem slidingPlay_length_le_total {h w : ℕ} {A : Set ℕ} (hpos : ∀ x ∈ A, 0 < x)
    {compat : ℕ → ℕ → Bool} {hcompat : ∀ x y, compat x y = true → x + y ∈ A}
    {G : GridPosition h w A} (p : SlidingPlay compat hcompat 1 (GridPosition.empty h w A) G) :
    (p.length : ℕ∞) ≤ total (h * w) A := by
  rcases slidingPlay_simulates_agg hpos p with ⟨q, hq⟩
  have htv := q.totalValue_eq
  rw [Position.empty_totalValue, zero_add, one_mul, hq] at htv
  rw [← htv]
  exact le_total_of_reachable ((reachable_iff _ _ _ _).mpr ⟨q⟩)

/-- Observation (`main.tex:139-144`, maximum single tile value bound): every tile value `v`
appearing on a reachable board of a 2D sliding-tile game with initial tile value `1` on an
`h × w` grid satisfies `v ≤ Single(h * w, A)`. -/
theorem slidingPlay_tile_le_single {h w : ℕ} {A : Set ℕ} (hpos : ∀ x ∈ A, 0 < x)
    {compat : ℕ → ℕ → Bool} {hcompat : ∀ x y, compat x y = true → x + y ∈ A}
    {G : GridPosition h w A} (p : SlidingPlay compat hcompat 1 (GridPosition.empty h w A) G)
    {r : Fin h} {c : Fin w} {v : ℕ} (hv : G.board r c = some v) :
    (v : ℕ∞) ≤ single (h * w) A := by
  rcases slidingPlay_simulates_agg hpos p with ⟨q, _⟩
  have hreach : Reachable (h * w) A 1 G.toPosition := (reachable_iff _ _ _ _).mpr ⟨q⟩
  have hsorted := (reachable_iff_sortedValues_le_single hpos G.toPosition).mp hreach
  let idx := (Tuple.sort G.toPosition.tileVal).symm (finProdFinEquiv (r, c))
  have hval : G.toPosition.sortedValues idx = v := by
    rw [Position.sortedValues_apply, Equiv.apply_symm_apply, Position.tileVal_eq_getD,
        GridPosition.toPosition_cells, hv]
    rfl
  calc (v : ℕ∞) = (G.toPosition.sortedValues idx : ℕ∞) := by rw [hval]
    _ ≤ single (idx.1 + 1) A := hsorted idx
    _ ≤ single (h * w) A := single_mono A idx.2

/-! ### Concrete Tile Sets and Compatibility Rules for 2048, Threes, Fives, and 987 -/

/-- Powers of two (`1, 2, 4, 8, ...`, OEIS `A000079`), used in 2048 (scaled to initial tile `1`). -/
def powersOfTwo : Set ℕ :=
  {x | ∃ k : ℕ, x = 2 ^ k}

theorem mem_powersOfTwo {x : ℕ} : x ∈ powersOfTwo ↔ ∃ k : ℕ, x = 2 ^ k := by rfl

/-- Tile values of Threes (`1, 2, 3, 4, 6, 8, 12, ...`, OEIS `A029744`): `2^k` or `3 * 2^k`. -/
def threesSet : Set ℕ :=
  {x | ∃ k : ℕ, x = 2 ^ k ∨ x = 3 * 2 ^ k}

theorem mem_threesSet {x : ℕ} : x ∈ threesSet ↔ ∃ k : ℕ, x = 2 ^ k ∨ x = 3 * 2 ^ k := by rfl

/-- Tile values of Fives (`1, 2, 3, 5, 10, 20, 40, ...`): `1, 2, 3` or `5 * 2^k`. -/
def fivesSet : Set ℕ :=
  {x | x = 1 ∨ x = 2 ∨ x = 3 ∨ ∃ k : ℕ, x = 5 * 2 ^ k}

theorem mem_fivesSet {x : ℕ} :
    x ∈ fivesSet ↔ x = 1 ∨ x = 2 ∨ x = 3 ∨ ∃ k : ℕ, x = 5 * 2 ^ k := by rfl

/-- Positive Fibonacci numbers (`1, 2, 3, 5, 8, 13, ...`, OEIS `A000045`), used in 987. -/
def fibSet : Set ℕ :=
  {x | 0 < x ∧ ∃ k : ℕ, x = Nat.fib k}

theorem mem_fibSet {x : ℕ} : x ∈ fibSet ↔ 0 < x ∧ ∃ k : ℕ, x = Nat.fib k := by rfl

/-- Pairwise merge compatibility rule for 2048: two equal powers of two merge into twice their
value. -/
def compat2048 (x y : ℕ) : Bool :=
  decide (x = y ∧ ∃ k ≤ x, x = 2 ^ k)

theorem compat2048_mem {x y : ℕ} (h : compat2048 x y = true) : x + y ∈ powersOfTwo := by
  simp only [compat2048, decide_eq_true_eq] at h
  rcases h with ⟨rfl, k, _, rfl⟩
  exact ⟨k + 1, by ring⟩

/-- Pairwise merge compatibility rule for Threes (`main.tex:69-70, 118`): equal values or values
differing by a factor of two whose sum is in `threesSet`. -/
def compatThrees (x y : ℕ) : Bool :=
  decide ((x = y ∨ x = 2 * y ∨ y = 2 * x) ∧
    ∃ k ≤ x + y, x + y = 2 ^ k ∨ x + y = 3 * 2 ^ k)

theorem compatThrees_mem {x y : ℕ} (h : compatThrees x y = true) : x + y ∈ threesSet := by
  simp only [compatThrees, decide_eq_true_eq] at h
  rcases h with ⟨_, k, _, hk⟩
  exact ⟨k, hk⟩

/-- Pairwise merge compatibility rule for Fives: pairs summing into `fivesSet`. -/
def compatFives (x y : ℕ) : Bool :=
  decide (x + y = 1 ∨ x + y = 2 ∨ x + y = 3 ∨ ∃ k ≤ x + y, x + y = 5 * 2 ^ k)

theorem compatFives_mem {x y : ℕ} (h : compatFives x y = true) : x + y ∈ fivesSet := by
  simp only [compatFives, decide_eq_true_eq] at h
  rcases h with h | h | h | ⟨k, _, hk⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨k, hk⟩))

/-- Pairwise merge compatibility rule for 987 (Fibonacci): pairs summing into `fibSet`. -/
def compat987 (x y : ℕ) : Bool :=
  decide (0 < x + y ∧ ∃ k ≤ x + y + 2, x + y = Nat.fib k)

theorem compat987_mem {x y : ℕ} (h : compat987 x y = true) : x + y ∈ fibSet := by
  simp only [compat987, decide_eq_true_eq] at h
  rcases h with ⟨hpos, k, _, hk⟩
  exact ⟨hpos, k, hk⟩

/-- Joint non-vacuity witness for the 2D sliding-tile simulation on a genuine `4 × 4` 2048 board:
a 2-move play placing two `1`-tiles and tilting left produces a merged `2`-tile at `(0, 0)`,
witnessing that `SlidingPlay`, `slidingPlay_simulates_agg`, `slidingPlay_length_le_total`, and
`slidingPlay_tile_le_single` are jointly inhabited on nontrivial boards. -/
theorem nonvacuity_sliding_2048_4x4 :
    ∃ (G : GridPosition 4 4 powersOfTwo)
      (p : SlidingPlay compat2048 (fun _ _ ↦ compat2048_mem) 1
        (GridPosition.empty 4 4 powersOfTwo) G),
      p.length = 2 ∧
      G.board 0 0 = some 2 ∧
      (p.length : ℕ∞) ≤ total 16 powersOfTwo ∧
      (2 : ℕ∞) ≤ single 16 powersOfTwo := by
  have h1 : 1 ∈ powersOfTwo := mem_powersOfTwo.mpr ⟨0, by simp⟩
  have hpos : ∀ w ∈ powersOfTwo, 0 < w := by
    intro w hw; rcases mem_powersOfTwo.mp hw with ⟨k, rfl⟩; exact Nat.pow_pos (by omega)
  let G₀ := GridPosition.empty 4 4 powersOfTwo
  let G₁ := tiltBoard compat2048 (fun _ _ ↦ compat2048_mem) .left (G₀.placeTile 0 0 1 h1)
  let s₁ : SlidingStep compat2048 (fun _ _ ↦ compat2048_mem) 1 G₀ G₁ :=
    { row := 0, col := 0, empty_cell := rfl, ha := h1, dir := .left, result_eq := rfl }
  have hG₁_01 : G₁.board 0 1 = none := rfl
  let G₂ := tiltBoard compat2048 (fun _ _ ↦ compat2048_mem) .left (G₁.placeTile 0 1 1 h1)
  let s₂ : SlidingStep compat2048 (fun _ _ ↦ compat2048_mem) 1 G₁ G₂ :=
    { row := 0, col := 1, empty_cell := hG₁_01, ha := h1, dir := .left, result_eq := rfl }
  let p : SlidingPlay compat2048 (fun _ _ ↦ compat2048_mem) 1 G₀ G₂ :=
    .cons s₁ (.cons s₂ (.nil G₂))
  have hG₂_00 : G₂.board 0 0 = some 2 := rfl
  exact ⟨G₂, p, rfl, hG₂_00,
    slidingPlay_length_le_total hpos p,
    slidingPlay_tile_le_single hpos p hG₂_00⟩

end Papers.arxiv_1804_07396
