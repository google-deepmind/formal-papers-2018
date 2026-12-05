module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Cost-Instrumented Binary Search and Logarithmic Bounds

This module provides computable, step-counting binary search (`bisect`, `lowerBound`, `upperBound`,
`successorQuery`, `predecessorQuery`) on sorted arrays over an arbitrary `[LinearOrder α]`,
together with elementary `Nat.log 2` and path-halving bounds used throughout the formalization of
`arXiv:1810.01726`.

## Main definitions

- `Papers.arxiv_1810_01726.IsSortedArray`: sortedness predicate on `Array α`.
- `Papers.arxiv_1810_01726.IsLowerBound`, `Papers.arxiv_1810_01726.IsUpperBound`:
  characterizations of lower-bound and upper-bound search indices.
- `Papers.arxiv_1810_01726.bisect`, `Papers.arxiv_1810_01726.lowerBound`,
  `Papers.arxiv_1810_01726.upperBound`: computable binary search returning `(index, steps)`.
- `Papers.arxiv_1810_01726.successorQuery`, `Papers.arxiv_1810_01726.predecessorQuery`:
  exact successor (`≥ x`) and predecessor (`≤ x`) queries with step counts.

## Main results

- `Papers.arxiv_1810_01726.lowerBound_spec`, `Papers.arxiv_1810_01726.lowerBound_steps_le`:
  exactness and `≤ Nat.log 2 A.size + 1` step bound for `lowerBound`.
- `Papers.arxiv_1810_01726.upperBound_spec`, `Papers.arxiv_1810_01726.upperBound_steps_le`:
  exactness and `≤ Nat.log 2 A.size + 1` step bound for `upperBound`.
- `Papers.arxiv_1810_01726.path_halving_bound`: path-halving visit count bound `≤ log₂ L₀ + 1`.
-/

public section

namespace Papers.arxiv_1810_01726

/-! ### Sorted Arrays and Split-Point Predicates -/

section Predicates

variable {α : Type*}

/-- An array `A` is sorted in non-decreasing order. -/
@[expose] def IsSortedArray [LE α] (A : Array α) : Prop :=
  ∀ i j (hi : i < A.size) (hj : j < A.size), i ≤ j → A[i] ≤ A[j]

/-- A boolean predicate `p` is downward-closed (monotone `true` then `false`) along array `A`. -/
@[expose] def IsDownwardClosed (A : Array α) (p : α → Bool) : Prop :=
  ∀ i j (hi : i < A.size) (hj : j < A.size), i ≤ j → p A[j] = true → p A[i] = true

/-- `idx` is the split point of a downward-closed predicate `p` on `A`: every element before `idx`
satisfies `p`, and every element from `idx` onward falsifies `p`. -/
@[expose] def IsSplitPoint (A : Array α) (p : α → Bool) (idx : ℕ) : Prop :=
  idx ≤ A.size ∧
    (∀ i (hi : i < idx) (hsz : i < A.size), p A[i] = true) ∧
    (∀ i (hi : idx ≤ i) (hsz : i < A.size), p A[i] = false)

/-- `idx` is the lower bound of `x` in `A`: the first index `i` with `x ≤ A[i]`, or `A.size` if all
elements are strictly less than `x`. -/
@[expose] def IsLowerBound [LinearOrder α] (A : Array α) (x : α) (idx : ℕ) : Prop :=
  idx ≤ A.size ∧
    (∀ i (hi : i < idx) (hsz : i < A.size), A[i] < x) ∧
    (∀ i (hi : idx ≤ i) (hsz : i < A.size), x ≤ A[i])

/-- `idx` is the upper bound of `x` in `A`: the first index `i` with `x < A[i]`, or `A.size` if all
elements are at most `x`. -/
@[expose] def IsUpperBound [LinearOrder α] (A : Array α) (x : α) (idx : ℕ) : Prop :=
  idx ≤ A.size ∧
    (∀ i (hi : i < idx) (hsz : i < A.size), A[i] ≤ x) ∧
    (∀ i (hi : idx ≤ i) (hsz : i < A.size), x < A[i])

/-- Split points are unique. -/
theorem IsSplitPoint.unique {A : Array α} {p : α → Bool} {i j : ℕ}
    (hi : IsSplitPoint A p i) (hj : IsSplitPoint A p j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsz : i < A.size := Nat.lt_of_lt_of_le hlt hj.1
    have h1 := hj.2.1 i hlt hsz
    have h2 := hi.2.2 i le_rfl hsz
    rw [h1] at h2
    exact Bool.noConfusion h2
  · have hsz : j < A.size := Nat.lt_of_lt_of_le hgt hi.1
    have h1 := hi.2.1 j hgt hsz
    have h2 := hj.2.2 j le_rfl hsz
    rw [h1] at h2
    exact Bool.noConfusion h2

/-- Lower bounds are unique. -/
theorem IsLowerBound.unique [LinearOrder α] {A : Array α} {x : α} {i j : ℕ}
    (hi : IsLowerBound A x i) (hj : IsLowerBound A x j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsz : i < A.size := Nat.lt_of_lt_of_le hlt hj.1
    exact not_lt_of_ge (hi.2.2 i le_rfl hsz) (hj.2.1 i hlt hsz)
  · have hsz : j < A.size := Nat.lt_of_lt_of_le hgt hi.1
    exact not_lt_of_ge (hj.2.2 j le_rfl hsz) (hi.2.1 j hgt hsz)

/-- Upper bounds are unique. -/
theorem IsUpperBound.unique [LinearOrder α] {A : Array α} {x : α} {i j : ℕ}
    (hi : IsUpperBound A x i) (hj : IsUpperBound A x j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hsz : i < A.size := Nat.lt_of_lt_of_le hlt hj.1
    exact not_lt_of_ge (hj.2.1 i hlt hsz) (hi.2.2 i le_rfl hsz)
  · have hsz : j < A.size := Nat.lt_of_lt_of_le hgt hi.1
    exact not_lt_of_ge (hi.2.1 j hgt hsz) (hj.2.2 j le_rfl hsz)

/-- A sorted array makes `fun a ↦ decide (a < x)` downward-closed. -/
theorem IsSortedArray.downwardClosed_lt [LinearOrder α] {A : Array α}
    (hA : IsSortedArray A) (x : α) : IsDownwardClosed A (fun a ↦ decide (a < x)) := by
  intro i j hi hj hij htj
  simp only [decide_eq_true_eq] at htj ⊢
  exact lt_of_le_of_lt (hA i j hi hj hij) htj

/-- A sorted array makes `fun a ↦ decide (a ≤ x)` downward-closed. -/
theorem IsSortedArray.downwardClosed_le [LinearOrder α] {A : Array α}
    (hA : IsSortedArray A) (x : α) : IsDownwardClosed A (fun a ↦ decide (a ≤ x)) := by
  intro i j hi hj hij htj
  simp only [decide_eq_true_eq] at htj ⊢
  exact le_trans (hA i j hi hj hij) htj

/-- Split point characterization of `IsLowerBound`. -/
theorem isLowerBound_iff_isSplitPoint [LinearOrder α] {A : Array α} {x : α} {idx : ℕ} :
    IsLowerBound A x idx ↔ IsSplitPoint A (fun a ↦ decide (a < x)) idx := by
  constructor
  · rintro ⟨hle, hlt, hge⟩
    refine ⟨hle, fun i hi hsz ↦ ?_, fun i hi hsz ↦ ?_⟩
    · simp only [decide_eq_true_eq]
      exact hlt i hi hsz
    · simp only [decide_eq_false_iff_not, not_lt]
      exact hge i hi hsz
  · rintro ⟨hle, hlt, hge⟩
    refine ⟨hle, fun i hi hsz ↦ ?_, fun i hi hsz ↦ ?_⟩
    · simpa only [decide_eq_true_eq] using hlt i hi hsz
    · simpa only [decide_eq_false_iff_not, not_lt] using hge i hi hsz

/-- Split point characterization of `IsUpperBound`. -/
theorem isUpperBound_iff_isSplitPoint [LinearOrder α] {A : Array α} {x : α} {idx : ℕ} :
    IsUpperBound A x idx ↔ IsSplitPoint A (fun a ↦ decide (a ≤ x)) idx := by
  constructor
  · rintro ⟨hle, hle', hgt⟩
    refine ⟨hle, fun i hi hsz ↦ ?_, fun i hi hsz ↦ ?_⟩
    · simp only [decide_eq_true_eq]
      exact hle' i hi hsz
    · simp only [decide_eq_false_iff_not, not_le]
      exact hgt i hi hsz
  · rintro ⟨hle, hle', hgt⟩
    refine ⟨hle, fun i hi hsz ↦ ?_, fun i hi hsz ↦ ?_⟩
    · simpa only [decide_eq_true_eq] using hle' i hi hsz
    · simpa only [decide_eq_false_iff_not, not_le] using hgt i hi hsz

end Predicates

/-! ### Computable Cost-Instrumented Binary Search -/

section Bisect

variable {α : Type*}

/-- Recursive bisection loop on half-open interval `[lo, hi)` returning `(splitIdx, steps)`. -/
def bisectAux (A : Array α) (p : α → Bool) (lo hi steps : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if hmid : mid < A.size then
      if p A[mid] then
        bisectAux A p (mid + 1) hi (steps + 1)
      else
        bisectAux A p lo mid (steps + 1)
    else
      (lo, steps + 1)
  else
    (lo, steps)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Computable binary search finding the split point of a downward-closed predicate `p` on `A`,
returning `(index, steps)`. -/
@[expose] def bisect (A : Array α) (p : α → Bool) : ℕ × ℕ :=
  bisectAux A p 0 A.size 0

private lemma bisectAux_spec (A : Array α) (p : α → Bool) (hp : IsDownwardClosed A p) :
    ∀ n lo hi steps, hi - lo = n → lo ≤ hi → hi ≤ A.size →
      (∀ i, i < lo → ∀ (hsz : i < A.size), p A[i] = true) →
      (∀ i, hi ≤ i → ∀ (hsz : i < A.size), p A[i] = false) →
      IsSplitPoint A p (bisectAux A p lo hi steps).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lo hi steps hlen hle hhi hleft hright
    rw [bisectAux]
    by_cases hlt : lo < hi
    · have hmid : (lo + hi) / 2 < A.size := by omega
      simp only [hlt, ↓reduceDIte, hmid]
      cases hpm : p A[(lo + hi) / 2]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : (lo + hi) / 2 - lo < n := by omega
        apply ih _ hsub lo ((lo + hi) / 2) (steps + 1) rfl (by omega) (by omega) hleft
        · intro i hi' hsz
          cases hval : p A[i]
          · rfl
          · exfalso
            have := hp ((lo + hi) / 2) i hmid hsz hi' hval
            rw [hpm] at this
            exact Bool.noConfusion this
      · simp only [↓reduceIte]
        have hsub : hi - ((lo + hi) / 2 + 1) < n := by omega
        apply ih _ hsub ((lo + hi) / 2 + 1) hi (steps + 1) rfl (by omega) hhi
        · intro i hi' hsz
          exact hp i ((lo + hi) / 2) hsz hmid (by omega) hpm
        · exact hright
    · simp only [hlt, ↓reduceDIte]
      have hEq : lo = hi := by omega
      subst hEq
      exact ⟨hhi, hleft, hright⟩

private lemma bisectAux_steps_le (A : Array α) (p : α → Bool) :
    ∀ n lo hi steps, hi - lo = n → lo ≤ hi → hi ≤ A.size →
      (bisectAux A p lo hi steps).2 ≤ steps + if n = 0 then 0 else Nat.log 2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lo hi steps hlen hle hhi
    rw [bisectAux]
    by_cases hlt : lo < hi
    · have hmid : (lo + hi) / 2 < A.size := by omega
      have hne0 : n ≠ 0 := by omega
      simp only [hlt, ↓reduceDIte, hmid, hne0, ↓reduceIte]
      cases hpm : p A[(lo + hi) / 2]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        set m := (lo + hi) / 2 - lo
        have hm_lt : m < n := by omega
        have hm_le : m ≤ n / 2 := by omega
        have hrec := ih m hm_lt lo ((lo + hi) / 2) (steps + 1) rfl (by omega) (by omega)
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte] at hrec
          omega
        · simp only [hm0, ↓reduceIte] at hrec
          have hlog1 : Nat.log 2 m ≤ Nat.log 2 (n / 2) := Nat.log_mono_right hm_le
          have hn2 : 2 ≤ n := by omega
          have hlog2 : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) hn2
          omega
      · simp only [↓reduceIte]
        set m := hi - ((lo + hi) / 2 + 1)
        have hm_lt : m < n := by omega
        have hm_le : m ≤ n / 2 := by omega
        have hrec := ih m hm_lt ((lo + hi) / 2 + 1) hi (steps + 1) rfl (by omega) hhi
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte] at hrec
          omega
        · simp only [hm0, ↓reduceIte] at hrec
          have hlog1 : Nat.log 2 m ≤ Nat.log 2 (n / 2) := Nat.log_mono_right hm_le
          have hn2 : 2 ≤ n := by omega
          have hlog2 : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) hn2
          omega
    · have hn0 : n = 0 := by omega
      simp only [hlt, ↓reduceDIte, hn0, ↓reduceIte, add_zero, le_refl]

/-- `bisect` computes the exact split point for any downward-closed predicate `p` on `A`. -/
theorem bisect_spec {A : Array α} {p : α → Bool} (hp : IsDownwardClosed A p) :
    IsSplitPoint A p (bisect A p).1 :=
  bisectAux_spec A p hp A.size 0 A.size 0 (Nat.sub_zero _) (Nat.zero_le _) le_rfl
    (fun _ h _ ↦ (Nat.not_lt_zero _ h).elim)
    (fun _ h hsz ↦ (Nat.not_lt_of_ge h hsz).elim)

/-- `bisect` performs at most `Nat.log 2 A.size + 1` iterations (and `0` on an empty array). -/
theorem bisect_steps_le (A : Array α) (p : α → Bool) :
    (bisect A p).2 ≤ Nat.log 2 A.size + 1 := by
  have h := bisectAux_steps_le A p A.size 0 A.size 0 (Nat.sub_zero _) (Nat.zero_le _) le_rfl
  by_cases h0 : A.size = 0
  · simp only [bisect, h0, ↓reduceIte, zero_add] at h ⊢
    omega
  · simp only [bisect, h0, ↓reduceIte, zero_add] at h ⊢
    exact h

/-- `bisect` performs `0` steps on an empty array. -/
theorem bisect_steps_of_empty {A : Array α} (p : α → Bool) (h : A.size = 0) :
    (bisect A p).2 = 0 := by
  have hb := bisectAux_steps_le A p 0 0 A.size 0 (by omega) (Nat.zero_le _) le_rfl
  simp only [bisect, ↓reduceIte, zero_add] at hb ⊢
  exact Nat.eq_zero_of_le_zero hb

/-- Computable lower-bound binary search returning `(index, steps)`. -/
@[expose] def lowerBound [LinearOrder α] (A : Array α) (x : α) : ℕ × ℕ :=
  bisect A (fun a ↦ decide (a < x))

/-- Computable upper-bound binary search returning `(index, steps)`. -/
@[expose] def upperBound [LinearOrder α] (A : Array α) (x : α) : ℕ × ℕ :=
  bisect A (fun a ↦ decide (a ≤ x))

/-- `lowerBound` computes the exact lower bound of `x` in any sorted array `A`. -/
theorem lowerBound_spec [LinearOrder α] {A : Array α} (hA : IsSortedArray A) (x : α) :
    IsLowerBound A x (lowerBound A x).1 :=
  isLowerBound_iff_isSplitPoint.mpr (bisect_spec (hA.downwardClosed_lt x))

/-- `lowerBound` runs in at most `Nat.log 2 A.size + 1` steps. -/
theorem lowerBound_steps_le [LinearOrder α] (A : Array α) (x : α) :
    (lowerBound A x).2 ≤ Nat.log 2 A.size + 1 :=
  bisect_steps_le A _

/-- `upperBound` computes the exact upper bound of `x` in any sorted array `A`. -/
theorem upperBound_spec [LinearOrder α] {A : Array α} (hA : IsSortedArray A) (x : α) :
    IsUpperBound A x (upperBound A x).1 :=
  isUpperBound_iff_isSplitPoint.mpr (bisect_spec (hA.downwardClosed_le x))

/-- `upperBound` runs in at most `Nat.log 2 A.size + 1` steps. -/
theorem upperBound_steps_le [LinearOrder α] (A : Array α) (x : α) :
    (upperBound A x).2 ≤ Nat.log 2 A.size + 1 :=
  bisect_steps_le A _

/-- Exact successor (`≥ x`) in a sorted array `A`, returning `(Option α, steps)`. -/
@[expose] def successorQuery [LinearOrder α] (A : Array α) (x : α) : Option α × ℕ :=
  let (idx, steps) := lowerBound A x
  if h : idx < A.size then (some A[idx], steps + 1) else (none, steps + 1)

/-- Exact predecessor (`≤ x`) in a sorted array `A`, returning `(Option α, steps)`. -/
@[expose] def predecessorQuery [LinearOrder α] (A : Array α) (x : α) : Option α × ℕ :=
  let (idx, steps) := upperBound A x
  if h : 0 < idx ∧ idx - 1 < A.size then (some A[idx - 1], steps + 1) else (none, steps + 1)

/-- `successorQuery` returns `some y` iff `y` is the smallest element of `A` with `x ≤ y`. -/
theorem successorQuery_spec [LinearOrder α] {A : Array α} (hA : IsSortedArray A) (x : α) :
    match (successorQuery A x).1 with
    | none => ∀ i (hi : i < A.size), A[i] < x
    | some y => (∃ (i : ℕ) (hi : i < A.size), A[i] = y) ∧ x ≤ y ∧
        (∀ i (hi : i < A.size), x ≤ A[i] → y ≤ A[i]) := by
  have hlb := lowerBound_spec hA x
  unfold successorQuery
  dsimp only
  split_ifs with h
  · refine ⟨⟨(lowerBound A x).1, h, rfl⟩, hlb.2.2 _ le_rfl h, fun i hi hxi ↦ ?_⟩
    by_cases hle : (lowerBound A x).1 ≤ i
    · exact hA _ i h hi hle
    · exfalso
      exact not_lt_of_ge hxi (hlb.2.1 i (Nat.lt_of_not_ge hle) hi)
  · intro i hi
    have hEq : (lowerBound A x).1 = A.size := Nat.le_antisymm hlb.1 (Nat.le_of_not_lt h)
    exact hlb.2.1 i (hEq ▸ hi) hi

/-- `predecessorQuery` returns `some y` iff `y` is the largest element of `A` with `y ≤ x`. -/
theorem predecessorQuery_spec [LinearOrder α] {A : Array α} (hA : IsSortedArray A) (x : α) :
    match (predecessorQuery A x).1 with
    | none => ∀ i (hi : i < A.size), x < A[i]
    | some y => (∃ (i : ℕ) (hi : i < A.size), A[i] = y) ∧ y ≤ x ∧
        (∀ i (hi : i < A.size), A[i] ≤ x → A[i] ≤ y) := by
  have hub := upperBound_spec hA x
  unfold predecessorQuery
  dsimp only
  split_ifs with h
  · refine ⟨⟨(upperBound A x).1 - 1, h.2, rfl⟩,
      hub.2.1 _ (Nat.sub_lt h.1 Nat.zero_lt_one) h.2, fun i hi hix ↦ ?_⟩
    by_cases hle : i ≤ (upperBound A x).1 - 1
    · exact hA i _ hi h.2 hle
    · exfalso
      have hge : (upperBound A x).1 ≤ i := by omega
      exact not_lt_of_ge hix (hub.2.2 i hge hi)
  · intro i hi
    have h0 : (upperBound A x).1 = 0 := by
      have hle := hub.1
      omega
    exact hub.2.2 i (h0 ▸ Nat.zero_le i) hi

/-- `successorQuery` takes at most `Nat.log 2 A.size + 2` steps. -/
theorem successorQuery_steps_le [LinearOrder α] (A : Array α) (x : α) :
    (successorQuery A x).2 ≤ Nat.log 2 A.size + 2 := by
  have h := lowerBound_steps_le A x
  unfold successorQuery
  dsimp only
  split_ifs <;> omega

/-- `predecessorQuery` takes at most `Nat.log 2 A.size + 2` steps. -/
theorem predecessorQuery_steps_le [LinearOrder α] (A : Array α) (x : α) :
    (predecessorQuery A x).2 ≤ Nat.log 2 A.size + 2 := by
  have h := upperBound_steps_le A x
  unfold predecessorQuery
  dsimp only
  split_ifs <;> omega

end Bisect

/-! ### Logarithmic and Path-Halving Arithmetic Lemmas -/

section Arithmetic

/-- Doubling argument increases `Nat.log 2` by at most `1`. -/
theorem natLog2_two_mul_add_one_le (m : ℕ) :
    Nat.log 2 (2 * m + 1) ≤ Nat.log 2 (m + 1) + 1 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hge : 2 ≤ 2 * m + 1 := by omega
    rw [Nat.log_of_one_lt_of_le (by omega) hge]
    have hdiv : (2 * m + 1) / 2 ≤ m + 1 := by omega
    exact Nat.add_le_add_right (Nat.log_mono_right hdiv) 1

/-- Halving recurrence for path halving: if each positive step satisfies
`2 * L (t + 1) + 1 ≤ L t`, then `2 ^ t * (L t + 1) ≤ L 0 + 1` as long as `L s > 0` for `s < t`. -/
theorem path_halving_pow_mul_le {L : ℕ → ℕ}
    (hstep : ∀ t, 0 < L t → 2 * L (t + 1) + 1 ≤ L t) :
    ∀ t, (∀ s < t, 0 < L s) → 2 ^ t * (L t + 1) ≤ L 0 + 1 := by
  intro t
  induction t with
  | zero =>
    intro _
    simp
  | succ t ih =>
    intro hpos
    have hpt : 0 < L t := hpos t (Nat.lt_succ_self t)
    have hrec := ih (fun s hs ↦ hpos s (Nat.lt_succ_of_lt hs))
    have h2 := hstep t hpt
    calc 2 ^ (t + 1) * (L (t + 1) + 1)
        = 2 ^ t * (2 * (L (t + 1) + 1)) := by rw [pow_succ]; ring
      _ ≤ 2 ^ t * (L t + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ L 0 + 1 := hrec

/-- Path-halving visit count bound (`main.tex:290`): if a path of initial length `L₀` is halved
at each visit (`2 * L (t + 1) + 1 ≤ L t` whenever `L t > 0`), then at most `Nat.log 2 L₀ + 1`
visits can occur (indeed every visit index `t` with `0 < L t` satisfies `t ≤ Nat.log 2 L₀`). -/
theorem path_halving_bound {L : ℕ → ℕ} {L₀ : ℕ}
    (h0 : L 0 ≤ L₀) (hstep : ∀ t, 0 < L t → 2 * L (t + 1) + 1 ≤ L t)
    {t : ℕ} (hpos : ∀ s ≤ t, 0 < L s) :
    t ≤ Nat.log 2 L₀ := by
  have hmul := path_halving_pow_mul_le hstep t (fun s hs ↦ hpos s (Nat.le_of_lt hs))
  have hpt : 1 ≤ L t := hpos t le_rfl
  have hpow : 2 ^ t ≤ L₀ := by
    have h2 : 2 ^ t * 2 ≤ L 0 + 1 :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hmul
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    omega
  exact Nat.le_log_of_pow_le (by omega) hpow

/-- Repeated halving in a tree of `n` vertices: if `2 * S (t + 1) < S t` for all `t < d` and
`1 ≤ S d`, `S 0 ≤ n`, then `d ≤ Nat.log 2 n`. -/
theorem strict_halving_depth_le {S : ℕ → ℕ} {d n : ℕ}
    (h0 : S 0 ≤ n) (hd : 1 ≤ S d) (hstep : ∀ t < d, 2 * S (t + 1) < S t) :
    d ≤ Nat.log 2 n := by
  have hpow : ∀ k ≤ d, 2 ^ k * S k ≤ S 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep k (Nat.lt_of_succ_le hk)
      calc 2 ^ (k + 1) * S (k + 1)
          = 2 ^ k * (2 * S (k + 1)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ k * S k := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
        _ ≤ S 0 := h1
  have hle : 2 ^ d ≤ n := by
    calc 2 ^ d = 2 ^ d * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ d * S d := Nat.mul_le_mul_left _ hd
      _ ≤ S 0 := hpow d le_rfl
      _ ≤ n := h0
  exact Nat.le_log_of_pow_le (by omega) hle

end Arithmetic

end Papers.arxiv_1810_01726
