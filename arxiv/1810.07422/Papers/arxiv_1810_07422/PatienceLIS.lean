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

public import Papers.arxiv_1810_07422.Defs
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Nat.Log

/-!
# Patience Sorting, Binary Search, and Timed $k$-Way Merge

This module implements timed building blocks in `Cslib.Algorithms.Lean.TimeM ℕ`:
1. Timed binary search (`lowerBoundTimeM`) matching `Cslib.Algorithms.Lean.lowerBound` in
   $O(\log(hi - lo + 1))$ ticks.
2. Timed pairwise $k$-way merge (`kWayMerge`) and merge sort (`mergeSortBy`) in $O(d \log(k + 1))$
   and $O(n \log(n + 1))$ time.
3. **Algorithm 1** (`\label{alg:lis}`, `main.tex:164-177`): Patience Sorting (`patienceLISCap`) on
   any range `S[l..r)` with an optional length cap `cap`, computing the exact LIS length, an
   actual LIS subsequence via backpointers, and the partition into strictly decreasing piles, in
   $O(d \log(\min(d, \text{cap}) + 2))$ time.

## Main definitions

* `Papers.arxiv_1810_07422.lowerBoundTimeM`: binary search in `TimeM ℕ`.
* `Papers.arxiv_1810_07422.mergeTimeM`, `kWayMerge`, `mergeSortBy`: timed $k$-way merge and
  merge sort.
* `Papers.arxiv_1810_07422.PatienceResult`, `patienceLISCap`, `patienceLISRange`: Algorithm 1
  (Patience Sorting) and full-range LIS computation.

## Main results

* `Papers.arxiv_1810_07422.lowerBoundTimeM_spec`: correctness and $O(\log(hi - lo + 1))$ time
  bound for binary search.
* `Papers.arxiv_1810_07422.kWayMerge_spec`, `mergeSortBy_spec`: correctness and $O(d \log k)$ /
  $O(n \log n)$ time bounds for merging and sorting.
* `Papers.arxiv_1810_07422.patienceLISCap_spec`, `patienceLISRange_spec`: correctness, pile
  partition, LIS witness reconstruction, and $O(d \log(\text{cap} + 2))$ time bound for Algorithm 1.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section BinarySearch

/-- Timed binary search matching `Cslib.Algorithms.Lean.lowerBound`: finds the first index in
`[lo, hi)` where `t m = false` (or `hi` if all `true`), charging `1` tick per probe. -/
def lowerBoundTimeM (t : ℕ → Bool) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    do
      TimeM.tick 1
      if t mid then
        lowerBoundTimeM t (mid + 1) hi
      else
        lowerBoundTimeM t lo mid
  else
    pure lo
termination_by hi - lo

theorem lowerBoundTimeM_time_le (t : ℕ → Bool) (lo hi : ℕ) :
    (lowerBoundTimeM t lo hi).time ≤ Nat.log 2 (hi - lo) + 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    rw [lowerBoundTimeM]
    by_cases h : lo < hi
    · simp only [h, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick]
      set mid := (lo + hi) / 2
      by_cases h1 : hi - lo = 1
      · cases ht : t mid
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : (lowerBoundTimeM t lo mid).time = 0 := by
            rw [lowerBoundTimeM]; simp [show ¬ lo < mid by omega]
          omega
        · simp only [↓reduceIte]
          have h0 : (lowerBoundTimeM t (mid + 1) hi).time = 0 := by
            rw [lowerBoundTimeM]; simp [show ¬ mid + 1 < hi by omega]
          omega
      · have hge2 : 2 ≤ hi - lo := by omega
        have hlog : Nat.log 2 ((hi - lo) / 2) + 1 = Nat.log 2 (hi - lo) :=
          (Nat.log_of_one_lt_of_le (by omega) hge2).symm
        rw [← hd]
        cases ht : t mid
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (mid - lo) (by omega) lo mid rfl
          have hmono := Nat.log_mono_right (b := 2) (show mid - lo ≤ (hi - lo) / 2 by omega)
          omega
        · simp only [↓reduceIte]
          have hrec := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl
          have hmono := Nat.log_mono_right (b := 2) (show hi - (mid + 1) ≤ (hi - lo) / 2 by omega)
          omega
    · simp [h]

theorem lowerBoundTimeM_spec (t : ℕ → Bool) {lo hi : ℕ}
    (hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < hi → t m' = true → t m = true) :
    let idx := (lowerBoundTimeM t lo hi).ret
    lo ≤ idx ∧ idx ≤ max lo hi ∧
      (∀ m, lo ≤ m → m < idx → t m = true) ∧
      (∀ m, idx ≤ m → m < hi → t m = false) ∧
      (lowerBoundTimeM t lo hi).time ≤ Nat.log 2 (hi - lo) + 1 := by
  refine ⟨?_, ?_, ?_, ?_, lowerBoundTimeM_time_le t lo hi⟩
  all_goals
    have hcore :
        let idx := (lowerBoundTimeM t lo hi).ret
        lo ≤ idx ∧ idx ≤ max lo hi ∧
          (∀ m, lo ≤ m → m < idx → t m = true) ∧
          (∀ m, idx ≤ m → m < hi → t m = false) := by
      induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
      | _ d ih =>
        rw [lowerBoundTimeM]
        by_cases h : lo < hi
        · simp only [h, ↓reduceDIte, TimeM.ret_bind]
          set mid := (lo + hi) / 2
          cases ht : t mid
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hrec := ih (mid - lo) (by omega) (lo := lo) (hi := mid)
              (fun m m' h1 h2 h3 => hmono m m' h1 h2 (by omega)) rfl
            refine ⟨hrec.1, by omega, hrec.2.2.1, fun m hm1 hm2 => ?_⟩
            by_cases hmm : m < mid
            · exact hrec.2.2.2 m hm1 hmm
            · by_contra hne
              have hmt : t m = true := Bool.eq_true_of_not_eq_false hne
              have := hmono mid m (by omega) (by omega) hm2 hmt
              rw [ht] at this; exact Bool.false_ne_true this
          · simp only [↓reduceIte]
            have hrec := ih (hi - (mid + 1)) (by omega) (lo := mid + 1) (hi := hi)
              (fun m m' h1 h2 h3 => hmono m m' (by omega) h2 h3) rfl
            refine ⟨by omega, by omega, fun m hm1 hm2 => ?_, hrec.2.2.2⟩
            by_cases hmm : m ≤ mid
            · exact hmono m mid hm1 hmm (by omega) ht
            · exact hrec.2.2.1 m (by omega) hm2
        · simp only [h, ↓reduceDIte, TimeM.ret_pure]
          exact ⟨le_rfl, le_max_left _ _, fun _ h1 h2 => by omega, fun _ _ h2 => by omega⟩
  · exact hcore.1
  · exact hcore.2.1
  · exact hcore.2.2.1
  · exact hcore.2.2.2

end BinarySearch

section TimedMerge

variable {α : Type*}

/-- Timed two-way merge of lists `xs` and `ys` using comparator `le`, charging `1` tick per
element emitted. -/
def mergeTimeM (le : α → α → Bool) : List α → List α → TimeM ℕ (List α)
  | [], ys => do TimeM.tick ys.length; return ys
  | xs, [] => do TimeM.tick xs.length; return xs
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if le x y then
      let rest ← mergeTimeM le xs (y :: ys)
      return x :: rest
    else
      let rest ← mergeTimeM le (x :: xs) ys
      return y :: rest

theorem mergeTimeM_spec (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (xs ys : List α)
    (hxs : xs.Pairwise (fun a b => le a b = true))
    (hys : ys.Pairwise (fun a b => le a b = true)) :
    (mergeTimeM le xs ys).ret.Perm (xs ++ ys) ∧
      (mergeTimeM le xs ys).ret.Pairwise (fun a b => le a b = true) ∧
      (mergeTimeM le xs ys).time = xs.length + ys.length := by
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing xs ys with
  | _ m ih =>
    subst hn
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [mergeTimeM]
      | cons y ys => simpa [mergeTimeM] using hys
    | cons x xs =>
      cases ys with
      | nil => simpa [mergeTimeM] using hxs
      | cons y ys =>
        rw [mergeTimeM]
        simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        have ⟨hx_xs, hxs_pw⟩ := List.pairwise_cons.mp hxs
        have ⟨hy_ys, hys_pw⟩ := List.pairwise_cons.mp hys
        cases hxy : le x y
        · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_pure]
          have hyx : le y x = true := by
            rcases htotal x y with h1 | h2
            · rw [hxy] at h1; exact absurd h1 Bool.false_ne_true
            · exact h2
          have hrec := ih ((x :: xs).length + ys.length) (by simp) (x :: xs) ys hxs hys_pw rfl
          have hperm : (y :: (mergeTimeM le (x :: xs) ys).ret).Perm ((x :: xs) ++ y :: ys) :=
            (hrec.1.cons y).trans List.perm_middle.symm
          refine ⟨hperm, List.pairwise_cons.mpr ⟨?_, hrec.2.1⟩, ?_⟩
          · intro z hz
            have hz' := hrec.1.mem_iff.mp hz
            rcases List.mem_append.mp hz' with hzx | hzy
            · rcases List.mem_cons.mp hzx with rfl | hzx'
              · exact hyx
              · exact htrans y x z hyx (hx_xs z hzx')
            · exact hy_ys z hzy
          · simp only [List.length_cons] at hrec ⊢; omega
        · simp only [↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
          have hrec := ih (xs.length + (y :: ys).length) (by simp) xs (y :: ys) hxs_pw hys rfl
          refine ⟨hrec.1.cons x, List.pairwise_cons.mpr ⟨?_, hrec.2.1⟩, ?_⟩
          · intro z hz
            have hz' := hrec.1.mem_iff.mp hz
            rcases List.mem_append.mp hz' with hzx | hzy
            · exact hx_xs z hzx
            · rcases List.mem_cons.mp hzy with rfl | hzy'
              · exact hxy
              · exact htrans x y z hxy (hy_ys z hzy')
          · simp only [List.length_cons] at hrec ⊢; omega

/-- One pairwise merge pass over a list of sorted lists, halving the number of lists. -/
def mergePassTimeM (le : α → α → Bool) : List (List α) → TimeM ℕ (List (List α))
  | [] => pure []
  | [xs] => do TimeM.tick 1; return [xs]
  | xs :: ys :: rest => do
    let m ← mergeTimeM le xs ys
    let rest' ← mergePassTimeM le rest
    return m :: rest'

private theorem mergePassTimeM_length (le : α → α → Bool) (ls : List (List α)) :
    (mergePassTimeM le ls).ret.length = (ls.length + 1) / 2 := by
  fun_induction mergePassTimeM le ls with
  | case1 => simp
  | case2 xs => simp
  | case3 xs ys rest ih => simp [ih]; omega

private theorem mergePassTimeM_spec (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (ls : List (List α)) (hsorted : ∀ l ∈ ls, l.Pairwise (fun a b => le a b = true)) :
    let out := (mergePassTimeM le ls).ret
    out.length = (ls.length + 1) / 2 ∧
      out.flatten.Perm ls.flatten ∧
      (∀ l ∈ out, l.Pairwise (fun a b => le a b = true)) ∧
      (mergePassTimeM le ls).time ≤ ls.flatten.length + 1 := by
  fun_induction mergePassTimeM le ls with
  | case1 => simp
  | case2 xs =>
    refine ⟨by simp, by simp, ?_, by simp⟩
    intro m hm
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at hm
    subst hm
    exact hsorted m (by simp)
  | case3 xs ys rest ih =>
    have hxs : xs.Pairwise (fun a b => le a b = true) := hsorted xs (by simp)
    have hys : ys.Pairwise (fun a b => le a b = true) := hsorted ys (by simp)
    have hrest : ∀ l ∈ rest, l.Pairwise (fun a b => le a b = true) :=
      fun l hl => hsorted l (by simp [hl])
    obtain ⟨hlen, hperm, hsort, htime⟩ := ih hrest
    obtain ⟨hm_perm, hm_sorted, hm_time⟩ := mergeTimeM_spec le htotal htrans xs ys hxs hys
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      omega
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.flatten_cons]
      rw [← List.append_assoc]
      exact hm_perm.append hperm
    · intro l hl
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons] at hl
      rcases hl with rfl | hl'
      · exact hm_sorted
      · exact hsort l hl'
    · simp only [TimeM.time_bind, TimeM.time_pure, hm_time, List.flatten_cons, List.length_append]
      omega

/-- Fuel-bounded bottom-up $k$-way merge helper. -/
private def kWayMergeAux (le : α → α → Bool) : ℕ → List (List α) → TimeM ℕ (List α)
  | _, [] => pure []
  | _, [xs] => pure xs
  | 0, xs :: _ => pure xs
  | fuel + 1, xs :: ys :: rest => do
    let next ← mergePassTimeM le (xs :: ys :: rest)
    kWayMergeAux le fuel next

/-- Bottom-up $k$-way merge of `ls` in $O(d \log(|ls| + 1))$ time, where `d = ls.flatten.length`. -/
def kWayMerge (le : α → α → Bool) (ls : List (List α)) : TimeM ℕ (List α) :=
  kWayMergeAux le ls.length ls

private theorem kWayMergeAux_spec (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (ls : List (List α)),
      ls.length ≤ fuel + 1 →
      (∀ l ∈ ls, l.Pairwise (fun a b => le a b = true)) →
      let out := (kWayMergeAux le fuel ls).ret
      out.Perm ls.flatten ∧
        out.Pairwise (fun a b => le a b = true) ∧
        (kWayMergeAux le fuel ls).time ≤ (ls.flatten.length + 1) * (Nat.clog 2 ls.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ls hlen hsorted
    cases ls with
    | nil => simp [kWayMergeAux]
    | cons xs rest =>
      cases rest with
      | nil => exact ⟨by simp [kWayMergeAux], by simpa [kWayMergeAux] using hsorted xs (by simp),
          by simp [kWayMergeAux]⟩
      | cons ys r => simp at hlen
  | succ fuel ih =>
    intro ls hlen hsorted
    cases ls with
    | nil => simp [kWayMergeAux]
    | cons xs rest1 =>
      cases rest1 with
      | nil => exact ⟨by simp [kWayMergeAux], by simpa [kWayMergeAux] using hsorted xs (by simp),
          by simp [kWayMergeAux]⟩
      | cons ys rest =>
        rw [kWayMergeAux]
        have hpass := mergePassTimeM_spec le htotal htrans (xs :: ys :: rest) hsorted
        obtain ⟨hlen_n, hperm, hsort, htime⟩ := hpass
        set next := (mergePassTimeM le (xs :: ys :: rest)).ret
        have hnext_le : next.length ≤ fuel + 1 := by
          simp only [List.length_cons] at hlen hlen_n ⊢; omega
        obtain ⟨hperm', hsort', htime'⟩ := ih next hnext_le hsort
        have hlen_flat : next.flatten.length = (xs :: ys :: rest).flatten.length := hperm.length_eq
        have hclog : Nat.clog 2 (xs :: ys :: rest).length =
            Nat.clog 2 (((xs :: ys :: rest).length + 1) / 2) + 1 := by
          rw [Nat.clog_of_two_le (by omega) (by simp only [List.length_cons]; omega)]
          have hdiv : ((xs :: ys :: rest).length + 2 - 1) / 2 =
              ((xs :: ys :: rest).length + 1) / 2 := by omega
          rw [hdiv]
        refine ⟨by simpa using hperm'.trans hperm, by simpa using hsort', ?_⟩
        simp only [TimeM.time_bind]
        change (mergePassTimeM le (xs :: ys :: rest)).time + (kWayMergeAux le fuel next).time ≤ _
        rw [hlen_n, hlen_flat] at htime'
        have hmul : ((xs :: ys :: rest).flatten.length + 1) *
              Nat.clog 2 (xs :: ys :: rest).length =
            ((xs :: ys :: rest).flatten.length + 1) *
              Nat.clog 2 (((xs :: ys :: rest).length + 1) / 2) +
              ((xs :: ys :: rest).flatten.length + 1) := by
          rw [hclog, Nat.mul_add, Nat.mul_one]
        omega

/-- Correctness and $O(d \log(|ls| + 1))$ time bound for `kWayMerge`. -/
theorem kWayMerge_spec (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (ls : List (List α)) (hsorted : ∀ l ∈ ls, l.Pairwise (fun a b => le a b = true)) :
    let out := (kWayMerge le ls).ret
    out.Perm ls.flatten ∧
      out.Pairwise (fun a b => le a b = true) ∧
      (kWayMerge le ls).time ≤ (ls.flatten.length + 1) * (Nat.clog 2 ls.length) :=
  kWayMergeAux_spec le htotal htrans ls.length ls (Nat.le_succ _) hsorted

/-- Timed merge sort via `kWayMerge` on singletons, running in $O(n \log(n + 1))$ time. -/
def mergeSortBy (le : α → α → Bool) (xs : List α) : TimeM ℕ (List α) := do
  TimeM.tick xs.length
  kWayMerge le (xs.map fun x => [x])

theorem mergeSortBy_spec (le : α → α → Bool)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (xs : List α) :
    (mergeSortBy le xs).ret.Perm xs ∧
      (mergeSortBy le xs).ret.Pairwise (fun a b => le a b = true) ∧
      (mergeSortBy le xs).time ≤ xs.length + (xs.length + 1) * Nat.clog 2 xs.length := by
  have hsingle : ∀ l ∈ xs.map (fun x => [x]), l.Pairwise (fun a b => le a b = true) := by
    intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨x, _, rfl⟩ := hl
    simp
  have hflat : (xs.map fun x => [x]).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons a t ih => simp [ih]
  have hkm := kWayMerge_spec le htotal htrans (xs.map fun x => [x]) hsingle
  rw [hflat, List.length_map] at hkm
  exact ⟨by simpa [mergeSortBy] using hkm.1, by simpa [mergeSortBy] using hkm.2.1,
    by simp only [mergeSortBy, TimeM.time_bind, TimeM.time_tick]; omega⟩

end TimedMerge

section PatienceSorting

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Output of Algorithm 1 run on a range `S[l..r)` with length cap `cap`. -/
structure PatienceResult (n : ℕ) where
  /-- Exclusive end index `stop` where the scan terminated (`l ≤ stop ≤ r`). -/
  stop : ℕ
  /-- Final tail indices `tails[p]` (strictly increasing in value; size = LIS on `[l, stop)`). -/
  tails : Array (Fin n)
  /-- Decreasing piles `piles[p]` (stored in increasing index order after final reverse). -/
  piles : Array (List (Fin n))
  /-- Predecessor pointers indexed by `j - l` (`0 ≤ j - l < stop - l`) for LIS reconstruction. -/
  prev : Array (Option (Fin n))

/-- Internal state of Algorithm 1 during the left-to-right scan. -/
private structure PatienceState (n : ℕ) where
  tails : Array (Fin n)
  pilesRev : Array (List (Fin n))
  prev : Array (Option (Fin n))

/-- Single step of Algorithm 1 inserting `j : Fin n`. -/
private def patienceStep (S : Fin n → α) (st : PatienceState n) (j : Fin n) :
    TimeM ℕ (PatienceState n) := do
  let p ← lowerBoundTimeM
    (fun m => if hm : m < st.tails.size then decide (S st.tails[m] < S j) else false)
    0 st.tails.size
  TimeM.tick 3
  let pred : Option (Fin n) := if hp : 0 < p ∧ p - 1 < st.tails.size then
    some st.tails[p - 1] else none
  let prev' := st.prev.push pred
  if hp : p < st.tails.size then
    let tails' := st.tails.set p j hp
    let piles' := if hpi : p < st.pilesRev.size then
      st.pilesRev.set p (j :: st.pilesRev[p]) hpi
    else st.pilesRev
    return ⟨tails', piles', prev'⟩
  else
    return ⟨st.tails.push j, st.pilesRev.push [j], prev'⟩

/-- Main loop of Algorithm 1 scanning `j` from `cur` up to `r`, stopping early if `cap > 0` and
`st.tails.size ≥ cap`. -/
private def patienceLoop (S : Fin n → α) (r cap : ℕ) (hr : r ≤ n)
    (cur : ℕ) (st : PatienceState n) : TimeM ℕ (ℕ × PatienceState n) :=
  if h : cur < r then
    if cap > 0 ∧ st.tails.size ≥ cap then
      pure (cur, st)
    else
      do
        let st' ← patienceStep S st ⟨cur, by omega⟩
        patienceLoop S r cap hr (cur + 1) st'
  else
    pure (cur, st)
termination_by r - cur

/-- Reverse a list in `TimeM ℕ`, charging `1` tick per element. -/
private def reverseTimeM {β : Type*} (l : List β) : TimeM ℕ (List β) := do
  TimeM.tick l.length
  return l.reverse

/-- Helper loop reversing each pile in `pilesRev` from index `i` onward. -/
private def reversePilesAux {β : Type*} (pilesRev : Array (List β))
    (i : ℕ) (acc : Array (List β)) : TimeM ℕ (Array (List β)) :=
  if hi : i < pilesRev.size then do
    let rev ← reverseTimeM pilesRev[i]
    TimeM.tick 1
    reversePilesAux pilesRev (i + 1) (acc.push rev)
  else
    pure acc
termination_by pilesRev.size - i

/-- Reverse all piles in `pilesRev` in $O(\text{total elements} + \text{piles})$ time. -/
private def reversePilesTimeM {β : Type*} (pilesRev : Array (List β)) :
    TimeM ℕ (Array (List β)) :=
  reversePilesAux pilesRev 0 #[]

/-- **Algorithm 1** (`\label{alg:lis}`, `main.tex:164-177`): Patience Sorting on `S[l..r)` with
optional early-stop cap `cap` (`cap = 0` means no early stop). -/
def patienceLISCap (S : Fin n → α) (l r cap : ℕ) (hr : r ≤ n) :
    TimeM ℕ (PatienceResult n) := do
  let (stop, st) ← patienceLoop S r cap hr l ⟨#[], #[], #[]⟩
  let piles ← reversePilesTimeM st.pilesRev
  return ⟨stop, st.tails, piles, st.prev⟩

/-- Trace back an increasing subsequence of length `len` ending at `cur` using `prev` array. -/
private def traceLISAux (l : ℕ) (prev : Array (Option (Fin n))) :
    ℕ → Fin n → List (Fin n) → TimeM ℕ (List (Fin n))
  | 0, _, acc => pure acc
  | steps + 1, cur, acc => do
    TimeM.tick 1
    let acc' := cur :: acc
    match prev[cur.val - l]? with
    | some (some p) => traceLISAux l prev steps p acc'
    | _ => pure acc'

/-- Reconstruct an actual LIS of `S[l..res.stop)` from `PatienceResult` in $O(\text{res})$ time. -/
def PatienceResult.reconstructLIS (l : ℕ) (res : PatienceResult n) : TimeM ℕ (List (Fin n)) :=
  if h : 0 < res.tails.size then
    traceLISAux l res.prev res.tails.size res.tails[res.tails.size - 1] []
  else
    pure []

/-- Complete loop invariant for `PatienceState` after processing `S[l..cur)`. -/
private structure PatienceInv (S : Fin n → α) (l cur : ℕ) (st : PatienceState n) : Prop where
  size_piles : st.pilesRev.size = st.tails.size
  size_prev : st.prev.size = cur - l
  tails_range : ∀ (p : ℕ) (hp : p < st.tails.size),
    l ≤ (st.tails[p]'hp).val ∧ (st.tails[p]'hp).val < cur
  tails_strictMono : ∀ (p q : ℕ) (hp : p < st.tails.size) (hq : q < st.tails.size),
    p < q → S (st.tails[p]'hp) < S (st.tails[q]'hq)
  /-- Every index `j ∈ [l, cur)` lies in some pile `p`, with `st.tails[p]` minimal tail for
  increasing subsequences of length `p + 1`. -/
  piles_head : ∀ (p : ℕ) (hp : p < st.pilesRev.size),
    (st.pilesRev[p]'hp).head? = some (st.tails[p]'(by rw [← size_piles]; exact hp))
  piles_dec : ∀ (p : ℕ) (hp : p < st.pilesRev.size),
    IsDecSubseq S (st.pilesRev[p]'hp).reverse
  piles_range : ∀ (p : ℕ) (hp : p < st.pilesRev.size),
    InRange l cur (st.pilesRev[p]'hp)
  /-- Partition property: every `j ∈ [l, cur)` appears in a unique pile. -/
  mem_iff : ∀ j : Fin n, (l ≤ j.val ∧ j.val < cur) ↔
    ∃ (p : ℕ) (hp : p < st.pilesRev.size), j ∈ st.pilesRev[p]'hp
  piles_disjoint : ∀ (p q : ℕ) (hp : p < st.pilesRev.size) (hq : q < st.pilesRev.size),
    p ≠ q → ∀ j, j ∈ st.pilesRev[p]'hp → j ∉ st.pilesRev[q]'hq
  /-- Pile-order property: if `u < v` and `S u < S v` then `pile(u) < pile(v)`. -/
  pile_lt_of_lt : ∀ (p q : ℕ) (hp : p < st.pilesRev.size) (hq : q < st.pilesRev.size)
    (u v : Fin n), u ∈ st.pilesRev[p]'hp → v ∈ st.pilesRev[q]'hq →
    u < v → S u < S v → p < q
  /-- Backpointer chain invariant: every element in pile `p` starts a valid chain of `prev`
  pointers forming an increasing subsequence of length `p + 1` in `[l, cur)` ending at it. -/
  prev_chain : ∀ (p : ℕ) (hp : p < st.pilesRev.size) (u : Fin n), u ∈ st.pilesRev[p]'hp →
    (p = 0 → st.prev[u.val - l]? = some none) ∧
    (0 < p → ∃ v : Fin n, st.prev[u.val - l]? = some (some v) ∧
      v ∈ st.pilesRev[p - 1]'(by omega) ∧ v < u ∧ S v < S u)

private theorem patienceInv_init (S : Fin n → α) (l : ℕ) :
    PatienceInv S l l ⟨#[], #[], #[]⟩ where
  size_piles := rfl
  size_prev := by simp
  tails_range := fun _ hp => by simp at hp
  tails_strictMono := fun _ _ hp => by simp at hp
  piles_head := fun _ hp => by simp at hp
  piles_dec := fun _ hp => by simp at hp
  piles_range := fun _ hp => by simp at hp
  mem_iff := fun j => ⟨fun ⟨h1, h2⟩ => by omega, fun ⟨_, hp, _⟩ => by simp at hp⟩
  piles_disjoint := fun _ _ hp => by simp at hp
  pile_lt_of_lt := fun _ _ hp => by simp at hp
  prev_chain := fun _ hp => by simp at hp

private theorem array_getElem_set_ne' {β : Type*} {a : Array β} {i j : ℕ} {v : β}
    (hi : i < a.size) (hj : j < a.size) (hne : i ≠ j) :
    (a.set i v hi)[j]'(by simp [hj]) = a[j]'hj :=
  Array.getElem_set_ne hi hj hne

private theorem patienceInv_step {S : Fin n → α} (hS : Function.Injective S)
    {l cur : ℕ} (hlc : l ≤ cur) (hcur : cur < n) {st : PatienceState n}
    (hinv : PatienceInv S l cur st) :
    let j : Fin n := ⟨cur, hcur⟩
    let res := patienceStep S st j
    PatienceInv S l (cur + 1) res.ret ∧
      res.ret.tails.size ≤ st.tails.size + 1 ∧
      st.tails.size ≤ res.ret.tails.size ∧
      res.time ≤ Nat.log 2 st.tails.size + 4 := by
  set j : Fin n := ⟨cur, hcur⟩
  have hjv : j.val = cur := rfl
  let predFn : ℕ → Bool :=
    fun m => if hm : m < st.tails.size then decide (S st.tails[m] < S j) else false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < st.tails.size →
      predFn m' = true → predFn m = true := by
    intro m m' _ hmm' hm' ht
    have hm : m < st.tails.size := lt_of_le_of_lt hmm' hm'
    simp only [predFn, hm', ↓reduceDIte, decide_eq_true_eq] at ht
    simp only [predFn, hm, ↓reduceDIte, decide_eq_true_eq]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · exact lt_trans (hinv.tails_strictMono m m' hm hm' hlt) ht
  have hbs := lowerBoundTimeM_spec predFn (lo := 0) (hi := st.tails.size) hmono
  set p := (lowerBoundTimeM predFn 0 st.tails.size).ret
  have hp_le : p ≤ st.tails.size := by simpa using hbs.2.1
  have hp_lt_val : ∀ m, m < p → ∀ (hm : m < st.tails.size), S (st.tails[m]'hm) < S j := by
    intro m hmp hm
    have := hbs.2.2.1 m (Nat.zero_le m) hmp
    simpa [predFn, hm] using this
  have hp_ge_val : ∀ m (hm : m < st.tails.size), p ≤ m → S j < S (st.tails[m]'hm) := by
    intro m hm hpm
    have hfalse := hbs.2.2.2.1 m hpm hm
    simp only [predFn, hm, ↓reduceDIte, decide_eq_false_iff_not] at hfalse
    have hne : j ≠ st.tails[m]'hm := by
      have hlt := (hinv.tails_range m hm).2
      intro heq
      have := congrArg Fin.val heq
      omega
    exact lt_of_le_of_ne (not_lt.mp hfalse) (fun heq => hne (hS heq))
  have htime : (patienceStep S st j).time ≤ Nat.log 2 st.tails.size + 4 := by
    have ht1 : (patienceStep S st j).time =
        (lowerBoundTimeM predFn 0 st.tails.size).time + 3 := by
      unfold patienceStep
      simp only [TimeM.time_bind, TimeM.time_tick, predFn]
      split_ifs <;> simp
    have ht2 := hbs.2.2.2.2
    simp only [Nat.sub_zero] at ht2
    omega
  set newPred : Option (Fin n) :=
    if hp : 0 < p ∧ p - 1 < st.tails.size then some st.tails[p - 1] else none
  have hprev_get_old : ∀ idx, idx < st.prev.size →
      (st.prev.push newPred)[idx]? = st.prev[idx]? := by
    intro idx hidx
    rw [Array.getElem?_push_lt hidx, Array.getElem?_eq_getElem hidx]
  have hprev_get_new : (st.prev.push newPred)[cur - l]? = some newPred := by
    rw [← hinv.size_prev, Array.getElem?_push_size]
  -- Helper: any old element `u` in pile `q` with `S u < S j` satisfies `q < p`
  have hq_lt_p : ∀ (q : ℕ) (hq : q < st.pilesRev.size) (u : Fin n),
      u ∈ st.pilesRev[q]'hq → S u < S j → q < p := by
    intro q hq u hu hSu
    by_contra hnot
    have hpq : p ≤ q := not_lt.mp hnot
    have hqt : q < st.tails.size := by rw [← hinv.size_piles]; exact hq
    have hhead := hinv.piles_head q hq
    have htail_le : S (st.tails[q]'hqt) ≤ S u := by
      cases hpr : st.pilesRev[q]'hq with
      | nil => rw [hpr] at hu; simp at hu
      | cons hd tl =>
        rw [hpr] at hhead hu
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rcases List.mem_cons.mp hu with rfl | hutl
        · exact le_rfl
        · have hdec := hinv.piles_dec q hq
          rw [hpr, List.reverse_cons, isDecSubseq_iff, List.pairwise_append] at hdec
          have hmem_rev : u ∈ tl.reverse := List.mem_reverse.mpr hutl
          exact le_of_lt (hdec.2.2 u hmem_rev (st.tails[q]'hqt) (by simp)).2
    have hgt := hp_ge_val q hqt hpq
    exact not_lt_of_ge htail_le (lt_trans hSu hgt)
  -- Helper: pushing `j` onto pile `p` preserves `IsDecSubseq`
  have hdec_cons : ∀ (hp : p < st.pilesRev.size),
      IsDecSubseq S (j :: st.pilesRev[p]'hp).reverse := by
    intro hp
    have hpt : p < st.tails.size := by rw [← hinv.size_piles]; exact hp
    rw [List.reverse_cons, isDecSubseq_iff, List.pairwise_append]
    refine ⟨isDecSubseq_iff.mp (hinv.piles_dec p hp), by simp, fun u hu v hv => ?_⟩
    simp only [List.mem_singleton] at hv; subst hv
    have hu' : u ∈ st.pilesRev[p]'hp := List.mem_reverse.mp hu
    have hult : u < j :=
      Fin.lt_def.mpr (inRange_iff.mp (hinv.piles_range p hp) u hu').2
    have hSlt : S j < S u := by
      cases hpr : st.pilesRev[p]'hp with
      | nil => rw [hpr] at hu'; simp at hu'
      | cons hd tl =>
        have hhead := hinv.piles_head p hp
        rw [hpr] at hhead hu'
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hgt := hp_ge_val p hpt le_rfl
        rcases List.mem_cons.mp hu' with rfl | hutl
        · exact hgt
        · have hdec := hinv.piles_dec p hp
          rw [hpr, List.reverse_cons, isDecSubseq_iff, List.pairwise_append] at hdec
          exact lt_trans hgt
            (hdec.2.2 u (List.mem_reverse.mpr hutl) (st.tails[p]'hpt) (by simp)).2
    exact ⟨hult, hSlt⟩
  by_cases hp : p < st.tails.size
  · -- Update existing pile `p`
    have hpi : p < st.pilesRev.size := by rw [hinv.size_piles]; exact hp
    have hret : (patienceStep S st j).ret =
        ⟨st.tails.set p j hp, st.pilesRev.set p (j :: st.pilesRev[p]'hpi) hpi,
         st.prev.push newPred⟩ := by
      simp [patienceStep, predFn, p, newPred, hp, hpi]
    refine ⟨?_, ?_, ?_, htime⟩
    · rw [hret]
      refine
        { size_piles := by simp [hinv.size_piles]
          size_prev := by simp [hinv.size_prev]; omega
          tails_range := fun q hq => by
            simp only [Array.size_set] at hq
            by_cases hqp : q = p
            · subst hqp; simp [j]; omega
            · rw [array_getElem_set_ne' hp hq (Ne.symm hqp)]
              have := hinv.tails_range q hq; omega
          tails_strictMono := fun a b ha hb hab => by
            simp only [Array.size_set] at ha hb
            by_cases hap : a = p
            · subst hap
              rw [Array.getElem_set_self, array_getElem_set_ne' hp hb (ne_of_lt hab)]
              exact hp_ge_val b hb (le_of_lt hab)
            · by_cases hbp : b = p
              · subst hbp
                rw [array_getElem_set_ne' hp ha (ne_of_gt hab), Array.getElem_set_self]
                exact hp_lt_val a hab ha
              · rw [array_getElem_set_ne' hp ha (Ne.symm hap),
                  array_getElem_set_ne' hp hb (Ne.symm hbp)]
                exact hinv.tails_strictMono a b ha hb hab
          piles_head := fun q hq => by
            simp only [Array.size_set] at hq
            have hqt : q < st.tails.size := by rw [← hinv.size_piles]; exact hq
            by_cases hqp : q = p
            · subst hqp; simp
            · rw [array_getElem_set_ne' hpi hq (Ne.symm hqp),
                array_getElem_set_ne' hp hqt (Ne.symm hqp)]
              exact hinv.piles_head q hq
          piles_dec := fun q hq => by
            simp only [Array.size_set] at hq
            by_cases hqp : q = p
            · subst hqp; rw [Array.getElem_set_self]; exact hdec_cons hpi
            · rw [array_getElem_set_ne' hpi hq (Ne.symm hqp)]
              exact hinv.piles_dec q hq
          piles_range := fun q hq => inRange_iff.mpr fun u hu => by
            simp only [Array.size_set] at hq
            by_cases hqp : q = p
            · subst hqp
              rw [Array.getElem_set_self] at hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨hlc, Nat.lt_succ_self cur⟩
              · have := inRange_iff.mp (hinv.piles_range p hpi) u hu'; omega
            · rw [array_getElem_set_ne' hpi hq (Ne.symm hqp)] at hu
              have := inRange_iff.mp (hinv.piles_range q hq) u hu; omega
          mem_iff := fun u => by
            constructor
            · rintro ⟨hlu, hu_lt⟩
              by_cases huc : u.val = cur
              · have huj : u = j := Fin.ext huc
                subst huj
                exact ⟨p, by simp [hpi], by simp⟩
              · obtain ⟨q, hq, hmem⟩ := (hinv.mem_iff u).mp ⟨hlu, by omega⟩
                refine ⟨q, by simp [hq], ?_⟩
                by_cases hqp : q = p
                · subst hqp; simp [hmem]
                · rw [array_getElem_set_ne' hpi hq (Ne.symm hqp)]; exact hmem
            · rintro ⟨q, hq, hmem⟩
              simp only [Array.size_set] at hq
              by_cases hqp : q = p
              · subst hqp
                rw [Array.getElem_set_self] at hmem
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact ⟨hlc, Nat.lt_succ_self cur⟩
                · have := (hinv.mem_iff u).mpr ⟨p, hpi, hmem'⟩; omega
              · rw [array_getElem_set_ne' hpi hq (Ne.symm hqp)] at hmem
                have := (hinv.mem_iff u).mpr ⟨q, hq, hmem⟩; omega
          piles_disjoint := fun a b ha hb hab u hua hub => by
            simp only [Array.size_set] at ha hb
            by_cases hap : a = p
            · subst hap
              rw [Array.getElem_set_self] at hua
              rw [array_getElem_set_ne' hpi hb hab] at hub
              rcases List.mem_cons.mp hua with rfl | hua'
              · have := (inRange_iff.mp (hinv.piles_range b hb) j hub).2; omega
              · exact hinv.piles_disjoint p b hpi hb hab u hua' hub
            · by_cases hbp : b = p
              · subst hbp
                rw [array_getElem_set_ne' hpi ha (Ne.symm hap)] at hua
                rw [Array.getElem_set_self] at hub
                rcases List.mem_cons.mp hub with rfl | hub'
                · have := (inRange_iff.mp (hinv.piles_range a ha) j hua).2; omega
                · exact hinv.piles_disjoint a p ha hpi hab u hua hub'
              · rw [array_getElem_set_ne' hpi ha (Ne.symm hap)] at hua
                rw [array_getElem_set_ne' hpi hb (Ne.symm hbp)] at hub
                exact hinv.piles_disjoint a b ha hb hab u hua hub
          pile_lt_of_lt := fun a b ha hb u v hu hv huv hSuv => by
            simp only [Array.size_set] at ha hb
            have hu_old : u.val < cur := by
              have hv_le : v.val ≤ cur := by
                by_cases hbp : b = p
                · subst hbp; rw [Array.getElem_set_self] at hv
                  rcases List.mem_cons.mp hv with rfl | hv'
                  · exact le_rfl
                  · exact le_of_lt (inRange_iff.mp (hinv.piles_range p hpi) v hv').2
                · rw [array_getElem_set_ne' hpi hb (Ne.symm hbp)] at hv
                  exact le_of_lt (inRange_iff.mp (hinv.piles_range b hb) v hv).2
              have := Fin.lt_def.mp huv
              omega
            have hu_mem : u ∈ st.pilesRev[a]'ha := by
              by_cases hap : a = p
              · subst hap; rw [Array.getElem_set_self] at hu
                rcases List.mem_cons.mp hu with rfl | hu'
                · omega
                · exact hu'
              · rwa [array_getElem_set_ne' hpi ha (Ne.symm hap)] at hu
            by_cases hbp : b = p
            · subst hbp
              rw [Array.getElem_set_self] at hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hq_lt_p a ha u hu_mem hSuv
              · exact hinv.pile_lt_of_lt a p ha hpi u v hu_mem hv' huv hSuv
            · rw [array_getElem_set_ne' hpi hb (Ne.symm hbp)] at hv
              exact hinv.pile_lt_of_lt a b ha hb u v hu_mem hv huv hSuv
          prev_chain := fun q hq u hu => by
            simp only [Array.size_set] at hq
            by_cases hqj : q = p ∧ u = j
            · rcases hqj with ⟨rfl, rfl⟩
              constructor
              · intro hp0; rw [hprev_get_new]; simp [newPred, hp0]
              · intro hp0
                have hpm1 : p - 1 < st.tails.size := by omega
                have hpm1_p : p - 1 < st.pilesRev.size := by omega
                refine ⟨st.tails[p - 1]'hpm1, ?_, ?_, ?_, ?_⟩
                · rw [hprev_get_new]; simp [newPred, hp0, hpm1]
                · rw [array_getElem_set_ne' hpi hpm1_p (by omega)]
                  have hhead := hinv.piles_head (p - 1) hpm1_p
                  exact List.mem_of_head? hhead
                · exact Fin.lt_def.mpr (hinv.tails_range (p - 1) hpm1).2
                · exact hp_lt_val (p - 1) (by omega) hpm1
            · have hu_old_mem : u ∈ st.pilesRev[q]'hq := by
                by_cases hqp : q = p
                · subst hqp; rw [Array.getElem_set_self] at hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact absurd ⟨rfl, rfl⟩ hqj
                  · exact hu'
                · rwa [array_getElem_set_ne' hpi hq (Ne.symm hqp)] at hu
              have hur := inRange_iff.mp (hinv.piles_range q hq) u hu_old_mem
              have hidx : u.val - l < st.prev.size := by rw [hinv.size_prev]; omega
              have hch := hinv.prev_chain q hq u hu_old_mem
              refine ⟨fun hq0 => by rw [hprev_get_old _ hidx]; exact hch.1 hq0, fun hq0 => ?_⟩
              obtain ⟨v, hv_prev, hv_mem, hvu, hSvu⟩ := hch.2 hq0
              refine ⟨v, by rw [hprev_get_old _ hidx]; exact hv_prev, ?_, hvu, hSvu⟩
              have hqm1_lt : q - 1 < st.pilesRev.size := by omega
              by_cases hqm1 : q - 1 = p
              · simp only [hqm1, Array.getElem_set_self]
                exact List.mem_cons_of_mem j (by simpa [hqm1] using hv_mem)
              · rw [array_getElem_set_ne' hpi hqm1_lt (Ne.symm hqm1)]
                exact hv_mem }
    · rw [hret]; simp
    · rw [hret]; simp
  · -- Append new pile `p = st.tails.size`
    have hpeq : p = st.tails.size := by omega
    have hret : (patienceStep S st j).ret =
        ⟨st.tails.push j, st.pilesRev.push [j], st.prev.push newPred⟩ := by
      simp [patienceStep, predFn, p, newPred, hp]
    refine ⟨?_, ?_, ?_, htime⟩
    · rw [hret]
      refine
        { size_piles := by simp [hinv.size_piles]
          size_prev := by simp [hinv.size_prev]; omega
          tails_range := fun q hq => by
            simp only [Array.size_push] at hq
            by_cases hqp : q < st.tails.size
            · rw [Array.getElem_push_lt hqp]; have := hinv.tails_range q hqp; omega
            · have hqeq : q = st.tails.size := by omega
              subst hqeq; rw [Array.getElem_push_eq]; exact ⟨hlc, Nat.lt_succ_self cur⟩
          tails_strictMono := fun a b ha hb hab => by
            simp only [Array.size_push] at ha hb
            by_cases hblt : b < st.tails.size
            · rw [Array.getElem_push_lt (lt_trans hab hblt), Array.getElem_push_lt hblt]
              exact hinv.tails_strictMono a b (lt_trans hab hblt) hblt hab
            · have hbeq : b = st.tails.size := by omega
              subst hbeq
              rw [Array.getElem_push_lt hab, Array.getElem_push_eq]
              exact hp_lt_val a (by omega) hab
          piles_head := fun q hq => by
            simp only [Array.size_push] at hq
            by_cases hqlt : q < st.pilesRev.size
            · have hqt : q < st.tails.size := by rw [← hinv.size_piles]; exact hqlt
              rw [Array.getElem_push_lt hqlt, Array.getElem_push_lt hqt]
              exact hinv.piles_head q hqlt
            · have hqeq : q = st.pilesRev.size := by omega
              subst hqeq
              rw [Array.getElem_push_eq]
              have hqt_eq : st.pilesRev.size = st.tails.size := hinv.size_piles
              simp [hqt_eq]
          piles_dec := fun q hq => by
            simp only [Array.size_push] at hq
            by_cases hqlt : q < st.pilesRev.size
            · rw [Array.getElem_push_lt hqlt]; exact hinv.piles_dec q hqlt
            · have hqeq : q = st.pilesRev.size := by omega
              subst hqeq; rw [Array.getElem_push_eq]; simp [isDecSubseq_iff]
          piles_range := fun q hq => inRange_iff.mpr fun u hu => by
            simp only [Array.size_push] at hq
            by_cases hqlt : q < st.pilesRev.size
            · rw [Array.getElem_push_lt hqlt] at hu
              have := inRange_iff.mp (hinv.piles_range q hqlt) u hu; omega
            · have hqeq : q = st.pilesRev.size := by omega
              subst hqeq; rw [Array.getElem_push_eq] at hu
              simp only [List.mem_singleton] at hu; subst hu
              exact ⟨hlc, Nat.lt_succ_self cur⟩
          mem_iff := fun u => by
            constructor
            · rintro ⟨hlu, hu_lt⟩
              by_cases huc : u.val = cur
              · have huj : u = j := Fin.ext huc
                subst huj
                exact ⟨st.pilesRev.size, by simp, by simp⟩
              · obtain ⟨q, hq, hmem⟩ := (hinv.mem_iff u).mp ⟨hlu, by omega⟩
                exact ⟨q, by simp; omega, by rwa [Array.getElem_push_lt hq]⟩
            · rintro ⟨q, hq, hmem⟩
              simp only [Array.size_push] at hq
              by_cases hqlt : q < st.pilesRev.size
              · rw [Array.getElem_push_lt hqlt] at hmem
                have := (hinv.mem_iff u).mpr ⟨q, hqlt, hmem⟩; omega
              · have hqeq : q = st.pilesRev.size := by omega
                subst hqeq; rw [Array.getElem_push_eq] at hmem
                simp only [List.mem_singleton] at hmem; subst hmem
                exact ⟨hlc, Nat.lt_succ_self cur⟩
          piles_disjoint := fun a b ha hb hab u hua hub => by
            simp only [Array.size_push] at ha hb
            by_cases halt : a < st.pilesRev.size
            · by_cases hblt : b < st.pilesRev.size
              · rw [Array.getElem_push_lt halt] at hua
                rw [Array.getElem_push_lt hblt] at hub
                exact hinv.piles_disjoint a b halt hblt hab u hua hub
              · have hbeq : b = st.pilesRev.size := by omega
                subst hbeq
                rw [Array.getElem_push_lt halt] at hua
                rw [Array.getElem_push_eq] at hub
                simp only [List.mem_singleton] at hub; subst hub
                have := (inRange_iff.mp (hinv.piles_range a halt) j hua).2; omega
            · have haeq : a = st.pilesRev.size := by omega
              subst haeq
              have hblt : b < st.pilesRev.size := by omega
              rw [Array.getElem_push_eq] at hua
              rw [Array.getElem_push_lt hblt] at hub
              simp only [List.mem_singleton] at hua; subst hua
              have := (inRange_iff.mp (hinv.piles_range b hblt) j hub).2; omega
          pile_lt_of_lt := fun a b ha hb u v hu hv huv hSuv => by
            simp only [Array.size_push] at ha hb
            by_cases hblt : b < st.pilesRev.size
            · rw [Array.getElem_push_lt hblt] at hv
              have hv_lt : v.val < cur := (inRange_iff.mp (hinv.piles_range b hblt) v hv).2
              have halt : a < st.pilesRev.size := by
                by_contra hnot
                have haeq : a = st.pilesRev.size := by omega
                subst haeq; rw [Array.getElem_push_eq] at hu
                simp only [List.mem_singleton] at hu; subst hu
                have := Fin.lt_def.mp huv; omega
              rw [Array.getElem_push_lt halt] at hu
              exact hinv.pile_lt_of_lt a b halt hblt u v hu hv huv hSuv
            · have hbeq : b = st.pilesRev.size := by omega
              subst hbeq
              by_cases halt : a < st.pilesRev.size
              · exact halt
              · have haeq : a = st.pilesRev.size := by omega
                subst haeq
                rw [Array.getElem_push_eq] at hu hv
                simp only [List.mem_singleton] at hu hv
                subst hu; subst hv
                exact absurd rfl (ne_of_lt huv)
          prev_chain := fun q hq u hu => by
            simp only [Array.size_push] at hq
            by_cases hqlt : q < st.pilesRev.size
            · rw [Array.getElem_push_lt hqlt] at hu
              have hur := inRange_iff.mp (hinv.piles_range q hqlt) u hu
              have hidx : u.val - l < st.prev.size := by rw [hinv.size_prev]; omega
              have hch := hinv.prev_chain q hqlt u hu
              refine ⟨fun hq0 => by rw [hprev_get_old _ hidx]; exact hch.1 hq0, fun hq0 => ?_⟩
              obtain ⟨v, hv_prev, hv_mem, hvu, hSvu⟩ := hch.2 hq0
              exact ⟨v, by rw [hprev_get_old _ hidx]; exact hv_prev,
                by rw [Array.getElem_push_lt (by omega)]; exact hv_mem, hvu, hSvu⟩
            · have hqeq : q = st.pilesRev.size := by omega
              subst hqeq
              rw [Array.getElem_push_eq] at hu
              simp only [List.mem_singleton] at hu; subst hu
              have hp_eq' : st.pilesRev.size = p := by rw [hinv.size_piles, hpeq]
              constructor
              · intro h0; rw [hprev_get_new]; simp [newPred, show p = 0 by omega]
              · intro hpos
                have hpm1 : p - 1 < st.tails.size := by omega
                have hpm1_p : p - 1 < st.pilesRev.size := by omega
                refine ⟨st.tails[p - 1]'hpm1, ?_, ?_, ?_, ?_⟩
                · rw [hprev_get_new]; simp [newPred, show 0 < p by omega, hpm1]
                · rw [Array.getElem_push_lt (by omega)]
                  have hhead := hinv.piles_head (st.pilesRev.size - 1) (by omega)
                  have heq_idx : st.pilesRev.size - 1 = p - 1 := by omega
                  simpa [heq_idx] using List.mem_of_head? hhead
                · exact Fin.lt_def.mpr (hinv.tails_range (p - 1) hpm1).2
                · exact hp_lt_val (p - 1) (by omega) hpm1 }
    · rw [hret]; simp
    · rw [hret]; simp

private theorem traceLISAux_spec {S : Fin n → α} {l cur : ℕ} {st : PatienceState n}
    (hinv : PatienceInv S l cur st) :
    ∀ (steps : ℕ) (hp : steps < st.pilesRev.size) (u : Fin n) (acc : List (Fin n)),
      u ∈ st.pilesRev[steps]'hp →
      InRange l cur acc →
      IsIncSubseq S acc →
      (∀ v ∈ acc, u < v ∧ S u < S v) →
      let res := traceLISAux l st.prev (steps + 1) u acc
      InRange l cur res.ret ∧
        IsIncSubseq S res.ret ∧
        res.ret.length = steps + 1 + acc.length ∧
        res.time = steps + 1 := by
  intro steps
  induction steps with
  | zero =>
    intro hp u acc hu hacc_r hacc_inc hacc_gt
    have hch := (hinv.prev_chain 0 hp u hu).1 rfl
    have hu_r := inRange_iff.mp (hinv.piles_range 0 hp) u hu
    rw [traceLISAux]
    simp only [hch, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure]
    refine ⟨inRange_iff.mpr ?_, isIncSubseq_iff.mpr ?_, by simp; omega, by omega⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu_r
      · exact inRange_iff.mp hacc_r x hx'
    · exact List.pairwise_cons.mpr ⟨hacc_gt, isIncSubseq_iff.mp hacc_inc⟩
  | succ s ih =>
    intro hp u acc hu hacc_r hacc_inc hacc_gt
    obtain ⟨v, hv_prev, hv_mem, hvu, hSvu⟩ := (hinv.prev_chain (s + 1) hp u hu).2 (Nat.succ_pos s)
    have hu_r := inRange_iff.mp (hinv.piles_range (s + 1) hp) u hu
    have hacc'_r : InRange l cur (u :: acc) := inRange_iff.mpr fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ hu_r) (inRange_iff.mp hacc_r x)
    have hacc'_inc : IsIncSubseq S (u :: acc) :=
      isIncSubseq_iff.mpr (List.pairwise_cons.mpr ⟨hacc_gt, isIncSubseq_iff.mp hacc_inc⟩)
    have hacc'_gt : ∀ w ∈ u :: acc, v < w ∧ S v < S w := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨hvu, hSvu⟩
      · exact ⟨lt_trans hvu (hacc_gt w hw').1, lt_trans hSvu (hacc_gt w hw').2⟩
    have hrec := ih (by omega) v (u :: acc) hv_mem hacc'_r hacc'_inc hacc'_gt
    rw [traceLISAux]
    simp only [hv_prev, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
    · rw [hrec.2.2.1]; simp; omega
    · rw [hrec.2.2.2]; omega

private theorem patienceInv_tails_eq_lisRange {S : Fin n → α} {l cur : ℕ} {st : PatienceState n}
    (hinv : PatienceInv S l cur st) :
    st.tails.size = lisRange S l cur := by
  apply le_antisymm
  · by_cases h0 : st.tails.size = 0
    · omega
    · have hp : st.tails.size - 1 < st.pilesRev.size := by rw [hinv.size_piles]; omega
      have hhead := hinv.piles_head (st.tails.size - 1) hp
      have hmem := List.mem_of_head? hhead
      have htr := traceLISAux_spec hinv (st.tails.size - 1) hp _ [] hmem
        (inRange_iff.mpr fun _ h => by simp at h)
        (isIncSubseq_iff.mpr (by simp)) (fun _ h => by simp at h)
      have hle := length_le_lisRange htr.1 htr.2.1
      rw [htr.2.2.1] at hle
      simp only [List.length_nil, Nat.add_zero] at hle
      omega
  · obtain ⟨idx, hrg, hinc, hlen⟩ := exists_lisRange (S := S) l cur
    rw [← hlen]
    have hpile_of : ∀ (t : ℕ) (ht : t < idx.length),
        ∃ (p : ℕ) (hp : p < st.pilesRev.size), idx[t]'ht ∈ st.pilesRev[p]'hp := by
      intro t ht
      exact (hinv.mem_iff (idx[t]'ht)).mp (inRange_iff.mp hrg _ (List.getElem_mem ht))
    have hge : ∀ (t : ℕ) (ht : t < idx.length) (p : ℕ) (hp : p < st.pilesRev.size),
        idx[t]'ht ∈ st.pilesRev[p]'hp → t ≤ p := by
      intro t
      induction t with
      | zero => intro _ _ _ _; exact Nat.zero_le _
      | succ t ih =>
        intro ht p hp hmem
        obtain ⟨q, hq, hqmem⟩ := hpile_of t (by omega)
        have hqt : t ≤ q := ih (by omega) q hq hqmem
        have hpair := (List.pairwise_iff_getElem.mp (isIncSubseq_iff.mp hinc)) t (t + 1)
          (by omega) ht (by omega)
        have hqp : q < p := hinv.pile_lt_of_lt q p hq hp _ _ hqmem hmem hpair.1 hpair.2
        omega
    by_cases hnil : idx.length = 0
    · omega
    · obtain ⟨p, hp, hmem⟩ := hpile_of (idx.length - 1) (by omega)
      have := hge (idx.length - 1) (by omega) p hp hmem
      rw [← hinv.size_piles]
      omega

private theorem patienceLoop_spec {S : Fin n → α} (hS : Function.Injective S)
    {l r cap : ℕ} (hr : r ≤ n) :
    ∀ (cur : ℕ) (_hlc : l ≤ cur) (_hcr : cur ≤ r) (st : PatienceState n),
      PatienceInv S l cur st →
      (cap > 0 → st.tails.size ≤ cap) →
      (cap > 0 → l < cur → lisRange S l (cur - 1) < cap) →
      let out := patienceLoop S r cap hr cur st
      let stop := out.ret.1
      let st' := out.ret.2
      cur ≤ stop ∧ stop ≤ r ∧
        PatienceInv S l stop st' ∧
        (cap > 0 → st'.tails.size ≤ cap ∧ (stop < r → st'.tails.size = cap) ∧
          (l < stop → lisRange S l (stop - 1) < cap)) ∧
        (cap = 0 → stop = r) ∧
        out.time ≤ (stop - cur) * (Nat.log 2 (if cap > 0 then cap else r - l) + 4) := by
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro hlc hcr st hinv hle hprev
    have hnot : ¬ cur < r := by omega
    rw [patienceLoop]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure, Nat.sub_self, Nat.zero_mul]
    exact ⟨le_rfl, hcr, hinv, fun hcap => ⟨hle hcap, fun h => False.elim h, hprev hcap⟩,
      fun _ => by omega, le_rfl⟩
  | succ d ih =>
    intro hlc hcr st hinv hle hprev
    have hlt : cur < r := by omega
    by_cases hstop : cap > 0 ∧ st.tails.size ≥ cap
    · have hloop_eq : patienceLoop S r cap hr cur st = pure (cur, st) := by
        rw [patienceLoop]; simp [hlt, hstop]
      dsimp only
      rw [hloop_eq]
      simp only [TimeM.ret_pure, TimeM.time_pure, Nat.sub_self, Nat.zero_mul]
      refine ⟨le_rfl, hcr, hinv, fun hcap => ⟨hle hcap, fun _ => ?_, hprev hcap⟩,
        fun hc0 => by omega, le_rfl⟩
      have := hle hcap
      omega
    · have hcur_lt_n : cur < n := lt_of_lt_of_le hlt hr
      have hloop_eq : patienceLoop S r cap hr cur st =
          (do let st' ← patienceStep S st ⟨cur, hcur_lt_n⟩
              patienceLoop S r cap hr (cur + 1) st') := by
        rw [patienceLoop]; simp [hlt, hstop]
      dsimp only
      rw [hloop_eq]
      simp only [TimeM.ret_bind, TimeM.time_bind]
      have hstep := patienceInv_step hS hlc hcur_lt_n hinv
      set st1 := (patienceStep S st ⟨cur, hcur_lt_n⟩).ret
      have hst1_le : st1.tails.size ≤ st.tails.size + 1 := hstep.2.1
      have hle1 : cap > 0 → st1.tails.size ≤ cap := by
        intro hcap
        have hlt_cap : st.tails.size < cap := by omega
        omega
      have hprev1 : cap > 0 → l < cur + 1 → lisRange S l (cur + 1 - 1) < cap := by
        intro hcap _
        have hlt_cap : st.tails.size < cap := by omega
        rw [Nat.add_sub_cancel, ← patienceInv_tails_eq_lisRange hinv]
        exact hlt_cap
      have hrec := ih (cur + 1) (by omega) (by omega) (by omega) st1 hstep.1 hle1 hprev1
      obtain ⟨hstop_ge, hstop_le, hinv', hcap', hcap0', htime_rec⟩ := hrec
      have hsize_le : st.tails.size ≤ (if cap > 0 then cap else r - l) := by
        split_ifs with hcap
        · exact hle hcap
        · rw [patienceInv_tails_eq_lisRange hinv]
          exact le_trans (lisRange_le_sub S l cur) (by omega)
      have hlog_le : Nat.log 2 st.tails.size ≤
          Nat.log 2 (if cap > 0 then cap else r - l) :=
        Nat.log_mono_right hsize_le
      have hmul : ((patienceLoop S r cap hr (cur + 1) st1).ret.1 - cur) *
            (Nat.log 2 (if cap > 0 then cap else r - l) + 4) =
          ((patienceLoop S r cap hr (cur + 1) st1).ret.1 - (cur + 1)) *
            (Nat.log 2 (if cap > 0 then cap else r - l) + 4) +
          (Nat.log 2 (if cap > 0 then cap else r - l) + 4) := by
        have h1 : (patienceLoop S r cap hr (cur + 1) st1).ret.1 - cur =
            ((patienceLoop S r cap hr (cur + 1) st1).ret.1 - (cur + 1)) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      refine ⟨by omega, hstop_le, hinv', hcap', hcap0', ?_⟩
      have hst_t := hstep.2.2.2
      omega

private theorem reversePilesAux_spec {β : Type*} (pilesRev : Array (List β)) :
    ∀ (i : ℕ) (_hi : i ≤ pilesRev.size) (acc : Array (List β)),
      acc.toList = (pilesRev.toList.take i).map List.reverse →
      let out := reversePilesAux pilesRev i acc
      out.ret.toList = pilesRev.toList.map List.reverse ∧
        out.time = (pilesRev.toList.drop i).flatten.length + (pilesRev.size - i) := by
  intro i
  induction hrem : pilesRev.size - i generalizing i with
  | zero =>
    intro hi acc hacc
    have hnot : ¬ i < pilesRev.size := by omega
    have hieq : i = pilesRev.size := by omega
    rw [reversePilesAux]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    refine ⟨?_, ?_⟩
    · rw [hacc, hieq, List.take_of_length_le (by simp)]
    · rw [hieq, List.drop_of_length_le (by simp)]; simp
  | succ d ih =>
    intro hi acc hacc
    have hlt : i < pilesRev.size := by omega
    rw [reversePilesAux]
    simp only [hlt, ↓reduceDIte, reverseTimeM, TimeM.ret_bind, TimeM.ret_pure,
      TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have htake : pilesRev.toList.take (i + 1) = pilesRev.toList.take i ++ [pilesRev[i]'hlt] := by
      have h1 := List.take_succ_eq_append_getElem (l := pilesRev.toList) (i := i)
        (by simpa using hlt)
      rwa [Array.getElem_toList] at h1
    have hacc' : (acc.push (pilesRev[i]'hlt).reverse).toList =
        (pilesRev.toList.take (i + 1)).map List.reverse := by
      rw [Array.toList_push, hacc, htake, List.map_append, List.map_singleton]
    have hrec := ih (i + 1) (by omega) (by omega) (acc.push (pilesRev[i]'hlt).reverse) hacc'
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2]
    have hdrop : pilesRev.toList.drop i =
        pilesRev[i]'hlt :: pilesRev.toList.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hlt)]
      simp
    rw [hdrop, List.flatten_cons, List.length_append]
    omega

private theorem reversePilesTimeM_spec {β : Type*} (pilesRev : Array (List β)) :
    let out := reversePilesTimeM pilesRev
    out.ret.toList = pilesRev.toList.map List.reverse ∧
      out.time = pilesRev.toList.flatten.length + pilesRev.size := by
  have h := reversePilesAux_spec pilesRev 0 (Nat.zero_le _) #[] (by simp)
  simpa [reversePilesTimeM] using h

/-- Partition permutation helper: the flattened reversed piles partition `[l, cur)` without
duplicates, so their flattened list is a permutation of `(List.finRange n).filter (l ≤ · < cur)`. -/
private theorem patienceInv_flatten_perm {S : Fin n → α} {l cur : ℕ} {st : PatienceState n}
    (hinv : PatienceInv S l cur st) :
    st.pilesRev.toList.flatten.Perm
      ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < cur)) := by
  have hnodup_each : ∀ (p : ℕ) (hp : p < st.pilesRev.size), (st.pilesRev[p]'hp).Nodup := by
    intro p hp
    have hdec := hinv.piles_dec p hp
    exact List.nodup_reverse.mp hdec.isSubseqIdx.nodup
  have hnodup_flat : st.pilesRev.toList.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l' hl'
      rw [List.mem_iff_getElem] at hl'
      obtain ⟨p, hp, rfl⟩ := hl'
      have hp' : p < st.pilesRev.size := by simpa using hp
      simpa using hnodup_each p hp'
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab x hxa hxb
      have ha' : a < st.pilesRev.size := by simpa using ha
      have hb' : b < st.pilesRev.size := by simpa using hb
      exact hinv.piles_disjoint a b ha' hb' (ne_of_lt hab) x (by simpa using hxa)
        (by simpa using hxb)
  have hnodup_rhs : ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < cur)).Nodup :=
    (List.nodup_finRange n).filter _
  refine (List.perm_ext_iff_of_nodup hnodup_flat hnodup_rhs).mpr fun j => ?_
  simp only [List.mem_flatten, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨pile, hpile, hj⟩
    rw [List.mem_iff_getElem] at hpile
    obtain ⟨p, hp, rfl⟩ := hpile
    have hp' : p < st.pilesRev.size := by simpa using hp
    exact (hinv.mem_iff j).mpr ⟨p, hp', by simpa using hj⟩
  · intro hj
    obtain ⟨p, hp, hmem⟩ := (hinv.mem_iff j).mp hj
    have hmem_p : st.pilesRev[p]'hp ∈ st.pilesRev.toList := by
      have hp' : p < st.pilesRev.toList.length := by simpa using hp
      have := List.getElem_mem hp'
      rwa [Array.getElem_toList] at this
    exact ⟨st.pilesRev[p]'hp, hmem_p, hmem⟩

private theorem filter_finRange_length (l cur n : ℕ) (hlc : l ≤ cur) (hcn : cur ≤ n) :
    ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < cur)).length = cur - l := by
  let p : ℕ → Bool := fun x => decide (l ≤ x ∧ x < cur)
  have hfin : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  have hmap : ((List.finRange n).filter (p ∘ Fin.val)).map Fin.val =
      (List.range n).filter p := by
    rw [← List.filter_map, hfin]
  have hlen_eq : ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < cur)).length =
      ((List.range n).filter p).length := by
    rw [← hmap, List.length_map]; rfl
  rw [hlen_eq]
  have hgen : ∀ m, ((List.range m).filter p).length = min m cur - min m l := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil, p]
      by_cases hm : l ≤ m ∧ m < cur
      · simp only [hm, and_self, decide_true, ↓reduceIte, List.length_singleton]; omega
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
  rw [hgen n]
  omega

/-- Specification of **Algorithm 1**: computes `LIS` on `S[l..stop)` in
$O((\text{stop} - l) \log(\text{cap} + 2))$ time, partitioning `[l, stop)` into decreasing piles
and supporting $O(\text{LIS})$ witness reconstruction. -/
theorem patienceLISCap_spec {S : Fin n → α} (hS : Function.Injective S)
    {l r cap : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    let out := patienceLISCap S l r cap hr
    let res := out.ret
    l ≤ res.stop ∧ res.stop ≤ r ∧
      res.tails.size = lisRange S l res.stop ∧
      res.piles.size = res.tails.size ∧
      (∀ (p : ℕ) (hp : p < res.piles.size),
        IsDecSubseq S (res.piles[p]'hp) ∧ InRange l res.stop (res.piles[p]'hp)) ∧
      res.piles.toList.flatten.Perm
        ((List.finRange n).filter fun j => decide (l ≤ j.val ∧ j.val < res.stop)) ∧
      (cap > 0 → res.tails.size ≤ cap ∧ (res.stop < r → res.tails.size = cap) ∧
        (l < res.stop → lisRange S l (res.stop - 1) < cap)) ∧
      (cap = 0 → res.stop = r) ∧
      out.time ≤ (res.stop - l) * (Nat.log 2 (if cap > 0 then cap else r - l) + 6) ∧
      let recOut := res.reconstructLIS l
      InRange l res.stop recOut.ret ∧
        IsIncSubseq S recOut.ret ∧
        recOut.ret.length = lisRange S l res.stop ∧
        recOut.time ≤ lisRange S l res.stop := by
  have hloop := patienceLoop_spec hS (l := l) (r := r) (cap := cap) hr l le_rfl hlr
    ⟨#[], #[], #[]⟩ (patienceInv_init S l) (fun _ => by simp) (fun _ h => by omega)
  set loopOut := patienceLoop S r cap hr l ⟨#[], #[], #[]⟩
  set stop := loopOut.ret.1
  set st := loopOut.ret.2
  obtain ⟨hl_stop, hstop_r, hinv, hcap_spec, hcap0, htime_loop⟩ := hloop
  have hrev := reversePilesTimeM_spec st.pilesRev
  set revOut := reversePilesTimeM st.pilesRev
  have htails_eq : st.tails.size = lisRange S l stop := patienceInv_tails_eq_lisRange hinv
  have hpiles_list_eq : revOut.ret.toList = st.pilesRev.toList.map List.reverse := hrev.1
  have hrev_sz : revOut.ret.size = st.pilesRev.size := by
    have := congrArg List.length hpiles_list_eq
    simpa using this
  have hpiles_sz : revOut.ret.size = st.tails.size := by rw [hrev_sz, hinv.size_piles]
  have hpiles_eq : ∀ (p : ℕ) (hp : p < revOut.ret.size),
      revOut.ret[p]'hp = (st.pilesRev[p]'(by rw [← hrev_sz]; exact hp)).reverse := by
    intro p hp
    have h1 : revOut.ret.toList[p]'(by simpa using hp) =
        (st.pilesRev.toList.map List.reverse)[p]'(by simp [← hrev_sz, hp]) := by
      simp [hpiles_list_eq]
    simpa using h1
  have hflat_perm_rev : revOut.ret.toList.flatten.Perm st.pilesRev.toList.flatten := by
    rw [hpiles_list_eq]
    induction st.pilesRev.toList with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact (List.reverse_perm hd).append ih
  have hflat_perm := hflat_perm_rev.trans (patienceInv_flatten_perm hinv)
  have hflat_len : st.pilesRev.toList.flatten.length = stop - l := by
    rw [(patienceInv_flatten_perm hinv).length_eq, filter_finRange_length l stop n hl_stop
      (le_trans hstop_r hr)]
  have hsize_le_sub : st.pilesRev.size ≤ stop - l := by
    rw [hinv.size_piles, htails_eq]
    exact lisRange_le_sub S l stop
  have hout_ret : (patienceLISCap S l r cap hr).ret = ⟨stop, st.tails, revOut.ret, st.prev⟩ := by
    simp [patienceLISCap, loopOut, stop, st, revOut]
  have hout_time : (patienceLISCap S l r cap hr).time = loopOut.time + revOut.time := by
    simp [patienceLISCap, loopOut, st, revOut]
  have hrecon :
      let recOut := (PatienceResult.mk stop st.tails revOut.ret st.prev).reconstructLIS l
      InRange l stop recOut.ret ∧
        IsIncSubseq S recOut.ret ∧
        recOut.ret.length = lisRange S l stop ∧
        recOut.time ≤ lisRange S l stop := by
    simp only [PatienceResult.reconstructLIS]
    by_cases hpos : 0 < st.tails.size
    · simp only [hpos, ↓reduceDIte]
      have hsz_eq : st.pilesRev.size = st.tails.size := hinv.size_piles
      have hp : st.tails.size - 1 < st.pilesRev.size := by omega
      have hhead := hinv.piles_head (st.tails.size - 1) hp
      have hmem := List.mem_of_head? hhead
      have htr := traceLISAux_spec hinv (st.tails.size - 1) hp (st.tails[st.tails.size - 1]) []
        hmem (inRange_iff.mpr fun _ h => by simp at h)
        (isIncSubseq_iff.mpr (by simp)) (fun _ h => by simp at h)
      have hsz1 : st.tails.size - 1 + 1 = st.tails.size := by omega
      rw [hsz1] at htr
      refine ⟨htr.1, htr.2.1, ?_, ?_⟩
      · rw [htr.2.2.1]; simp [htails_eq]
      · rw [htr.2.2.2, htails_eq]
    · simp only [hpos, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
      have hz : st.tails.size = 0 := by omega
      exact ⟨inRange_iff.mpr fun _ h => by simp at h, isIncSubseq_iff.mpr (by simp),
        by simp [← htails_eq, hz], Nat.zero_le _⟩
  dsimp only
  rw [hout_ret, hout_time]
  refine ⟨hl_stop, hstop_r, htails_eq, hpiles_sz, ?_, hflat_perm, hcap_spec, hcap0, ?_, hrecon⟩
  · intro p hp
    rw [hpiles_eq p hp]
    have hp' : p < st.pilesRev.size := by rw [← hrev_sz]; exact hp
    refine ⟨hinv.piles_dec p hp', inRange_iff.mpr fun x hx => ?_⟩
    exact inRange_iff.mp (hinv.piles_range p hp') x (List.mem_reverse.mp hx)
  · rw [hrev.2, hflat_len]
    have htime_loop' : loopOut.time ≤
        (stop - l) * (Nat.log 2 (if cap > 0 then cap else r - l) + 4) := htime_loop
    have hmul : (stop - l) * (Nat.log 2 (if cap > 0 then cap else r - l) + 6) =
        (stop - l) * (Nat.log 2 (if cap > 0 then cap else r - l) + 4) + 2 * (stop - l) := by
      have : Nat.log 2 (if cap > 0 then cap else r - l) + 6 =
          (Nat.log 2 (if cap > 0 then cap else r - l) + 4) + 2 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (stop - l) 2]
    change loopOut.time + (stop - l + st.pilesRev.size) ≤
      (stop - l) * (Nat.log 2 (if cap > 0 then cap else r - l) + 6)
    omega

/-- Pile-order property of Algorithm 1 (`main.tex:390-393`): if `u < v` and `S u < S v` both lie
in `[l, res.stop)`, then `u`'s pile index is strictly smaller than `v`'s pile index. -/
theorem patienceLISCap_pile_lt {S : Fin n → α} (hS : Function.Injective S)
    {l r cap : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    let res := (patienceLISCap S l r cap hr).ret
    ∀ (p q : ℕ) (hp : p < res.piles.size) (hq : q < res.piles.size) (u v : Fin n),
      u ∈ res.piles[p]'hp → v ∈ res.piles[q]'hq → u < v → S u < S v → p < q := by
  have hloop := patienceLoop_spec hS (l := l) (r := r) (cap := cap) hr l le_rfl hlr
    ⟨#[], #[], #[]⟩ (patienceInv_init S l) (fun _ => by simp) (fun _ h => by omega)
  set loopOut := patienceLoop S r cap hr l ⟨#[], #[], #[]⟩
  set st := loopOut.ret.2
  have hinv := hloop.2.2.1
  have hrev := (reversePilesTimeM_spec st.pilesRev).1
  have hsz : (reversePilesTimeM st.pilesRev).ret.size = st.pilesRev.size := by
    have := congrArg List.length hrev; simpa using this
  have hout : (patienceLISCap S l r cap hr).ret.piles = (reversePilesTimeM st.pilesRev).ret := by
    simp [patienceLISCap, loopOut, st]
  dsimp only
  rw [hout]
  intro p q hp hq u v hu hv huv hSuv
  have hp' : p < st.pilesRev.size := by omega
  have hq' : q < st.pilesRev.size := by omega
  have hget : ∀ (k : ℕ) (hk : k < (reversePilesTimeM st.pilesRev).ret.size),
      (reversePilesTimeM st.pilesRev).ret[k]'hk = (st.pilesRev[k]'(by omega)).reverse := by
    intro k hk
    have h1 : (reversePilesTimeM st.pilesRev).ret.toList[k]'(by simpa using hk) =
        (st.pilesRev.toList.map List.reverse)[k]'(by simp [← hsz, hk]) := by
      simp [hrev]
    simpa using h1
  rw [hget p hp, List.mem_reverse] at hu
  rw [hget q hq, List.mem_reverse] at hv
  exact hinv.pile_lt_of_lt p q hp' hq' u v hu hv huv hSuv

/-- Convenience wrapper running Algorithm 1 on the full range `[l, r)` without early stop,
computing `lisRange S l r` and an optimal LIS witness in $O((r - l) \log(r - l + 2))$ time. -/
def patienceLISRange (S : Fin n → α) (l r : ℕ) (hr : r ≤ n) : TimeM ℕ (List (Fin n)) := do
  let res ← patienceLISCap S l r 0 hr
  res.reconstructLIS l

theorem patienceLISRange_spec {S : Fin n → α} (hS : Function.Injective S)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    let out := patienceLISRange S l r hr
    InRange l r out.ret ∧
      IsIncSubseq S out.ret ∧
      out.ret.length = lisRange S l r ∧
      out.time ≤ (r - l) * (Nat.log 2 (r - l) + 7) := by
  have hspec := patienceLISCap_spec hS hlr hr (cap := 0)
  set capOut := patienceLISCap S l r 0 hr
  set res := capOut.ret
  have hstop : res.stop = r := hspec.2.2.2.2.2.2.2.1 rfl
  have hrec := hspec.2.2.2.2.2.2.2.2.2
  have htime_cap : capOut.time ≤ (r - l) * (Nat.log 2 (r - l) + 6) := by
    have ht := hspec.2.2.2.2.2.2.2.2.1
    simpa [capOut, res, hstop] using ht
  rw [hstop] at hrec
  have hlis_le : lisRange S l r ≤ r - l := lisRange_le_sub S l r
  refine ⟨by simpa [patienceLISRange] using hrec.1, by simpa [patienceLISRange] using hrec.2.1,
    by simpa [patienceLISRange] using hrec.2.2.1, ?_⟩
  simp only [patienceLISRange, TimeM.time_bind]
  change capOut.time + (res.reconstructLIS l).time ≤ (r - l) * (Nat.log 2 (r - l) + 7)
  have hmul : (r - l) * (Nat.log 2 (r - l) + 7) =
      (r - l) * (Nat.log 2 (r - l) + 6) + (r - l) := by
    have : Nat.log 2 (r - l) + 7 = (Nat.log 2 (r - l) + 6) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  have ht2 : (res.reconstructLIS l).time ≤ lisRange S l r := hrec.2.2.2
  omega

end PatienceSorting

end Papers.arxiv_1810_07422
