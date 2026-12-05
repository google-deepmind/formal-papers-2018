module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.LCSAlgorithm

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 6: All-Pairs Suffix/Prefix Overlaps with $k$-Errors (`thm:ove`)

This module formalizes Section 6 (`main.tex:479-488`):

- `splitByLengths` and `splitOffset`: partitioning a uniform length-`n` random string into a
  collection of strings of specified positive lengths summing to `n`.
- `solveOverlapsHamming` and `solveOverlapsEdit`: concrete $y$-fast trie algorithms inserting
  only the prefixes of the strings in `S` (`main.tex:483`) and querying all suffix starting
  positions with per-string size-`1` exclusion redirection tables.
- `solveOverlapsHamming_spec` and `solveOverlapsEdit_spec`: deterministic exactness for every
  input collection `S` and every hash seed `seed`.
- `prob_lcpEdit_disjoint_segments_ge_le` and `expected_longOverlapTriples_edit_decay`:
  disjoint-segment independent tail probability and `O(n^{-d})` expected decay of long overlap
  triples across all pairs of distinct strings.
- `theorem_ove_edit` and `theorem_ove_hamming`: Theorem `thm:ove` (`main.tex:485-487`), computing
  the maximal longest suffix/prefix overlap of every string against all other strings within
  distance `k` in `O(n * (c^k / k!) * log^k n * log log n)` average-case time and `O(n)` extra
  space.
-/

public section

namespace Papers.arxiv_1801_04425

section StringPartition

/-- Partition a list `w` into consecutive slices of lengths given by `lens`. -/
@[expose] def splitByLengths {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | l :: ls, w => w.take l :: splitByLengths ls (w.drop l)

/-- Starting offset of the `a`-th string in `splitByLengths lens w`. -/
@[expose] def splitOffset (lens : List ℕ) (a : ℕ) : ℕ :=
  (lens.take a).sum

/-- Number of strings produced by `splitByLengths` equals `lens.length`. -/
theorem splitByLengths_length {α : Type*} (lens : List ℕ) (w : List α) :
    (splitByLengths lens w).length = lens.length := by
  induction lens generalizing w with
  | nil => rfl
  | cons l ls ih => simp [splitByLengths, ih]

/-- The `a`-th string of `splitByLengths lens w` is `(w.drop (splitOffset lens a)).take (lens[a])`.
-/
theorem splitByLengths_getD {α : Type*} (lens : List ℕ) (w : List α) (a : ℕ) :
    (splitByLengths lens w).getD a [] =
      (w.drop (splitOffset lens a)).take (lens.getD a 0) := by
  induction lens generalizing w a with
  | nil => simp [splitByLengths, splitOffset]
  | cons l ls ih =>
    cases a with
    | zero => simp [splitByLengths, splitOffset]
    | succ a =>
      have h1 : (splitByLengths (l :: ls) w).getD (a + 1) [] =
          (splitByLengths ls (w.drop l)).getD a [] := by simp [splitByLengths]
      have h2 : (l :: ls).getD (a + 1) 0 = ls.getD a 0 := by simp
      have h3 : splitOffset (l :: ls) (a + 1) = l + splitOffset ls a := by
        simp [splitOffset]
      rw [h1, h2, h3, ih (w.drop l) a, List.drop_drop, Nat.add_comm]

/-- When `lens.sum ≤ w.length`, the string lengths of `splitByLengths lens w` are exactly `lens`. -/
theorem splitByLengths_map_length {α : Type*} (lens : List ℕ) (w : List α)
    (hsum : lens.sum ≤ w.length) :
    (splitByLengths lens w).map List.length = lens := by
  induction lens generalizing w with
  | nil => rfl
  | cons l ls ih =>
    simp only [splitByLengths, List.map_cons, List.sum_cons] at hsum ⊢
    congr 1
    · rw [List.length_take, Nat.min_eq_left (by omega)]
    · exact ih (w.drop l) (by rw [List.length_drop]; omega)

/-- For `a < lens.length`, `splitOffset lens a + lens.getD a 0 ≤ lens.sum`. -/
theorem splitOffset_add_le_sum {lens : List ℕ} {a : ℕ} (ha : a < lens.length) :
    splitOffset lens a + lens.getD a 0 ≤ lens.sum := by
  induction lens generalizing a with
  | nil => simp at ha
  | cons l ls ih =>
    cases a with
    | zero => simp [splitOffset]
    | succ a =>
      have h := ih (a := a) (by simp at ha; omega)
      simp only [splitOffset, List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at h ⊢
      omega

private theorem splitOffset_le_of_lt {lens : List ℕ} {a b : ℕ}
    (hb : b < lens.length) (hab : a < b) :
    splitOffset lens a + lens.getD a 0 ≤ splitOffset lens b := by
  induction lens generalizing a b with
  | nil => simp at hb
  | cons l ls ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => simp [splitOffset]
      | succ a =>
        have h := ih (a := a) (b := b) (by simp at hb; omega) (by omega)
        simp only [splitOffset, List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at h ⊢
        omega

/-- Distinct strings `a ≠ b` occupy disjoint intervals in `[0, lens.sum)`. -/
theorem splitOffset_disjoint {lens : List ℕ} {a b : ℕ}
    (ha : a < lens.length) (hb : b < lens.length) (hab : a ≠ b) :
    splitOffset lens a + lens.getD a 0 ≤ splitOffset lens b ∨
      splitOffset lens b + lens.getD b 0 ≤ splitOffset lens a := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact Or.inl (splitOffset_le_of_lt hb h)
  · exact Or.inr (splitOffset_le_of_lt ha h)

/-- If every length in `lens` is at least `1`, then `lens.length ≤ lens.sum`. -/
theorem length_le_sum_of_pos {lens : List ℕ} (hpos : ∀ l ∈ lens, 1 ≤ l) :
    lens.length ≤ lens.sum := by
  induction lens with
  | nil => simp
  | cons l ls ih =>
    have hl : 1 ≤ l := hpos l List.mem_cons_self
    have hls := ih fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Sum of `lens.getD a 0` over `a < lens.length` equals `lens.sum`. -/
theorem list_sum_range_getD (lens : List ℕ) :
    ((List.range lens.length).map fun a => lens.getD a 0).sum = lens.sum := by
  induction lens with
  | nil => simp
  | cons l ls ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero, List.sum_cons, Function.comp_def, List.getD_cons_succ]
    rw [ih]

private theorem finset_sum_range_getD (lens : List ℕ) :
    ∑ a ∈ Finset.range lens.length, lens.getD a 0 = lens.sum := by
  have h1 : ∑ a ∈ Finset.range lens.length, lens.getD a 0 =
      ((List.range lens.length).map fun a => lens.getD a 0).sum := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1; ext a; simp
  rw [h1, list_sum_range_getD]

end StringPartition

section OverlapAlgorithms

/-- Result of running an all-pairs suffix/prefix overlap algorithm (`thm:ove`, `main.tex:485-487`).
-/
structure OverlapsRunResult where
  /-- Maximal suffix/prefix overlap length of each string `s_a` against all `s_b` (`b ≠ a`). -/
  overlapsArr : List ℕ
  /-- Total elementary operation steps executed on this input and hash seed. -/
  steps : ℕ
  /-- Peak extra working space in machine words. -/
  extraSpace : ℕ

private theorem foldl_max_steps_spec {α : Type*} (val : α → ℕ) (cost : α → ℕ) :
    ∀ (ls : List α) (init : ℕ × ℕ),
      let out := ls.foldl (fun acc a => (max acc.1 (val a), acc.2 + cost a)) init
      (∀ B, init.1 ≤ B → (∀ a ∈ ls, val a ≤ B) → out.1 ≤ B) ∧
      (∀ a ∈ ls, val a ≤ out.1) ∧
      out.2 = init.2 + (ls.map cost).sum := by
  intro ls
  induction ls with
  | nil => intro init; exact ⟨fun _ h _ => h, fun _ h => by simp at h, by simp⟩
  | cons a as ih =>
    intro init
    have hih := ih (max init.1 (val a), init.2 + cost a)
    refine ⟨fun B hB hall => hih.1 B (max_le hB (hall a List.mem_cons_self))
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)), ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hle : ∀ (rs : List α) (st : ℕ × ℕ), st.1 ≤
            (rs.foldl (fun acc b => (max acc.1 (val b), acc.2 + cost b)) st).1 := by
          intro rs; induction rs with
          | nil => intro _; exact le_rfl
          | cons b bs ihb =>
            intro st
            simp only [List.foldl_cons]
            exact (le_max_left st.1 (val b)).trans (ihb (max st.1 (val b), st.2 + cost b))
        simp only [List.foldl_cons]
        exact (le_max_right init.1 (val x)).trans (hle as (max init.1 (val x), init.2 + cost x))
      · exact hih.2.1 x hx'
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hih.2.2]; omega

private theorem finset_filter_sup_eq_sup_ite {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] (f : α → ℕ) :
    (s.filter P).sup f = s.sup fun a => if P a then f a else 0 := by
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have ⟨has, hPa⟩ := Finset.mem_filter.mp ha
    have hle := Finset.le_sup (f := fun a => if P a then f a else 0) has
    simpa [hPa] using hle
  · refine Finset.sup_le fun a ha => ?_
    split_ifs with hPa
    · exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨ha, hPa⟩)
    · exact Nat.zero_le _

/-- Fallback Hamming verification checking whether suffix `S[a][p..]` has a `k`-Hamming overlap
against some prefix `S[b][0..]` (`b ≠ a`). -/
def fallbackOverlapHammingPos {σ : ℕ} (k : ℕ) (S : List (List (Fin σ))) (a p : ℕ) : ℕ × ℕ :=
  let sa := S.getD a []
  let L := sa.length - p
  let hit := (List.range S.length).any fun b =>
    decide (b ≠ a ∧ L ≤ lcpHamming k (sa.drop p) (S.getD b []))
  let totalLen := (S.map List.length).sum
  (if hit then L else 0, S.length * (totalLen + 1) + 1)

/-- Per-position Hamming overlap query for suffix `S[a][p..]` against the $y$-fast trie of string
prefixes `S` with exclusion table `redir` excluding `a`. -/
def queryOverlapHammingPos (σ k lam : ℕ) (S : List (List (Fin σ)))
    (sorted : Array (ℕ × ℕ)) (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * lam))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) (redir : RedirectTable) (a p : ℕ) :
    ℕ × ℕ :=
  let sa := S.getD a []
  let L := sa.length - p
  let ball := hammingBall k ((sa.drop p).take lam)
  let fast := ball.foldl
    (fun acc z =>
      let qres := queryBestOutside σ lam sorted trie seed redir z
      (max acc.1 (qres.1.map Prod.fst |>.getD 0), acc.2 + qres.2))
    (0, 0)
  if L ≤ lam then
    (if fast.1 ≥ L then L else 0, fast.2)
  else if fast.1 ≥ lam then
    let fb := fallbackOverlapHammingPos k S a p
    (fb.1, fast.2 + fb.2)
  else
    (0, fast.2)

/-- Per-string Hamming overlap query for string `a < |S|`: builds a size-`1` redirection table
excluding `rankOf[a]` and queries all suffix positions `p < |S[a]|`. -/
@[expose] def queryOverlapHammingStr (σ k lam : ℕ) (S : List (List (Fin σ)))
    (sorted : Array (ℕ × ℕ)) (rankOf : Array ℕ)
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * lam))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) (a : ℕ) : ℕ × ℕ :=
  let sa := S.getD a []
  let excl : Finset ℕ := {rankOf.getD a 0}
  let redir := buildRedirectTable S.length excl
  let perP := (List.range sa.length).map fun p =>
    queryOverlapHammingPos σ k lam S sorted trie seed redir a p
  (listMax (perP.map Prod.fst), redir.buildSteps + (perP.map Prod.snd).sum + sa.length + 1)

/-- Step-count projection of `queryOverlapHammingStr`. -/
theorem queryOverlapHammingStr_snd_eq (σ k lam : ℕ) (S : List (List (Fin σ)))
    (sorted : Array (ℕ × ℕ)) (rankOf : Array ℕ)
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * lam))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) (a : ℕ) :
    (queryOverlapHammingStr σ k lam S sorted rankOf trie seed a).2 =
      (buildRedirectTable S.length {rankOf.getD a 0}).buildSteps +
        ((List.range (S.getD a []).length).map fun p =>
          (queryOverlapHammingPos σ k lam S sorted trie seed
            (buildRedirectTable S.length {rankOf.getD a 0}) a p).2).sum +
        (S.getD a []).length + 1 := by
  dsimp only [queryOverlapHammingStr]; rw [List.map_map]; rfl

/-- Concrete Hamming algorithm for Theorem `thm:ove` (`main.tex:483-487`): indexes only the prefixes
of the strings in `S` in the $y$-fast trie and queries all suffix starting positions. -/
@[expose] def solveOverlapsHamming (σ k lam : ℕ) (S : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) : OverlapsRunResult :=
  let m := S.length
  let W := Nat.clog 2 (σ + 1) * lam
  let sorted := buildSortedPacked σ lam S
  let rankOf := buildRankOf m sorted
  let trie := buildYFastTrie W sorted seed
  let base := max m 2
  let buildSteps := radixSortSteps base (radixPasses m W) m + (2 * m + 1) + trie.buildSteps
  let perStr := (List.range m).map fun a =>
    queryOverlapHammingStr σ k lam S sorted rankOf trie seed a
  let extraSpace := max (radixSortSpace base m) (trie.wordSpace + 2 * m + 12)
  ⟨perStr.map Prod.fst, buildSteps + (perStr.map Prod.snd).sum, extraSpace⟩

/-- Extra working space projection of `solveOverlapsHamming`. -/
theorem solveOverlapsHamming_extraSpace_eq (σ k lam : ℕ) (S : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let sorted := buildSortedPacked σ lam S
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
    (solveOverlapsHamming σ k lam S seed).extraSpace =
      max (radixSortSpace (max S.length 2) S.length) (trie.wordSpace + 2 * S.length + 12) :=
  rfl

/-- Total step-count projection of `solveOverlapsHamming`. -/
theorem solveOverlapsHamming_steps_eq (σ k lam : ℕ) (S : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let W := Nat.clog 2 (σ + 1) * lam
    let sorted := buildSortedPacked σ lam S
    let rankOf := buildRankOf S.length sorted
    let trie := buildYFastTrie W sorted seed
    (solveOverlapsHamming σ k lam S seed).steps =
      radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
        (2 * S.length + 1) + trie.buildSteps +
        ((List.range S.length).map fun a =>
          (queryOverlapHammingStr σ k lam S sorted rankOf trie seed a).2).sum := by
  dsimp only [solveOverlapsHamming]; rw [List.map_map]; rfl

/-- Fallback Landau–Vishkin edit verification checking whether suffix `S[a][p..]` has a `k`-edit
overlap against some prefix `S[b][0..]` (`b ≠ a`). -/
def fallbackOverlapEditPos {σ : ℕ} (k : ℕ) (S : List (List (Fin σ))) (a p : ℕ) : ℕ × ℕ :=
  let sa := S.getD a []
  let L := sa.length - p
  let hit := (List.range S.length).any fun b =>
    decide (b ≠ a ∧ L ≤ landauVishkinLcpEdit k (sa.drop p) (S.getD b []))
  let totalLen := (S.map List.length).sum
  (if hit then L else 0, S.length * (landauVishkinLceQueries k * (totalLen + 1)) + 1)

/-- Per-position Edit overlap query for suffix `S[a][p..]` against the $y$-fast trie of string
prefixes `S` with exclusion table `redir` excluding `a`. -/
def queryOverlapEditPos (σ k lam : ℕ) (S : List (List (Fin σ)))
    (sorted : Array (ℕ × ℕ)) (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) (redir : RedirectTable) (a p : ℕ) :
    ℕ × ℕ :=
  let sa := S.getD a []
  let L := sa.length - p
  let ball := editBall k ((sa.drop p).take lam)
  let fast := ball.foldl
    (fun acc nb =>
      let qres := queryBestOutside σ (lam + k) sorted trie seed redir nb.word
      let v := match qres.1 with | some q => q.1 + nb.del - nb.ins | none => 0
      (max acc.1 v, acc.2 + qres.2))
    (0, 0)
  if L ≤ lam then
    (if fast.1 ≥ L then L else 0, fast.2)
  else if fast.1 ≥ lam then
    let fb := fallbackOverlapEditPos k S a p
    (fb.1, fast.2 + fb.2)
  else
    (0, fast.2)

/-- Per-string Edit overlap query for string `a < |S|`: builds a size-`1` redirection table
excluding `rankOf[a]` and queries all suffix positions `p < |S[a]|`. -/
@[expose] def queryOverlapEditStr (σ k lam : ℕ) (S : List (List (Fin σ)))
    (sorted : Array (ℕ × ℕ)) (rankOf : Array ℕ)
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) (a : ℕ) : ℕ × ℕ :=
  let sa := S.getD a []
  let excl : Finset ℕ := {rankOf.getD a 0}
  let redir := buildRedirectTable S.length excl
  let perP := (List.range sa.length).map fun p =>
    queryOverlapEditPos σ k lam S sorted trie seed redir a p
  (listMax (perP.map Prod.fst), redir.buildSteps + (perP.map Prod.snd).sum + sa.length + 1)

/-- Step-count projection of `queryOverlapEditStr`. -/
theorem queryOverlapEditStr_snd_eq (σ k lam : ℕ) (S : List (List (Fin σ)))
    (sorted : Array (ℕ × ℕ)) (rankOf : Array ℕ)
    (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) (a : ℕ) :
    (queryOverlapEditStr σ k lam S sorted rankOf trie seed a).2 =
      (buildRedirectTable S.length {rankOf.getD a 0}).buildSteps +
        ((List.range (S.getD a []).length).map fun p =>
          (queryOverlapEditPos σ k lam S sorted trie seed
            (buildRedirectTable S.length {rankOf.getD a 0}) a p).2).sum +
        (S.getD a []).length + 1 := by
  dsimp only [queryOverlapEditStr]; rw [List.map_map]; rfl

/-- Concrete Edit-distance algorithm for Theorem `thm:ove` (`main.tex:483-487`): indexes only the
prefixes of the strings in `S` in the $y$-fast trie and queries all suffix starting positions. -/
@[expose] def solveOverlapsEdit (σ k lam : ℕ) (S : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) : OverlapsRunResult :=
  let m := S.length
  let lam' := lam + k
  let W := Nat.clog 2 (σ + 1) * lam'
  let sorted := buildSortedPacked σ lam' S
  let rankOf := buildRankOf m sorted
  let trie := buildYFastTrie W sorted seed
  let base := max m 2
  let buildSteps := radixSortSteps base (radixPasses m W) m + (2 * m + 1) + trie.buildSteps
  let perStr := (List.range m).map fun a =>
    queryOverlapEditStr σ k lam S sorted rankOf trie seed a
  let extraSpace := max (radixSortSpace base m)
    (trie.wordSpace + 2 * m + landauVishkinSpace k + 12)
  ⟨perStr.map Prod.fst, buildSteps + (perStr.map Prod.snd).sum, extraSpace⟩

/-- Extra working space projection of `solveOverlapsEdit`. -/
theorem solveOverlapsEdit_extraSpace_eq (σ k lam : ℕ) (S : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let sorted := buildSortedPacked σ (lam + k) S
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)) sorted seed
    (solveOverlapsEdit σ k lam S seed).extraSpace =
      max (radixSortSpace (max S.length 2) S.length)
        (trie.wordSpace + 2 * S.length + landauVishkinSpace k + 12) :=
  rfl

/-- Total step-count projection of `solveOverlapsEdit`. -/
theorem solveOverlapsEdit_steps_eq (σ k lam : ℕ) (S : List (List (Fin σ)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let lam' := lam + k
    let W := Nat.clog 2 (σ + 1) * lam'
    let sorted := buildSortedPacked σ lam' S
    let rankOf := buildRankOf S.length sorted
    let trie := buildYFastTrie W sorted seed
    (solveOverlapsEdit σ k lam S seed).steps =
      radixSortSteps (max S.length 2) (radixPasses S.length W) S.length +
        (2 * S.length + 1) + trie.buildSteps +
        ((List.range S.length).map fun a =>
          (queryOverlapEditStr σ k lam S sorted rankOf trie seed a).2).sum := by
  dsimp only [solveOverlapsEdit]; rw [List.map_map]; rfl

private theorem overlapHamming_cond_iff {σ : ℕ} (k : ℕ) (S : List (List (Fin σ))) {a p : ℕ}
    (_hp : p ≤ (S.getD a []).length) :
    ((List.range S.length).any fun b =>
      decide (b ≠ a ∧
        let L := (S.getD a []).length - p
        L ≤ (S.getD b []).length ∧
          hammingPrefixCount ((S.getD a []).drop p) ((S.getD b []).take L) ≤ k)) = true ↔
      ∃ b < S.length, b ≠ a ∧
        (S.getD a []).length - p ≤ lcpHamming k ((S.getD a []).drop p) (S.getD b []) := by
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [le_lcpHamming_iff]
  have hlen : ((S.getD a []).drop p).length = (S.getD a []).length - p := List.length_drop
  have htk : ((S.getD a []).drop p).take ((S.getD a []).length - p) = (S.getD a []).drop p := by
    rw [← hlen, List.take_length]
  rw [hlen, htk]
  exact ⟨fun h => ⟨le_rfl, h⟩, fun h => h.2⟩

private theorem overlapEdit_cond_iff {σ : ℕ} (k : ℕ) (S : List (List (Fin σ))) {a p : ℕ}
    (_hp : p ≤ (S.getD a []).length) :
    ((List.range S.length).any fun b =>
      decide (b ≠ a) &&
        hasEditPrefixMatch k ((S.getD a []).drop p) (S.getD b []) ((S.getD a []).length - p)) =
        true ↔
      ∃ b < S.length, b ≠ a ∧
        (S.getD a []).length - p ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []) := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [hasEditPrefixMatch_eq_true_iff, le_lcpEdit_iff]
  have hlen : ((S.getD a []).drop p).length = (S.getD a []).length - p := List.length_drop
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem rankOf_singleton_iff {σ lam' : ℕ} (S : List (List (Fin σ))) {a : ℕ}
    (ha : a < S.length) :
    let sorted := buildSortedPacked σ lam' S
    let rankOf := buildRankOf S.length sorted
    ∀ b (hb : b < S.length),
      rankOf[b]'(by rw [buildRankOf_size]; exact hb) ∉ ({rankOf.getD a 0} : Finset ℕ) ↔ b ≠ a := by
  dsimp only
  let sorted := buildSortedPacked σ lam' S
  let rankOf := buildRankOf S.length sorted
  have hbij := buildRankOf_bijective σ lam' S
  have hgeta : rankOf.getD a 0 = rankOf[a]'(by rw [buildRankOf_size]; exact ha) := by
    have hsz : a < rankOf.size := by rw [buildRankOf_size]; exact ha
    simp [Array.getD, hsz]
  intro b hb
  rw [Finset.mem_singleton, hgeta]
  constructor
  · intro hne heq; subst heq; exact hne rfl
  · intro hne heq
    obtain ⟨ra, hra, hsa, hqa⟩ := hbij.2 a ha
    obtain ⟨rb, hrb, hsb, hqb⟩ := hbij.2 b hb
    dsimp only [rankOf, sorted] at heq
    have hrr : rb = ra := by omega
    subst hrr
    exact hne (hsb.symm.trans hsa)

/-- Per-position correctness and step bound for `queryOverlapHammingPos`. -/
theorem queryOverlapHammingPos_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (S : List (List (Fin σ))) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1)))
    {a p : ℕ} (ha : a < S.length) (hp : p < (S.getD a []).length) :
    let sorted := buildSortedPacked σ lam S
    let rankOf := buildRankOf S.length sorted
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
    let excl : Finset ℕ := {rankOf.getD a 0}
    let redir := buildRedirectTable S.length excl
    let sa := S.getD a []
    let L := sa.length - p
    let res := queryOverlapHammingPos σ k lam S sorted trie seed redir a p
    let hasHit : Prop := ∃ b < S.length, b ≠ a ∧ L ≤ lcpHamming k (sa.drop p) (S.getD b [])
    let hasLong : Prop := ∃ b < S.length, b ≠ a ∧ lam ≤ lcpHamming k (sa.drop p) (S.getD b [])
    res.1 = (if hasHit then L else 0) ∧
      res.2 ≤ ((hammingBall k ((sa.drop p).take lam)).map fun z =>
          (queryBestOutside σ lam sorted trie seed redir z).2).sum +
        if hasLong then S.length * ((S.map List.length).sum + 1) + 1 else 0 := by
  dsimp only
  let sorted := buildSortedPacked σ lam S
  let rankOf := buildRankOf S.length sorted
  let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
  let excl : Finset ℕ := {rankOf.getD a 0}
  let redir := buildRedirectTable S.length excl
  let sa := S.getD a []
  let L := sa.length - p
  have hL_pos : 1 ≤ L := by dsimp only [L, sa]; omega
  have hrank_ne := rankOf_singleton_iff (lam' := lam) S ha
  set ball := hammingBall k ((sa.drop p).take lam)
  let val (z : List (Fin σ)) : ℕ :=
    ((queryBestOutside σ lam sorted trie seed redir z).1.map Prod.fst).getD 0
  let cost (z : List (Fin σ)) : ℕ :=
    (queryBestOutside σ lam sorted trie seed redir z).2
  have hfold := foldl_max_steps_spec val cost ball (0, 0)
  let bestAll : ℕ := ((Finset.range S.length).erase a).sup fun b =>
    lcpHamming k (sa.drop p) (S.getD b [])
  set fast := ball.foldl (fun acc z => (max acc.1 (val z), acc.2 + cost z)) (0, 0)
  have hfast_le : fast.1 ≤ bestAll := by
    refine hfold.1 bestAll (Nat.zero_le _) fun z hz => ?_
    dsimp only [val]
    cases hq : (queryBestOutside σ lam sorted trie seed redir z).1 with
    | none => simp
    | some q =>
      simp only [Option.map_some, Option.getD_some]
      have hqsp := queryBestOutside_spec hσ hlam S seed excl z
      obtain ⟨hb_lt, hb_excl, hq_eq⟩ := hqsp.1 q.1 q.2 hq
      have hb_ne : q.2 ≠ a := (hrank_ne q.2 hb_lt).mp hb_excl
      have hzm := (mem_hammingBall_iff k ((sa.drop p).take lam) z).mp hz
      have hq_le : q.1 ≤ lcpHamming k (sa.drop p) (S.getD q.2 []) := by
        rw [hq_eq]
        set m := min (List.lcpLen z (S.getD q.2 [])) lam
        have hm_lcp : m ≤ List.lcpLen z (S.getD q.2 []) := min_le_left _ _
        have hm_lam : m ≤ lam := min_le_right _ _
        have hzw := List.le_lcpLen_iff.mp hm_lcp
        rw [le_lcpHamming_iff]
        have hm_sa : m ≤ (sa.drop p).length := by
          have : m ≤ ((sa.drop p).take lam).length := by omega
          simp only [List.length_take] at this; omega
        refine ⟨hm_sa, hzw.2.1, ?_⟩
        rw [← hzw.2.2]
        have htk : (sa.drop p).take m = ((sa.drop p).take lam).take m := by
          rw [List.take_take, Nat.min_eq_left hm_lam]
        rw [htk]
        exact (hammingPrefixCount_take_le _ _ m).trans hzm.2
      exact hq_le.trans (Finset.le_sup (f := fun b => lcpHamming k (sa.drop p) (S.getD b []))
        (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_range.mpr hb_lt⟩))
  have hfast_ge : min bestAll lam ≤ fast.1 := by
    by_cases hne : ((Finset.range S.length).erase a).Nonempty
    · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup _ hne
        (fun b => lcpHamming k (sa.drop p) (S.getD b []))
      have hb_ne : b ≠ a := (Finset.mem_erase.mp hb).1
      have hb_lt : b < S.length := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
      set m := min bestAll lam
      have hm_le : m ≤ lcpHamming k (sa.drop p) (S.getD b []) := by
        have hsup : bestAll = lcpHamming k (sa.drop p) (S.getD b []) := hbeq
        exact (min_le_left _ _).trans (le_of_eq hsup)
      have hm_lam : m ≤ lam := min_le_right _ _
      have hlcp := le_lcpHamming_iff.mp hm_le
      set u₀ := (sa.drop p).take lam
      set z := (S.getD b []).take m ++ u₀.drop m
      have hz_len : z.length = u₀.length := by
        simp only [z, u₀, List.length_append, List.length_take, List.length_drop]
        have := hlcp.1; have := hlcp.2.1; simp only [List.length_drop] at *; omega
      have hz_ham : hammingPrefixCount u₀ z ≤ k := by
        have hu_split : u₀ = u₀.take m ++ u₀.drop m := (List.take_append_drop m u₀).symm
        have hlen_eq : (u₀.take m).length = ((S.getD b []).take m).length := by
          simp only [u₀, List.length_take]; have := hlcp.1; have := hlcp.2.1; omega
        rw [hu_split]; dsimp only [z]
        rw [hammingPrefixCount_append_of_length_eq hlen_eq, hammingPrefixCount_self, Nat.add_zero]
        have hu_tk : u₀.take m = (sa.drop p).take m := by
          simp only [u₀, List.take_take, Nat.min_eq_left hm_lam]
        rw [hu_tk]; exact hlcp.2.2
      have hz_mem : z ∈ ball := (mem_hammingBall_iff k u₀ z).mpr ⟨hz_len, hz_ham⟩
      have hqsp := queryBestOutside_spec hσ hlam S seed excl z
      obtain ⟨q, bestB, hqeq, hqle⟩ := hqsp.2 b hb_lt ((hrank_ne b hb_lt).mpr hb_ne)
      have hm_lcpz : m ≤ List.lcpLen z (S.getD b []) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp only [z, List.length_append, List.length_take]; have := hlcp.2.1; omega,
          hlcp.2.1, ?_⟩
        dsimp only [z]
        rw [List.take_append_of_le_length
          (by simp only [List.length_take]; have := hlcp.2.1; omega),
          List.take_take, Nat.min_self]
      have hm_q : m ≤ q := (le_min hm_lcpz hm_lam).trans hqle
      have hval_z : val z = q := by dsimp only [val, redir]; rw [hqeq]; rfl
      exact hm_q.trans (hval_z ▸ hfold.2.1 z hz_mem)
    · have hemp : (Finset.range S.length).erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have h0 : bestAll = 0 := by simp [bestAll, hemp]
      simp [h0]
  have hbest_ge_iff : ∀ t, 1 ≤ t →
      (t ≤ bestAll ↔ ∃ b < S.length, b ≠ a ∧ t ≤ lcpHamming k (sa.drop p) (S.getD b [])) := by
    intro t ht
    constructor
    · intro hle
      by_cases hne : ((Finset.range S.length).erase a).Nonempty
      · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup _ hne
          (fun b => lcpHamming k (sa.drop p) (S.getD b []))
        exact ⟨b, Finset.mem_range.mp (Finset.mem_erase.mp hb).2,
          (Finset.mem_erase.mp hb).1, by rwa [← hbeq]⟩
      · have hemp : (Finset.range S.length).erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have h0 : bestAll = 0 := by simp [bestAll, hemp]
        omega
    · rintro ⟨b, hb_lt, hb_ne, hle⟩
      exact hle.trans (Finset.le_sup (f := fun b => lcpHamming k (sa.drop p) (S.getD b []))
        (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_range.mpr hb_lt⟩))
  have hq_eq : queryOverlapHammingPos σ k lam S sorted trie seed redir a p =
      if L ≤ lam then (if fast.1 ≥ L then L else 0, fast.2)
      else if fast.1 ≥ lam then
        let fb := fallbackOverlapHammingPos k S a p
        (fb.1, fast.2 + fb.2)
      else (0, fast.2) := rfl
  rw [hq_eq]
  by_cases hL_le : L ≤ lam
  · simp only [hL_le, ↓reduceIte]
    have hiff : fast.1 ≥ L ↔
        ∃ b < S.length, b ≠ a ∧ L ≤ lcpHamming k (sa.drop p) (S.getD b []) := by
      rw [← hbest_ge_iff L hL_pos]; omega
    constructor
    · dsimp only [L, sa] at hiff ⊢
      by_cases h : fast.1 ≥ (S.getD a []).length - p
      · simp only [h, hiff.mp h, ↓reduceIte]
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    · rw [hfold.2.2, Nat.zero_add]
      dsimp only [ball, cost, sa]
      exact Nat.le_add_right _ _
  · simp only [hL_le, ↓reduceIte]
    by_cases hbig : fast.1 ≥ lam
    · have hlong : ∃ b < S.length, b ≠ a ∧ lam ≤ lcpHamming k (sa.drop p) (S.getD b []) :=
        (hbest_ge_iff lam hlam).mp (by omega)
      dsimp only [sa] at hlong
      simp only [hbig, hlong, ↓reduceIte]
      constructor
      · simp only [fallbackOverlapHammingPos, List.any_eq_true, List.mem_range, decide_eq_true_eq]
      · have hfb : (fallbackOverlapHammingPos k S a p).2 =
            S.length * ((S.map List.length).sum + 1) + 1 := rfl
        rw [hfb, hfold.2.2, Nat.zero_add]
    · have hno : ¬ ∃ b < S.length, b ≠ a ∧ L ≤ lcpHamming k (sa.drop p) (S.getD b []) := by
        rw [← hbest_ge_iff L hL_pos]; omega
      dsimp only [L, sa] at hno
      simp only [hbig, hno, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      rw [hfold.2.2, Nat.zero_add]
      dsimp only [ball, cost, sa]
      exact Nat.le_add_right _ _

/-- Per-position correctness and step bound for `queryOverlapEditPos`. -/
theorem queryOverlapEditPos_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (S : List (List (Fin σ))) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1)))
    {a p : ℕ} (ha : a < S.length) (hp : p < (S.getD a []).length) :
    let lam' := lam + k
    let sorted := buildSortedPacked σ lam' S
    let rankOf := buildRankOf S.length sorted
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
    let excl : Finset ℕ := {rankOf.getD a 0}
    let redir := buildRedirectTable S.length excl
    let sa := S.getD a []
    let L := sa.length - p
    let res := queryOverlapEditPos σ k lam S sorted trie seed redir a p
    let hasHit : Prop := ∃ b < S.length, b ≠ a ∧ L ≤ lcpEdit k (sa.drop p) (S.getD b [])
    let hasLong : Prop := ∃ b < S.length, b ≠ a ∧ lam ≤ lcpEdit k (sa.drop p) (S.getD b [])
    res.1 = (if hasHit then L else 0) ∧
      res.2 ≤ ((editBall k ((sa.drop p).take lam)).map fun nb =>
          (queryBestOutside σ lam' sorted trie seed redir nb.word).2).sum +
        if hasLong then
          S.length * (landauVishkinLceQueries k * ((S.map List.length).sum + 1)) + 1
        else 0 := by
  dsimp only
  let lam' := lam + k
  have hlam' : 1 ≤ lam' := by omega
  let sorted := buildSortedPacked σ lam' S
  let rankOf := buildRankOf S.length sorted
  let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
  let excl : Finset ℕ := {rankOf.getD a 0}
  let redir := buildRedirectTable S.length excl
  let sa := S.getD a []
  let L := sa.length - p
  have hL_pos : 1 ≤ L := by dsimp only [L, sa]; omega
  have hrank_ne := rankOf_singleton_iff (lam' := lam') S ha
  set ball := editBall k ((sa.drop p).take lam)
  let val (nb : EditNeighbor σ) : ℕ :=
    match (queryBestOutside σ lam' sorted trie seed redir nb.word).1 with
    | some q => q.1 + nb.del - nb.ins
    | none => 0
  let cost (nb : EditNeighbor σ) : ℕ :=
    (queryBestOutside σ lam' sorted trie seed redir nb.word).2
  have hfold := foldl_max_steps_spec val cost ball (0, 0)
  let bestAll : ℕ := ((Finset.range S.length).erase a).sup fun b =>
    lcpEdit k (sa.drop p) (S.getD b [])
  set fast := ball.foldl (fun acc nb => (max acc.1 (val nb), acc.2 + cost nb)) (0, 0)
  have hfast_le : fast.1 ≤ bestAll := by
    refine hfold.1 bestAll (Nat.zero_le _) fun nb hnb => ?_
    dsimp only [val]
    cases hq : (queryBestOutside σ lam' sorted trie seed redir nb.word).1 with
    | none => simp
    | some q =>
      have hqsp := queryBestOutside_spec hσ hlam' S seed excl nb.word
      obtain ⟨hb_lt, hb_excl, hq_eq⟩ := hqsp.1 q.1 q.2 hq
      have hb_ne : q.2 ≠ a := (hrank_ne q.2 hb_lt).mp hb_excl
      have hq_lcp : q.1 ≤ List.lcpLen nb.word (S.getD q.2 []) := by
        rw [hq_eq]; exact min_le_left _ _
      have hpre := List.le_lcpLen_iff.mp hq_lcp
      have htk_eq : (sa.drop p).take lam = (sa.drop p).take (min lam (sa.drop p).length) := by
        by_cases hle : lam ≤ (sa.drop p).length
        · rw [Nat.min_eq_left hle]
        · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_length]
      have hnb' : nb ∈ editBall k ((sa.drop p).take (min lam (sa.drop p).length)) := by
        rwa [← htk_eq]
      have hrec := editBall_recovery_sound (min_le_right lam (sa.drop p).length) hnb'
        hpre.1 hpre.2.1 hpre.2.2
      exact hrec.trans (Finset.le_sup (f := fun b => lcpEdit k (sa.drop p) (S.getD b []))
        (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_range.mpr hb_lt⟩))
  have hfast_ge : min bestAll lam ≤ fast.1 := by
    by_cases hne : ((Finset.range S.length).erase a).Nonempty
    · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup _ hne
        (fun b => lcpEdit k (sa.drop p) (S.getD b []))
      have hb_ne : b ≠ a := (Finset.mem_erase.mp hb).1
      have hb_lt : b < S.length := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
      set m := min bestAll lam
      have hm_le : m ≤ lcpEdit k (sa.drop p) (S.getD b []) := by
        have hsup : bestAll = lcpEdit k (sa.drop p) (S.getD b []) := hbeq
        exact (min_le_left _ _).trans (le_of_eq hsup)
      have hm_lam : m ≤ lam := min_le_right _ _
      obtain ⟨nb, hnb, hrec_ge⟩ := editBall_complete hm_lam hm_le
      have hlen_nb : nb.word.length ≤ lam' := by
        have h1 := editBall_word_length_le hnb
        simp only [List.length_take] at h1; omega
      have hqsp := queryBestOutside_spec hσ hlam' S seed excl nb.word
      obtain ⟨q, bestB, hqeq, hqle⟩ := hqsp.2 b hb_lt ((hrank_ne b hb_lt).mpr hb_ne)
      have hmin_le_q : min (List.lcpLen nb.word (S.getD b [])) nb.word.length ≤ q :=
        (min_le_min_left _ hlen_nb).trans hqle
      have hval_nb : val nb = q + nb.del - nb.ins := by dsimp only [val, redir]; rw [hqeq]
      have hle_fast : val nb ≤ fast.1 := hfold.2.1 nb hnb
      omega
    · have hemp : (Finset.range S.length).erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have h0 : bestAll = 0 := by simp [bestAll, hemp]
      simp [h0]
  have hbest_ge_iff : ∀ t, 1 ≤ t →
      (t ≤ bestAll ↔ ∃ b < S.length, b ≠ a ∧ t ≤ lcpEdit k (sa.drop p) (S.getD b [])) := by
    intro t ht
    constructor
    · intro hle
      by_cases hne : ((Finset.range S.length).erase a).Nonempty
      · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup _ hne
          (fun b => lcpEdit k (sa.drop p) (S.getD b []))
        exact ⟨b, Finset.mem_range.mp (Finset.mem_erase.mp hb).2,
          (Finset.mem_erase.mp hb).1, by rwa [← hbeq]⟩
      · have hemp : (Finset.range S.length).erase a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have h0 : bestAll = 0 := by simp [bestAll, hemp]
        omega
    · rintro ⟨b, hb_lt, hb_ne, hle⟩
      exact hle.trans (Finset.le_sup (f := fun b => lcpEdit k (sa.drop p) (S.getD b []))
        (Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_range.mpr hb_lt⟩))
  have hq_eq : queryOverlapEditPos σ k lam S sorted trie seed redir a p =
      if L ≤ lam then (if fast.1 ≥ L then L else 0, fast.2)
      else if fast.1 ≥ lam then
        let fb := fallbackOverlapEditPos k S a p
        (fb.1, fast.2 + fb.2)
      else (0, fast.2) := rfl
  rw [hq_eq]
  by_cases hL_le : L ≤ lam
  · simp only [hL_le, ↓reduceIte]
    have hiff : fast.1 ≥ L ↔
        ∃ b < S.length, b ≠ a ∧ L ≤ lcpEdit k (sa.drop p) (S.getD b []) := by
      rw [← hbest_ge_iff L hL_pos]; omega
    constructor
    · dsimp only [L, sa] at hiff ⊢
      by_cases h : fast.1 ≥ (S.getD a []).length - p
      · simp only [h, hiff.mp h, ↓reduceIte]
      · simp only [h, mt hiff.mpr h, ↓reduceIte]
    · rw [hfold.2.2, Nat.zero_add]
      dsimp only [ball, cost, sa]
      exact Nat.le_add_right _ _
  · simp only [hL_le, ↓reduceIte]
    by_cases hbig : fast.1 ≥ lam
    · have hlong : ∃ b < S.length, b ≠ a ∧ lam ≤ lcpEdit k (sa.drop p) (S.getD b []) :=
        (hbest_ge_iff lam hlam).mp (by omega)
      dsimp only [sa] at hlong
      simp only [hbig, hlong, ↓reduceIte]
      constructor
      · simp only [fallbackOverlapEditPos, landauVishkinLcpEdit_eq, List.any_eq_true,
          List.mem_range, decide_eq_true_eq]
      · have hfb : (fallbackOverlapEditPos k S a p).2 =
            S.length * (landauVishkinLceQueries k * ((S.map List.length).sum + 1)) + 1 := rfl
        rw [hfb, hfold.2.2, Nat.zero_add]
    · have hno : ¬ ∃ b < S.length, b ≠ a ∧ L ≤ lcpEdit k (sa.drop p) (S.getD b []) := by
        rw [← hbest_ge_iff L hL_pos]; omega
      dsimp only [L, sa] at hno
      simp only [hbig, hno, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      rw [hfold.2.2, Nat.zero_add]
      dsimp only [ball, cost, sa]
      exact Nat.le_add_right _ _

/-- Deterministic exactness of `solveOverlapsHamming` for every string collection `S` and seed
`seed` (`thm:ove`, `main.tex:485-487`). -/
theorem solveOverlapsHamming_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (S : List (List (Fin σ))) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    ∃ hlen : (solveOverlapsHamming σ k lam S seed).overlapsArr.length = S.length,
      ∀ a (ha : a < S.length),
        (solveOverlapsHamming σ k lam S seed).overlapsArr[a]'(hlen ▸ ha) =
          maxOverlapHamming k S a := by
  refine ⟨by simp [solveOverlapsHamming], fun a ha => ?_⟩
  simp only [solveOverlapsHamming, List.getElem_map, List.getElem_range]
  dsimp only [queryOverlapHammingStr]
  rw [listMax_eq_sup]
  simp only [List.length_map, List.length_range]
  have hget : ∀ p < (S.getD a []).length,
      (((List.range (S.getD a []).length).map fun p =>
        queryOverlapHammingPos σ k lam S (buildSortedPacked σ lam S)
          (buildYFastTrie (Nat.clog 2 (σ + 1) * lam) (buildSortedPacked σ lam S) seed) seed
          (buildRedirectTable S.length
            {(buildRankOf S.length (buildSortedPacked σ lam S)).getD a 0})
          a p).map Prod.fst).getD p 0 =
        if ∃ b < S.length, b ≠ a ∧
            (S.getD a []).length - p ≤ lcpHamming k ((S.getD a []).drop p) (S.getD b [])
        then (S.getD a []).length - p else 0 := by
    intro p hp_lt
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hp_lt)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact (queryOverlapHammingPos_spec (k := k) hσ hlam S seed ha hp_lt).1
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    have hp_lt : p < (S.getD a []).length := Finset.mem_range.mp hp
    rw [hget p hp_lt]
    split_ifs with h
    · have hcond := (overlapHamming_cond_iff k S (a := a) (p := p) hp_lt.le).mpr h
      rw [List.any_eq_true] at hcond
      rcases hcond with ⟨b, hb_r, hb_c⟩
      simp only [decide_eq_true_eq] at hb_c
      exact le_maxOverlapHamming_of_witness hp_lt.le (List.mem_range.mp hb_r) hb_c.1 hb_c.2.1
        hb_c.2.2
    · exact Nat.zero_le _
  · rw [maxOverlapHamming_le_iff]
    intro p hp ⟨b, hb, hne, hlen, hd⟩
    by_cases hp_eq : p = (S.getD a []).length
    · subst hp_eq; simp
    · have hp_lt : p < (S.getD a []).length := by omega
      have hcond : ((List.range S.length).any fun b =>
          decide (b ≠ a ∧
            let L := (S.getD a []).length - p
            L ≤ (S.getD b []).length ∧
              hammingPrefixCount ((S.getD a []).drop p) ((S.getD b []).take L) ≤ k)) = true := by
        rw [List.any_eq_true]
        exact ⟨b, List.mem_range.mpr hb, by simp only [decide_eq_true_eq]; exact ⟨hne, hlen, hd⟩⟩
      have hex := (overlapHamming_cond_iff k S (a := a) (p := p) hp_lt.le).mp hcond
      have hle := Finset.le_sup
        (f := fun p => (((List.range (S.getD a []).length).map fun p =>
          queryOverlapHammingPos σ k lam S (buildSortedPacked σ lam S)
            (buildYFastTrie (Nat.clog 2 (σ + 1) * lam) (buildSortedPacked σ lam S) seed) seed
            (buildRedirectTable S.length
              {(buildRankOf S.length (buildSortedPacked σ lam S)).getD a 0})
            a p).map Prod.fst).getD p 0)
        (Finset.mem_range.mpr hp_lt)
      simpa only [hget p hp_lt, hex, ↓reduceIte] using hle

/-- Deterministic exactness of `solveOverlapsEdit` for every string collection `S` and seed `seed`
(`thm:ove`, `main.tex:485-487`). -/
theorem solveOverlapsEdit_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (S : List (List (Fin σ))) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    ∃ hlen : (solveOverlapsEdit σ k lam S seed).overlapsArr.length = S.length,
      ∀ a (ha : a < S.length),
        (solveOverlapsEdit σ k lam S seed).overlapsArr[a]'(hlen ▸ ha) =
          maxOverlapEdit k S a := by
  refine ⟨by simp [solveOverlapsEdit], fun a ha => ?_⟩
  simp only [solveOverlapsEdit, List.getElem_map, List.getElem_range]
  dsimp only [queryOverlapEditStr]
  rw [listMax_eq_sup]
  simp only [List.length_map, List.length_range]
  have hget : ∀ p < (S.getD a []).length,
      (((List.range (S.getD a []).length).map fun p =>
        queryOverlapEditPos σ k lam S (buildSortedPacked σ (lam + k) S)
          (buildYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)) (buildSortedPacked σ (lam + k) S) seed)
          seed (buildRedirectTable S.length
            {(buildRankOf S.length (buildSortedPacked σ (lam + k) S)).getD a 0}) a p).map
          Prod.fst).getD p 0 =
        if ∃ b < S.length, b ≠ a ∧
            (S.getD a []).length - p ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b [])
        then (S.getD a []).length - p else 0 := by
    intro p hp_lt
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hp_lt)]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact (queryOverlapEditPos_spec (k := k) hσ hlam S seed ha hp_lt).1
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    have hp_lt : p < (S.getD a []).length := Finset.mem_range.mp hp
    rw [hget p hp_lt]
    split_ifs with h
    · have hcond := (overlapEdit_cond_iff k S (a := a) (p := p) hp_lt.le).mpr h
      rw [List.any_eq_true] at hcond
      rcases hcond with ⟨b, hb_r, hb_c⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hb_c
      exact le_maxOverlapEdit_of_witness hp_lt.le (List.mem_range.mp hb_r) hb_c.1 hb_c.2
    · exact Nat.zero_le _
  · rw [maxOverlapEdit_le_iff]
    intro p hp ⟨b, hb, hne, hm⟩
    by_cases hp_eq : p = (S.getD a []).length
    · subst hp_eq; simp
    · have hp_lt : p < (S.getD a []).length := by omega
      have hcond : ((List.range S.length).any fun b =>
          decide (b ≠ a) &&
            hasEditPrefixMatch k ((S.getD a []).drop p) (S.getD b [])
              ((S.getD a []).length - p)) = true := by
        rw [List.any_eq_true]
        exact ⟨b, List.mem_range.mpr hb, by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hne, hm⟩⟩
      have hex := (overlapEdit_cond_iff k S (a := a) (p := p) hp_lt.le).mp hcond
      have hle := Finset.le_sup
        (f := fun p => (((List.range (S.getD a []).length).map fun p =>
          queryOverlapEditPos σ k lam S (buildSortedPacked σ (lam + k) S)
            (buildYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)) (buildSortedPacked σ (lam + k) S) seed)
            seed (buildRedirectTable S.length
              {(buildRankOf S.length (buildSortedPacked σ (lam + k) S)).getD a 0}) a p).map
            Prod.fst).getD p 0)
        (Finset.mem_range.mpr hp_lt)
      simpa only [hget p hp_lt, hex, ↓reduceIte] using hle

end OverlapAlgorithms

section DisjointSegmentProbability

private theorem stringProb_comp_equiv {σ n : ℕ} [NeZero σ] (e : Fin n ≃ Fin n)
    (Q : (Fin n → Fin σ) → Prop) :
    stringProb σ n (fun w => Q (w ∘ e)) = stringProb σ n Q := by
  classical
  rw [stringProb_eq_card_div, stringProb_eq_card_div]
  congr 1
  norm_cast
  refine Finset.card_bij (fun w _ => w ∘ e) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ hEq
    funext i
    have := congrFun hEq (e.symm i)
    simpa using this
  · intro u hu
    refine ⟨u ∘ e.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simpa [Function.comp_assoc] using hu
    · funext i; simp

private theorem stringProb_prefix_eq {σ m n : ℕ} [NeZero σ] (hmn : m ≤ n)
    (Q : (Fin m → Fin σ) → Prop) :
    stringProb σ n (fun w => Q (fun t => w ⟨t.val, by omega⟩)) = stringProb σ m Q := by
  classical
  rw [stringProb_eq_card_div, stringProb_eq_card_div]
  have hσ_pos : (0 : ℝ) < σ := by
    have : 0 < σ := Nat.pos_of_ne_zero (NeZero.ne σ); exact_mod_cast this
  have hpow : (σ : ℝ) ^ n = (σ : ℝ) ^ m * (σ : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  have hcard : (Finset.univ.filter fun w : Fin n → Fin σ =>
      Q (fun t => w ⟨t.val, by omega⟩)).card =
      (Finset.univ.filter Q).card * σ ^ (n - m) := by
    have hprod : (Finset.univ.filter Q).card * σ ^ (n - m) =
        ((Finset.univ.filter Q) ×ˢ (Finset.univ : Finset (Fin (n - m) → Fin σ))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    rw [hprod]
    refine Finset.card_bij
      (fun w _ => ((fun t : Fin m => w ⟨t.val, by omega⟩),
        (fun s : Fin (n - m) => w ⟨m + s.val, by omega⟩))) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
        Finset.mem_univ _⟩
    · intro w₁ _ w₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      funext i
      by_cases hi : i.val < m
      · exact congrFun h1 ⟨i.val, hi⟩
      · have := congrFun h2 ⟨i.val - m, by omega⟩
        simpa [show m + (i.val - m) = i.val by omega] using this
    · rintro ⟨u, v⟩ huv
      have hu := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
      let w : Fin n → Fin σ := fun i =>
        if hi : i.val < m then u ⟨i.val, hi⟩ else v ⟨i.val - m, by omega⟩
      refine ⟨w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (fun t : Fin m => w ⟨t.val, by omega⟩) = u := by
          funext t; simp [w, t.isLt]
        rwa [heq]
      · refine Prod.ext ?_ ?_
        · funext t; simp [w, t.isLt]
        · funext s
          have hnot : ¬ (m + s.val < m) := by omega
          simp only [w, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
  rw [hcard, Nat.cast_mul, Nat.cast_pow, hpow]
  field_simp

private theorem exists_equiv_front_two {n off₁ len₁ off₂ len₂ : ℕ}
    (h1 : off₁ + len₁ ≤ n) (h2 : off₂ + len₂ ≤ n)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁) :
    ∃ e : Fin n ≃ Fin n,
      (∀ t (ht : t < len₁), (e ⟨t, by omega⟩).val = off₁ + t) ∧
      (∀ t (ht : t < len₂), (e ⟨len₁ + t, by omega⟩).val = off₂ + t) := by
  classical
  let f : Fin (len₁ + len₂) → Fin n := fun t =>
    if h : t.val < len₁ then ⟨off₁ + t.val, by omega⟩ else ⟨off₂ + (t.val - len₁), by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    dsimp only [f] at hval
    split_ifs at hval with ha hb <;>
      · dsimp only at hval
        exact Fin.ext (by omega)
  let S : Finset (Fin n) := Finset.univ.filter fun i => i.val < len₁ + len₂
  let T : Finset (Fin n) := Finset.univ.image f
  have hcardS : S.card = len₁ + len₂ := by
    have hbij : S.card = (Finset.univ : Finset (Fin (len₁ + len₂))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcardT : T.card = len₁ + len₂ := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : Fintype.card {i : Fin n // i ∉ S} = Fintype.card {j : Fin n // j ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hcardS, hcardT]
  let ec : {i : Fin n // i ∉ S} ≃ {j : Fin n // j ∉ T} := Fintype.equivOfCardEq hcard_compl
  let toFun : Fin n → Fin n := fun i =>
    if hi : i ∈ S then f ⟨i.val, (Finset.mem_filter.mp hi).2⟩ else (ec ⟨i, hi⟩).val
  have hto_inj : Function.Injective toFun := by
    intro a b hab
    dsimp only [toFun] at hab
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hEq := hf_inj hab
        exact Fin.ext (by simpa using congrArg Fin.val hEq)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem : f ⟨a.val, (Finset.mem_filter.mp ha).2⟩ ∈ T :=
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        exact absurd (hab ▸ hmem) (ec ⟨b, hb⟩).property
    · by_cases hb : b ∈ S
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hmem : f ⟨b.val, (Finset.mem_filter.mp hb).2⟩ ∈ T :=
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        exact absurd (hab.symm ▸ hmem) (ec ⟨a, ha⟩).property
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hsub : ec ⟨a, ha⟩ = ec ⟨b, hb⟩ := Subtype.ext hab
        exact congrArg Subtype.val (ec.injective hsub)
  refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto_inj), ?_, ?_⟩
  · intro t ht
    have hmem : (⟨t, by omega⟩ : Fin n) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    simp [Equiv.ofBijective_apply, toFun, hmem, f, ht]
  · intro t ht
    have hmem : (⟨len₁ + t, by omega⟩ : Fin n) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    have hnot : ¬ (len₁ + t < len₁) := by omega
    simp [Equiv.ofBijective_apply, toFun, hmem, f, hnot]

/-- Disjoint-segment Edit-LCP tail bound: for two disjoint intervals `[off₁, off₁ + len₁)` and
`[off₂, off₂ + len₂)` inside `Fin n`, any suffix starting at `p < len₁` of the first segment and
the prefix of the second segment satisfy the independent tail bound from `PairBounds`. -/
theorem prob_lcpEdit_disjoint_segments_ge_le {σ n off₁ len₁ off₂ len₂ k m p : ℕ} [NeZero σ]
    (hσ : 1 < σ) (h1 : off₁ + len₁ ≤ n) (h2 : off₂ + len₂ ≤ n)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁)
    (hp : p < len₁) (h2pos : 0 < len₂) (hkm : k ≤ m) :
    stringProb σ n (fun w =>
      m ≤ lcpEdit k ((((toWord w).drop off₁).take len₁).drop p)
        (((toWord w).drop off₂).take len₂)) ≤
      (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
  obtain ⟨e, he1, he2⟩ := exists_equiv_front_two h1 h2 hdisj
  have hsum_le : len₁ + len₂ ≤ n := by omega
  let Q : (Fin (len₁ + len₂) → Fin σ) → Prop := fun xy =>
    m ≤ lcpEdit k (((toWord xy).take len₁).drop p) (((toWord xy).drop len₁).drop 0)
  have hiff : ∀ w : Fin n → Fin σ,
      (m ≤ lcpEdit k ((((toWord w).drop off₁).take len₁).drop p)
        (((toWord w).drop off₂).take len₂)) ↔
      Q (fun t => (w ∘ e) ⟨t.val, by omega⟩) := by
    intro w
    have hs1 : ((toWord w).drop off₁).take len₁ =
        (toWord (fun t : Fin (len₁ + len₂) => (w ∘ e) ⟨t.val, by omega⟩)).take len₁ := by
      refine List.ext_getElem (by simp [length_toWord]; omega) fun t ht1 _ => ?_
      have ht : t < len₁ := by
        simp only [List.length_take, List.length_drop, length_toWord] at ht1; omega
      simp only [List.getElem_take, List.getElem_drop, getElem_toWord, Function.comp_apply]
      congr 1; exact Fin.ext (he1 t ht).symm
    have hs2 : ((toWord w).drop off₂).take len₂ =
        ((toWord (fun t : Fin (len₁ + len₂) =>
          (w ∘ e) ⟨t.val, by omega⟩)).drop len₁).drop 0 := by
      rw [List.drop_zero]
      refine List.ext_getElem (by simp [length_toWord]; omega) fun t ht1 _ => ?_
      have ht : t < len₂ := by
        simp only [List.length_take, List.length_drop, length_toWord] at ht1; omega
      simp only [List.getElem_take, List.getElem_drop, getElem_toWord, Function.comp_apply]
      congr 1; exact Fin.ext (he2 t ht).symm
    dsimp only [Q]
    rw [hs1, hs2]
  have hprob_eq1 : stringProb σ n (fun w =>
      m ≤ lcpEdit k ((((toWord w).drop off₁).take len₁).drop p)
        (((toWord w).drop off₂).take len₂)) =
      stringProb σ n (fun w => Q (fun t => (w ∘ e) ⟨t.val, by omega⟩)) := by
    rw [stringProb_eq_card_div, stringProb_eq_card_div]
    congr 1; norm_cast; congr 1; ext w; simp [hiff w]
  have hprob_eq2 : stringProb σ n (fun w => Q (fun t => (w ∘ e) ⟨t.val, by omega⟩)) =
      stringProb σ n (fun w => Q (fun t => w ⟨t.val, by omega⟩)) :=
    stringProb_comp_equiv e (fun w => Q (fun t => w ⟨t.val, by omega⟩))
  have hprob_eq3 : stringProb σ n (fun w => Q (fun t => w ⟨t.val, by omega⟩)) =
      stringProb σ (len₁ + len₂) Q :=
    stringProb_prefix_eq hsum_le Q
  rw [hprob_eq1, hprob_eq2, hprob_eq3]
  exact prob_lcpEdit_indep_ge_le hσ hp h2pos hkm

/-- Finite set of all valid overlap triples `(a, p, b)` (`a ≠ b`, `p < lens[a]`). -/
@[expose] def overlapTripleFinset (lens : List ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range lens.length).biUnion fun a =>
    ((Finset.range (lens.getD a 0)) ×ˢ ((Finset.range lens.length).erase a)).image
      fun q => (a, q.1, q.2)

/-- Count of long edit-distance overlap triples `(a, p, b)` (`a ≠ b`, `p < lens[a]`,
`m₀ ≤ lcpEdit k (S[a][p..], S[b])`). -/
@[expose] def longOverlapTriplesEdit {σ n : ℕ} (lens : List ℕ) (k m₀ : ℕ)
    (w : Fin n → Fin σ) : ℕ :=
  let S := splitByLengths lens (toWord w)
  ((overlapTripleFinset lens).filter fun t =>
    m₀ ≤ lcpEdit k ((S.getD t.1 []).drop t.2.1) (S.getD t.2.2 [])).card

private theorem card_overlapTripleFinset_le {lens : List ℕ} {n : ℕ}
    (hsum : lens.sum = n) (hpos : ∀ l ∈ lens, 1 ≤ l) :
    (overlapTripleFinset lens).card ≤ n * n := by
  have hm_le : lens.length ≤ n := by rw [← hsum]; exact length_le_sum_of_pos hpos
  calc
    (overlapTripleFinset lens).card
        ≤ ∑ a ∈ Finset.range lens.length,
            (((Finset.range (lens.getD a 0)) ×ˢ ((Finset.range lens.length).erase a)).image
              fun q => (a, q.1, q.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range lens.length,
          lens.getD a 0 * ((Finset.range lens.length).erase a).card := by
      refine Finset.sum_le_sum fun a _ => ?_
      exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_range])
    _ ≤ ∑ a ∈ Finset.range lens.length, lens.getD a 0 * n := by
      refine Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ ?_
      exact (Finset.card_erase_le).trans (by simp [hm_le])
    _ = (∑ a ∈ Finset.range lens.length, lens.getD a 0) * n := (Finset.sum_mul _ _ _).symm
    _ = n * n := by rw [finset_sum_range_getD, hsum]

/-- Expected number of long edit-distance overlap triples decays as `4 / n^d` for any partition
of `n` into positive string lengths (`main.tex:483-487`). -/
theorem expected_longOverlapTriples_edit_decay {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) (d : ℕ) :
    ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ} {lens : List ℕ}, 4 ≤ n → lens.sum = n → (∀ l ∈ lens, 1 ≤ l) → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let m₀ := Nat.ceil (α * Real.logb σ n)
        stringExpect σ n (fun w => (longOverlapTriplesEdit lens k m₀ w : ℝ)) ≤
          4 / ((n : ℝ) ^ d) := by
  have htail := tail_sum_edit_bound hσ d
  refine ⟨((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1, htail.1, ?_⟩
  intro n k lens hn hsum hpos hk hk_le
  dsimp only
  obtain ⟨h6k, hsum_tail⟩ := htail.2 hn hk hk_le
  set m₀ := Nat.ceil ((((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1) * Real.logb σ n)
  rw [show (fun w : Fin n → Fin σ => (longOverlapTriplesEdit lens k m₀ w : ℝ)) =
      fun w => (((overlapTripleFinset lens).filter fun t =>
        m₀ ≤ lcpEdit k (((splitByLengths lens (toWord w)).getD t.1 []).drop t.2.1)
          ((splitByLengths lens (toWord w)).getD t.2.2 [])).card : ℝ) from rfl,
    stringExpect_sum_indicators]
  by_cases hm₀ : m₀ ≤ n
  · have hsingle : (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) ≤
        4 / ((n : ℝ) ^ d) :=
      (Finset.single_le_sum (f := fun m =>
        (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)))
        (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hm₀⟩)).trans hsum_tail
    have hcard_le : ((overlapTripleFinset lens).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : ((overlapTripleFinset lens).card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
        exact_mod_cast card_overlapTripleFinset_le hsum hpos
      simpa [sq] using h1
    calc
      ∑ t ∈ overlapTripleFinset lens, stringProb σ n (fun w =>
          m₀ ≤ lcpEdit k (((splitByLengths lens (toWord w)).getD t.1 []).drop t.2.1)
            ((splitByLengths lens (toWord w)).getD t.2.2 []))
          ≤ ∑ _t ∈ overlapTripleFinset lens,
              (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            simp only [overlapTripleFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
              Finset.mem_product, Finset.mem_erase] at ht
            obtain ⟨a, ha, ⟨p, b⟩, ⟨hp, hb_ne, hb⟩, rfl⟩ := ht
            have hb_pos : 0 < lens.getD b 0 := by
              have hget : lens.getD b 0 = lens[b]'hb := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
              rw [hget]
              exact hpos _ (List.getElem_mem hb)
            have hprob_eq : stringProb σ n (fun w =>
                m₀ ≤ lcpEdit k (((splitByLengths lens (toWord w)).getD a []).drop p)
                  ((splitByLengths lens (toWord w)).getD b [])) =
                stringProb σ n (fun w => m₀ ≤ lcpEdit k
                  ((((toWord w).drop (splitOffset lens a)).take (lens.getD a 0)).drop p)
                  (((toWord w).drop (splitOffset lens b)).take (lens.getD b 0))) := by
              rw [stringProb_eq_card_div, stringProb_eq_card_div]
              congr 1; norm_cast; congr 1; ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitByLengths_getD]
            rw [hprob_eq]
            exact prob_lcpEdit_disjoint_segments_ge_le (by omega)
              (hsum ▸ splitOffset_add_le_sum ha) (hsum ▸ splitOffset_add_le_sum hb)
              (splitOffset_disjoint ha hb (Ne.symm hb_ne)) hp hb_pos (by omega)
      _ = ((overlapTripleFinset lens).card : ℝ) *
            ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by gcongr
      _ = (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by ring
      _ ≤ 4 / ((n : ℝ) ^ d) := hsingle
  · have hzero : ∀ t ∈ overlapTripleFinset lens, stringProb σ n (fun w =>
        m₀ ≤ lcpEdit k (((splitByLengths lens (toWord w)).getD t.1 []).drop t.2.1)
          ((splitByLengths lens (toWord w)).getD t.2.2 [])) = 0 := by
      intro t ht
      simp only [overlapTripleFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_product, Finset.mem_erase] at ht
      obtain ⟨a, ha, ⟨p, b⟩, ⟨hp, _, _⟩, rfl⟩ := ht
      rw [stringProb_eq_card_div]
      have hemp : (Finset.univ.filter fun w : Fin n → Fin σ =>
          m₀ ≤ lcpEdit k (((splitByLengths lens (toWord w)).getD a []).drop p)
            ((splitByLengths lens (toWord w)).getD b [])) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hle := lcpEdit_le_length_left k
          (((splitByLengths lens (toWord w)).getD a []).drop p)
          ((splitByLengths lens (toWord w)).getD b [])
        have hlen_sa : (((splitByLengths lens (toWord w)).getD a []).drop p).length ≤ n := by
          rw [splitByLengths_getD, List.length_drop, List.length_take, List.length_drop,
            length_toWord]
          have hle2 := splitOffset_add_le_sum ha
          omega
        omega
      rw [hemp]; simp
    rw [Finset.sum_eq_zero hzero]; positivity

end DisjointSegmentProbability

section OverlapsHelpers

/-- Total number of `(a, p)` positions across `S` equals `(S.map List.length).sum`. -/
theorem total_positions_list_length {σ : ℕ} (S : List (List (Fin σ))) :
    ((List.range S.length).flatMap fun a =>
      (List.range (S.getD a []).length).map fun p => (a, p)).length =
      (S.map List.length).sum := by
  rw [List.length_flatMap]
  have hmap : ((List.range S.length).map fun a =>
      ((List.range (S.getD a []).length).map fun p => (a, p)).length) =
      (List.range S.length).map fun a => (S.map List.length).getD a 0 := by
    refine List.map_congr_left fun a ha => ?_
    have ha_lt : a < S.length := List.mem_range.mp ha
    simp only [List.length_map, List.length_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact ha_lt)]
    simp
  rw [hmap]
  simpa using list_sum_range_getD (S.map List.length)

/-- Number of `(a, p)` positions with a long edit overlap is bounded by `longOverlapTriplesEdit`. -/
theorem card_long_overlap_pos_edit_le {σ n : ℕ} {lens : List ℕ} {k lam : ℕ}
    (hsum : lens.sum = n) (w : Fin n → Fin σ) :
    let S := splitByLengths lens (toWord w)
    ((List.range S.length).map fun a =>
      ((List.range (S.getD a []).length).filter fun p =>
        decide (∃ b < S.length, b ≠ a ∧
          lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum ≤
      longOverlapTriplesEdit lens k lam w := by
  dsimp only
  let S := splitByLengths lens (toWord w)
  have hSlen : S.length = lens.length := splitByLengths_length lens (toWord w)
  have hSgetLen : ∀ a (ha : a < lens.length), (S.getD a []).length = lens.getD a 0 := by
    intro a ha
    rw [splitByLengths_getD, List.length_take, List.length_drop, length_toWord]
    have h1 := splitOffset_add_le_sum ha
    omega
  let AP : Finset (ℕ × ℕ) := (Finset.range lens.length).biUnion fun a =>
    ((Finset.range (lens.getD a 0)).filter fun p =>
      ∃ b < S.length, b ≠ a ∧ lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b [])).image
      fun p => (a, p)
  have hsum_eq_card : ((List.range S.length).map fun a =>
      ((List.range (S.getD a []).length).filter fun p =>
        decide (∃ b < S.length, b ≠ a ∧
          lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum = AP.card := by
    rw [Finset.card_biUnion]
    · have h1 : ∑ a ∈ Finset.range lens.length,
          (((Finset.range (lens.getD a 0)).filter fun p =>
            ∃ b < S.length, b ≠ a ∧ lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b [])).image
            fun p => (a, p)).card =
          ((List.range lens.length).map fun a =>
            ((List.range (S.getD a []).length).filter fun p =>
              decide (∃ b < S.length, b ≠ a ∧
                lam ≤ lcpEdit k ((S.getD a []).drop p) (S.getD b []))).length).sum := by
        rw [← List.sum_toFinset _ List.nodup_range]
        have hto : (List.range lens.length).toFinset = Finset.range lens.length := by
          ext a; simp
        rw [hto]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_lt : a < lens.length := Finset.mem_range.mp ha
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
          hSgetLen a ha_lt, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext p; simp
      rw [h1]
      congr 1; exact congrArg (List.map _) (congrArg List.range hSlen)
    · intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, hEq⟩ := h2
      exact hne (congrArg Prod.fst hEq).symm
  rw [hsum_eq_card]
  let T := (overlapTripleFinset lens).filter fun t =>
    lam ≤ lcpEdit k ((S.getD t.1 []).drop t.2.1) (S.getD t.2.2 [])
  have hsub : AP ⊆ T.image fun t => (t.1, t.2.1) := by
    intro ap hap
    simp only [AP, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter] at hap
    obtain ⟨a, ha, p, ⟨hp, b, hb_lt, hb_ne, hlcp⟩, rfl⟩ := hap
    refine Finset.mem_image.mpr ⟨(a, p, b), Finset.mem_filter.mpr ⟨?_, hlcp⟩, rfl⟩
    simp only [overlapTripleFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase]
    exact ⟨a, ha, (p, b), ⟨hp, hb_ne, hSlen ▸ hb_lt⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Pointwise factorial ball-size bound lifts to sums over a position list. -/
theorem flatMap_ball_sum_le {α : Type*} {k : ℕ} (ls : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ ls, f x * k.factorial ≤ B) :
    (ls.map f).sum * k.factorial ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hB a List.mem_cons_self
    have h2 := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    omega

/-- For `k ≤ n` and `4 ≤ n`, `landauVishkinLceQueries k ≤ 4 * n ^ 2`. -/
theorem lceQueries_le_four_sq {k n : ℕ} (hk : k ≤ n) (hn : 4 ≤ n) :
    landauVishkinLceQueries k ≤ 4 * n ^ 2 :=
  landauVishkinLceQueries_le_four_sq hk hn


end OverlapsHelpers

end Papers.arxiv_1801_04425
