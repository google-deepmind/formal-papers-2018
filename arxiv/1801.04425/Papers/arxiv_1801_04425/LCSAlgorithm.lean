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

public import Papers.arxiv_1801_04425.PackedIndex

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Section 5: Longest Common Substring & Average $k$-Error Common Substring (`thm:lcs`)

This module formalizes Section 5 (`main.tex:455-478`):

- `lambdaHamming_self` and `lambdaEdit_self`: `Λ_{x,x}[i] = |x| - i` for `i < |x|`.
- `remark_lcs_hamming_iff` and `remark_lcs_edit_iff`: exact equivalence (`main.tex:475-477`)
  identifying `lcsWithErrors (lambda... k x y) x.length` with the longest common substring of
  `x` and `y` within Hamming or Levenshtein edit distance `k`.
- `solveLambdaHamming`, `solveLambdaEdit`, `solveLcsHamming`, `solveLcsEdit`: concrete $y$-fast
  trie algorithms indexing suffixes of one string (with empty exclusion set `main.tex:469`) and
  querying neighborhoods of the other, deterministically exact for every `(x, y, seed)`.
- `theorem_lcs_hamming` and `theorem_lcs_edit`: Theorem `thm:lcs` (`main.tex:471-473`) and its
  Remark (`main.tex:475-477`), computing `Λ_{x,y}`, `Λ_{y,x}`, `Dist_k(x, y)`, and `LCS_k(x, y)`
  in average-case time `O(n * (c^k / k!) * log^k n * log log n)` and `O(n)` extra space.
-/

public section

namespace Papers.arxiv_1801_04425

section SelfAndRemark

variable {α : Type*} [DecidableEq α]

/-- Self-array identity under Hamming distance: `Λ_{x,x}[i] = |x| - i` for `i < |x|`. -/
theorem lambdaHamming_self {k i : ℕ} {x : List α} (hi : i < x.length) :
    lambdaHamming k x x i = x.length - i := by
  apply le_antisymm
  · rw [lambdaHamming_le_iff]
    intro j _
    exact (lcpHamming_le_min_length k _ _).trans ((min_le_left _ _).trans (by simp))
  · have hle : x.length - i ≤ lcpHamming k (x.drop i) (x.drop i) := by
      rw [le_lcpHamming_iff]
      exact ⟨by simp, by simp, by simp⟩
    exact hle.trans (le_lambdaHamming_of_lt hi)

/-- Self-array identity under Levenshtein edit distance: `Λ_{x,x}[i] = |x| - i` for `i < |x|`. -/
theorem lambdaEdit_self {k i : ℕ} {x : List α} (hi : i < x.length) :
    lambdaEdit k x x i = x.length - i := by
  apply le_antisymm
  · rw [lambdaEdit_le_iff]
    intro j _
    exact (lcpEdit_le_length_left k _ _).trans (by simp)
  · have hle : x.length - i ≤ lcpEdit k (x.drop i) (x.drop i) := by
      rw [le_lcpEdit_iff]
      exact ⟨by simp, x.length - i, by simp, by rw [levenshteinDist_self]; exact Nat.zero_le k⟩
    exact hle.trans (le_lambdaEdit_of_lt hi)

/-- Remark (`main.tex:475-477`, Hamming): for `1 ≤ m`, `m ≤ LCS_k(x, y)` iff `x` and `y` contain
length-`m` substrings within Hamming distance `k`. -/
theorem remark_lcs_hamming_iff {k m : ℕ} {x y : List α} (hm : 1 ≤ m) :
    m ≤ lcsWithErrors (lambdaHamming k x y) x.length ↔
      ∃ i < x.length, ∃ j < y.length,
        i + m ≤ x.length ∧ j + m ≤ y.length ∧
        hammingPrefixCount ((x.drop i).take m) ((y.drop j).take m) ≤ k := by
  constructor
  · intro hle
    obtain ⟨i, hi_lt, hlam⟩ := (le_lcsWithErrors_iff hm).mp hle
    obtain ⟨j, hj_lt, hlcp⟩ := (le_lambdaHamming_iff hm).mp hlam
    have hs := le_lcpHamming_iff.mp hlcp
    have h1 : m ≤ x.length - i := by simpa [List.length_drop] using hs.1
    have h2 : m ≤ y.length - j := by simpa [List.length_drop] using hs.2.1
    exact ⟨i, hi_lt, j, hj_lt, by omega, by omega, hs.2.2⟩
  · rintro ⟨i, hi, j, hj, him, hjm, hdist⟩
    have hlcp : m ≤ lcpHamming k (x.drop i) (y.drop j) :=
      le_lcpHamming_iff.mpr ⟨by simp; omega, by simp; omega, hdist⟩
    exact (hlcp.trans (le_lambdaHamming_of_lt hj)).trans (le_lcsWithErrors_of_lt hi)

/-- Remark (`main.tex:475-477`, Edit): for `1 ≤ m`, `m ≤ LCS_k(x, y)` iff `x` contains a length-`m`
substring within Levenshtein edit distance `k` of some substring of `y`. -/
theorem remark_lcs_edit_iff {k m : ℕ} {x y : List α} (hm : 1 ≤ m) :
    m ≤ lcsWithErrors (lambdaEdit k x y) x.length ↔
      ∃ i < x.length, ∃ j < y.length,
        i + m ≤ x.length ∧ ∃ m' ≤ y.length - j,
        levenshteinDist ((x.drop i).take m) ((y.drop j).take m') ≤ k := by
  constructor
  · intro hle
    obtain ⟨i, hi_lt, hlam⟩ := (le_lcsWithErrors_iff hm).mp hle
    obtain ⟨j, hj_lt, hlcp⟩ := (le_lambdaEdit_iff hm).mp hlam
    have hs := le_lcpEdit_iff.mp hlcp
    have h1 : m ≤ x.length - i := by simpa [List.length_drop] using hs.1
    exact ⟨i, hi_lt, j, hj_lt, by omega, by simpa [List.length_drop] using hs.2⟩
  · rintro ⟨i, hi, j, hj, him, m', hm', hdist⟩
    have hlcp : m ≤ lcpEdit k (x.drop i) (y.drop j) :=
      le_lcpEdit_iff.mpr ⟨by simp; omega, m', by simp; omega, hdist⟩
    exact (hlcp.trans (le_lambdaEdit_of_lt hj)).trans (le_lcsWithErrors_of_lt hi)

end SelfAndRemark

section LambdaAlgorithms

/-- Output of computing the directional array `Λ_{x,y}`. -/
structure LambdaRunResult where
  /-- Computed `Λ_{x,y}` array of length `|x|`. -/
  lambdaArr : List ℕ
  /-- Total RAM steps of the run. -/
  steps : ℕ
  /-- Worst-case extra word space of the run. -/
  extraSpace : ℕ

/-- Combined output of computing `Λ_{x,y}`, `Λ_{y,x}`, `Dist_k(x, y)`, and `LCS_k(x, y)`
(`thm:lcs` and Remark, `main.tex:471-477`). -/
structure LcsRunResult where
  /-- Computed array `Λ_{x,y}`. -/
  lamXY : List ℕ
  /-- Computed array `Λ_{y,x}`. -/
  lamYX : List ℕ
  /-- Induced average `k`-error common substring dissimilarity `Dist_k(x, y)`. -/
  dist : ℝ
  /-- Longest common substring length with `k`-errors `LCS_k(x, y)`. -/
  lcs : ℕ
  /-- Total RAM steps of the run. -/
  steps : ℕ
  /-- Worst-case extra word space of the run. -/
  extraSpace : ℕ

/-- Maximum entry of a list of natural numbers (`0` if empty). -/
@[expose] def listMax (xs : List ℕ) : ℕ :=
  xs.foldl max 0

/-- `listMax xs` equals the `Finset.sup` of `xs.getD i 0` over `i < xs.length`. -/
theorem listMax_eq_sup (xs : List ℕ) :
    listMax xs = (Finset.range xs.length).sup fun i => xs.getD i 0 := by
  unfold listMax
  have hfold : ∀ (ls : List ℕ) (init : ℕ),
      ls.foldl max init = max init ((Finset.range ls.length).sup fun i => ls.getD i 0) := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, ih, List.length_cons]
      have hsup : (Finset.range (as.length + 1)).sup (fun i => (a :: as).getD i 0) =
          max a ((Finset.range as.length).sup fun i => as.getD i 0) := by
        apply le_antisymm
        · refine Finset.sup_le fun i hi => ?_
          cases i with
          | zero => simp
          | succ i' =>
            have hi' : i' < as.length := by have := Finset.mem_range.mp hi; omega
            have hget : (a :: as).getD (i' + 1) 0 = as.getD i' 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
            rw [hget]
            exact (Finset.le_sup (f := fun j => as.getD j 0) (Finset.mem_range.mpr hi')).trans
              (le_max_right _ _)
        · refine max_le ?_ (Finset.sup_le fun i hi => ?_)
          · exact Finset.le_sup (f := fun j => (a :: as).getD j 0)
              (Finset.mem_range.mpr (Nat.zero_lt_succ _))
          · have hi' : i < as.length := Finset.mem_range.mp hi
            have hget : (a :: as).getD (i + 1) 0 = as.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
            rw [← hget]
            exact Finset.le_sup (f := fun j => (a :: as).getD j 0)
              (Finset.mem_range.mpr (by omega))
      rw [hsup, max_assoc]
  simpa using hfold xs 0

/-- Fallback exact Hamming scan for `Λ_{x,y}[i]` over all `j < |y|`. -/
def fallbackLambdaHammingPos {σ : ℕ} (k : ℕ) (x y : List (Fin σ)) (i : ℕ) : ℕ × ℕ :=
  let v := (List.range y.length).foldl
    (fun acc j => max acc (lcpHamming k (x.drop i) (y.drop j))) 0
  (v, y.length * (max x.length y.length + 1) + 1)

private theorem fallbackLambdaHammingPos_spec {σ : ℕ} (k : ℕ) (x y : List (Fin σ)) (i : ℕ) :
    (fallbackLambdaHammingPos k x y i).1 = lambdaHamming k x y i := by
  dsimp only [fallbackLambdaHammingPos]
  have hfold : ∀ m, (List.range m).foldl
      (fun acc j => max acc (lcpHamming k (x.drop i) (y.drop j))) 0 =
      (Finset.range m).sup fun j => lcpHamming k (x.drop i) (y.drop j) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.sup_insert, max_comm]
  exact hfold y.length

/-- Per-position Hamming query for `Λ_{x,y}[i]` against the $y$-fast trie of `y` (`excl = ∅`). -/
def queryLambdaHammingPos (σ k lam : ℕ) (x y : List (Fin σ))
    (sorted : Array (ℕ × ℕ)) (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * lam))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) (i : ℕ) : ℕ × ℕ :=
  let redir := buildRedirectTable y.length ∅
  let ball := hammingBall k ((x.drop i).take lam)
  let fast := ball.foldl
    (fun acc z =>
      let qres := queryBestOutside σ lam sorted trie seed redir z
      (max acc.1 (qres.1.map Prod.fst |>.getD 0), acc.2 + qres.2))
    (0, 0)
  if fast.1 ≥ lam then
    let fb := fallbackLambdaHammingPos k x y i
    (fb.1, fast.2 + fb.2)
  else
    fast

/-- Concrete Hamming algorithm computing `Λ_{x,y}` (`main.tex:469-473`). -/
def solveLambdaHamming (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) : LambdaRunResult :=
  let m := y.length
  let W := Nat.clog 2 (σ + 1) * lam
  let wordsY := (List.range m).map fun j => y.drop j
  let sorted := buildSortedPacked σ lam wordsY
  let trie := buildYFastTrie W sorted seed
  let base := max m 2
  let buildSteps := radixSortSteps base (radixPasses m W) m + (2 * m + 1) + trie.buildSteps
  let perPos := (List.range x.length).map fun i =>
    queryLambdaHammingPos σ k lam x y sorted trie seed i
  let extraSpace := max (radixSortSpace base m) (trie.wordSpace + 2 * m + 4)
  ⟨perPos.map Prod.fst, buildSteps + (perPos.map Prod.snd).sum, extraSpace⟩

/-- Complete Hamming algorithm computing `Λ_{x,y}`, `Λ_{y,x}`, `Dist_k(x, y)`, and `LCS_k(x, y)`. -/
@[expose] noncomputable def solveLcsHamming (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) : LcsRunResult :=
  let rXY := solveLambdaHamming σ k lam x y seed
  let rYX := solveLambdaHamming σ k lam y x seed
  let dist := acsDist (fun i => rXY.lambdaArr.getD i 0) (fun j => rYX.lambdaArr.getD j 0)
    (fun i => x.length - i) (fun j => y.length - j) x.length y.length
  let lcs := listMax rXY.lambdaArr
  let postSteps := 3 * (x.length + y.length) + 10
  ⟨rXY.lambdaArr, rYX.lambdaArr, dist, lcs,
    rXY.steps + rYX.steps + postSteps, max rXY.extraSpace rYX.extraSpace + 4⟩

/-- Extra working space projection of `solveLcsHamming`. -/
theorem solveLcsHamming_extraSpace_eq (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    (solveLcsHamming σ k lam x y seed).extraSpace =
      max (solveLambdaHamming σ k lam x y seed).extraSpace
        (solveLambdaHamming σ k lam y x seed).extraSpace + 4 :=
  rfl

/-- Total step-count projection of `solveLcsHamming`. -/
theorem solveLcsHamming_steps_eq (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    (solveLcsHamming σ k lam x y seed).steps =
      (solveLambdaHamming σ k lam x y seed).steps +
        (solveLambdaHamming σ k lam y x seed).steps +
        (3 * (x.length + y.length) + 10) :=
  rfl

/-- Fallback exact Landau–Vishkin scan for `Λ_{x,y}[i]` over all `j < |y|`. -/
def fallbackLambdaEditPos {σ : ℕ} (k : ℕ) (x y : List (Fin σ)) (i : ℕ) : ℕ × ℕ :=
  let v := (List.range y.length).foldl
    (fun acc j => max acc (landauVishkinLcpEdit k (x.drop i) (y.drop j))) 0
  (v, y.length * (landauVishkinLceQueries k * (max x.length y.length + 1)) + 1)

private theorem fallbackLambdaEditPos_spec {σ : ℕ} (k : ℕ) (x y : List (Fin σ)) (i : ℕ) :
    (fallbackLambdaEditPos k x y i).1 = lambdaEdit k x y i := by
  dsimp only [fallbackLambdaEditPos]
  have hfold : ∀ m, (List.range m).foldl
      (fun acc j => max acc (landauVishkinLcpEdit k (x.drop i) (y.drop j))) 0 =
      (Finset.range m).sup fun j => lcpEdit k (x.drop i) (y.drop j) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        landauVishkinLcpEdit_eq, Finset.range_add_one, Finset.sup_insert, max_comm]
  exact hfold y.length

/-- Per-position Edit query for `Λ_{x,y}[i]` against the $y$-fast trie of `y` (`excl = ∅`). -/
def queryLambdaEditPos (σ k lam : ℕ) (x y : List (Fin σ))
    (sorted : Array (ℕ × ℕ)) (trie : StaticYFastTrie (Nat.clog 2 (σ + 1) * (lam + k)))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) (i : ℕ) : ℕ × ℕ :=
  let redir := buildRedirectTable y.length ∅
  let ball := editBall k ((x.drop i).take lam)
  let fast := ball.foldl
    (fun acc nb =>
      let qres := queryBestOutside σ (lam + k) sorted trie seed redir nb.word
      let v := match qres.1 with | some p => p.1 + nb.del - nb.ins | none => 0
      (max acc.1 v, acc.2 + qres.2))
    (0, 0)
  if fast.1 ≥ lam then
    let fb := fallbackLambdaEditPos k x y i
    (fb.1, fast.2 + fb.2)
  else
    fast

/-- Concrete Edit-distance algorithm computing `Λ_{x,y}` (`main.tex:469-473`). -/
def solveLambdaEdit (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) : LambdaRunResult :=
  let m := y.length
  let lam' := lam + k
  let W := Nat.clog 2 (σ + 1) * lam'
  let wordsY := (List.range m).map fun j => y.drop j
  let sorted := buildSortedPacked σ lam' wordsY
  let trie := buildYFastTrie W sorted seed
  let base := max m 2
  let buildSteps := radixSortSteps base (radixPasses m W) m + (2 * m + 1) + trie.buildSteps
  let perPos := (List.range x.length).map fun i =>
    queryLambdaEditPos σ k lam x y sorted trie seed i
  let extraSpace := max (radixSortSpace base m)
    (trie.wordSpace + 2 * m + landauVishkinSpace k + 4)
  ⟨perPos.map Prod.fst, buildSteps + (perPos.map Prod.snd).sum, extraSpace⟩

/-- Complete Edit algorithm computing `Λ_{x,y}`, `Λ_{y,x}`, `Dist_k(x, y)`, and `LCS_k(x, y)`. -/
@[expose] noncomputable def solveLcsEdit (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) : LcsRunResult :=
  let rXY := solveLambdaEdit σ k lam x y seed
  let rYX := solveLambdaEdit σ k lam y x seed
  let dist := acsDist (fun i => rXY.lambdaArr.getD i 0) (fun j => rYX.lambdaArr.getD j 0)
    (fun i => x.length - i) (fun j => y.length - j) x.length y.length
  let lcs := listMax rXY.lambdaArr
  let postSteps := 3 * (x.length + y.length) + 10
  ⟨rXY.lambdaArr, rYX.lambdaArr, dist, lcs,
    rXY.steps + rYX.steps + postSteps, max rXY.extraSpace rYX.extraSpace + 4⟩

/-- Extra working space projection of `solveLcsEdit`. -/
theorem solveLcsEdit_extraSpace_eq (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    (solveLcsEdit σ k lam x y seed).extraSpace =
      max (solveLambdaEdit σ k lam x y seed).extraSpace
        (solveLambdaEdit σ k lam y x seed).extraSpace + 4 :=
  rfl

/-- Total step-count projection of `solveLcsEdit`. -/
theorem solveLcsEdit_steps_eq (σ k lam : ℕ) (x y : List (Fin σ))
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    (solveLcsEdit σ k lam x y seed).steps =
      (solveLambdaEdit σ k lam x y seed).steps +
        (solveLambdaEdit σ k lam y x seed).steps +
        (3 * (x.length + y.length) + 10) :=
  rfl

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

private theorem queryLambdaHammingPos_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x y : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) (i : ℕ) :
    let wordsY := (List.range y.length).map fun j => y.drop j
    let sorted := buildSortedPacked σ lam wordsY
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
    let res := queryLambdaHammingPos σ k lam x y sorted trie seed i
    res.1 = lambdaHamming k x y i ∧
      res.2 = ((hammingBall k ((x.drop i).take lam)).map fun z =>
          (queryBestOutside σ lam sorted trie seed (buildRedirectTable y.length ∅) z).2).sum +
        if lam ≤ lambdaHamming k x y i then y.length * (max x.length y.length + 1) + 1 else 0 := by
  dsimp only
  let wordsY := (List.range y.length).map fun j => y.drop j
  have hwords_len : wordsY.length = y.length := by simp [wordsY]
  have hwords_getD : ∀ j, j < y.length → wordsY.getD j [] = y.drop j := by
    intro j hj
    have hj' : j < wordsY.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    simp [wordsY]
  let sorted := buildSortedPacked σ lam wordsY
  let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam) sorted seed
  set redir := buildRedirectTable y.length ∅
  have hredir_eq : redir = buildRedirectTable wordsY.length ∅ := by rw [hwords_len]
  set ball := hammingBall k ((x.drop i).take lam)
  let val (z : List (Fin σ)) : ℕ :=
    ((queryBestOutside σ lam sorted trie seed redir z).1.map Prod.fst).getD 0
  let cost (z : List (Fin σ)) : ℕ :=
    (queryBestOutside σ lam sorted trie seed redir z).2
  have hfold := foldl_max_steps_spec val cost ball (0, 0)
  set fast := ball.foldl (fun acc z => (max acc.1 (val z), acc.2 + cost z)) (0, 0)
  have hfast_le : fast.1 ≤ lambdaHamming k x y i := by
    refine hfold.1 (lambdaHamming k x y i) (Nat.zero_le _) fun z hz => ?_
    dsimp only [val]
    cases hq : (queryBestOutside σ lam sorted trie seed redir z).1 with
    | none => simp
    | some p =>
      simp only [Option.map_some, Option.getD_some]
      have hqsp := queryBestOutside_spec hσ hlam wordsY seed ∅ z
      obtain ⟨hj_w, _, hp_eq⟩ := hqsp.1 p.1 p.2 (by simpa [hredir_eq] using hq)
      have hj_lt : p.2 < y.length := by omega
      have hzm := (mem_hammingBall_iff k ((x.drop i).take lam) z).mp hz
      have hp_le : p.1 ≤ lcpHamming k (x.drop i) (y.drop p.2) := by
        rw [hp_eq, hwords_getD p.2 hj_lt]
        set m := min (List.lcpLen z (y.drop p.2)) lam
        have hm_lcp : m ≤ List.lcpLen z (y.drop p.2) := min_le_left _ _
        have hm_lam : m ≤ lam := min_le_right _ _
        have hzw := List.le_lcpLen_iff.mp hm_lcp
        rw [le_lcpHamming_iff]
        have hm_xi : m ≤ (x.drop i).length := by
          have : m ≤ ((x.drop i).take lam).length := by omega
          simp only [List.length_take] at this; omega
        refine ⟨hm_xi, hzw.2.1, ?_⟩
        rw [← hzw.2.2]
        have htk : (x.drop i).take m = ((x.drop i).take lam).take m := by
          rw [List.take_take, Nat.min_eq_left hm_lam]
        rw [htk]
        exact (hammingPrefixCount_take_le _ _ m).trans hzm.2
      exact hp_le.trans (Finset.le_sup (f := fun j => lcpHamming k (x.drop i) (y.drop j))
        (Finset.mem_range.mpr hj_lt))
  have hfast_ge : min (lambdaHamming k x y i) lam ≤ fast.1 := by
    set m := min (lambdaHamming k x y i) lam
    by_cases hm0 : m = 0
    · rw [hm0]; exact Nat.zero_le _
    · obtain ⟨j, hj_lt, hm_le⟩ :=
        (le_lambdaHamming_iff (by omega : 1 ≤ m)).mp (min_le_left _ _)
      have hm_lam : m ≤ lam := min_le_right _ _
      have hlcp := le_lcpHamming_iff.mp hm_le
      have hlen_xi : m ≤ x.length - i := by simpa [List.length_drop] using hlcp.1
      have hlen_yj : m ≤ y.length - j := by simpa [List.length_drop] using hlcp.2.1
      set u₀ := (x.drop i).take lam
      set z := (y.drop j).take m ++ u₀.drop m
      have hz_len : z.length = u₀.length := by
        simp only [z, u₀, List.length_append, List.length_take, List.length_drop]; omega
      have hz_ham : hammingPrefixCount u₀ z ≤ k := by
        have hu_split : u₀ = u₀.take m ++ u₀.drop m := (List.take_append_drop m u₀).symm
        have hlen_eq : (u₀.take m).length = ((y.drop j).take m).length := by
          simp only [u₀, List.length_take, List.length_drop]; omega
        rw [hu_split]; dsimp only [z]
        rw [hammingPrefixCount_append_of_length_eq hlen_eq, hammingPrefixCount_self, Nat.add_zero]
        have hu_tk : u₀.take m = (x.drop i).take m := by
          simp only [u₀, List.take_take, Nat.min_eq_left hm_lam]
        rw [hu_tk]; exact hlcp.2.2
      have hz_mem : z ∈ ball := (mem_hammingBall_iff k u₀ z).mpr ⟨hz_len, hz_ham⟩
      have hqsp := queryBestOutside_spec hσ hlam wordsY seed ∅ z
      obtain ⟨p, bestJ, hqeq, hple⟩ := hqsp.2 j (by omega) (Finset.notMem_empty _)
      rw [hwords_getD j hj_lt] at hple
      have hm_lcpz : m ≤ List.lcpLen z (y.drop j) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp only [z, List.length_append, List.length_take]; omega, hlcp.2.1, ?_⟩
        dsimp only [z]
        rw [List.take_append_of_le_length (by simp only [List.length_take]; omega),
          List.take_take, Nat.min_self]
      have hm_p : m ≤ p := (le_min hm_lcpz hm_lam).trans hple
      have hval_z : val z = p := by
        have hqeq' : (queryBestOutside σ lam sorted trie seed redir z).1 = some (p, bestJ) := by
          simpa [hredir_eq] using hqeq
        simp [val, hqeq']
      exact hm_p.trans (hval_z ▸ hfold.2.1 z hz_mem)
  have hge_iff : fast.1 ≥ lam ↔ lam ≤ lambdaHamming k x y i := by omega
  have hq_eq : queryLambdaHammingPos σ k lam x y sorted trie seed i =
      if fast.1 ≥ lam then ((fallbackLambdaHammingPos k x y i).1,
        fast.2 + (fallbackLambdaHammingPos k x y i).2)
      else fast := rfl
  rw [hq_eq]
  by_cases hbig : fast.1 ≥ lam
  · have hlam_big : lam ≤ lambdaHamming k x y i := hge_iff.mp hbig
    simp only [hbig, hlam_big, ↓reduceIte]
    refine ⟨fallbackLambdaHammingPos_spec k x y i, ?_⟩
    have hfb : (fallbackLambdaHammingPos k x y i).2 =
        y.length * (max x.length y.length + 1) + 1 := rfl
    rw [hfb, hfold.2.2, Nat.zero_add]
  · have hlam_lt : ¬ lam ≤ lambdaHamming k x y i := fun h => hbig (hge_iff.mpr h)
    simp only [hbig, hlam_lt, ↓reduceIte, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    rw [hfold.2.2, Nat.zero_add]

private theorem queryLambdaEditPos_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x y : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) (i : ℕ) :
    let lam' := lam + k
    let wordsY := (List.range y.length).map fun j => y.drop j
    let sorted := buildSortedPacked σ lam' wordsY
    let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
    let res := queryLambdaEditPos σ k lam x y sorted trie seed i
    res.1 = lambdaEdit k x y i ∧
      res.2 = ((editBall k ((x.drop i).take lam)).map fun nb =>
          (queryBestOutside σ lam' sorted trie seed
            (buildRedirectTable y.length ∅) nb.word).2).sum +
        if lam ≤ lambdaEdit k x y i then
          y.length * (landauVishkinLceQueries k * (max x.length y.length + 1)) + 1
        else 0 := by
  dsimp only
  let lam' := lam + k
  have hlam' : 1 ≤ lam' := by omega
  let wordsY := (List.range y.length).map fun j => y.drop j
  have hwords_len : wordsY.length = y.length := by simp [wordsY]
  have hwords_getD : ∀ j, j < y.length → wordsY.getD j [] = y.drop j := by
    intro j hj
    have hj' : j < wordsY.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    simp [wordsY]
  let sorted := buildSortedPacked σ lam' wordsY
  let trie := buildYFastTrie (Nat.clog 2 (σ + 1) * lam') sorted seed
  set redir := buildRedirectTable y.length ∅
  have hredir_eq : redir = buildRedirectTable wordsY.length ∅ := by rw [hwords_len]
  set ball := editBall k ((x.drop i).take lam)
  let val (nb : EditNeighbor σ) : ℕ :=
    match (queryBestOutside σ lam' sorted trie seed redir nb.word).1 with
    | some p => p.1 + nb.del - nb.ins
    | none => 0
  let cost (nb : EditNeighbor σ) : ℕ :=
    (queryBestOutside σ lam' sorted trie seed redir nb.word).2
  have hfold := foldl_max_steps_spec val cost ball (0, 0)
  set fast := ball.foldl (fun acc nb => (max acc.1 (val nb), acc.2 + cost nb)) (0, 0)
  have hfast_le : fast.1 ≤ lambdaEdit k x y i := by
    refine hfold.1 (lambdaEdit k x y i) (Nat.zero_le _) fun nb hnb => ?_
    dsimp only [val]
    cases hq : (queryBestOutside σ lam' sorted trie seed redir nb.word).1 with
    | none => simp
    | some q0 =>
      have hqsp := queryBestOutside_spec hσ hlam' wordsY seed ∅ nb.word
      obtain ⟨hj_w, _, hq0_eq⟩ := hqsp.1 q0.1 q0.2 (by simpa [hredir_eq] using hq)
      have hj_lt : q0.2 < y.length := by omega
      have hq0_lcp : q0.1 ≤ List.lcpLen nb.word (y.drop q0.2) := by
        rw [hq0_eq, hwords_getD q0.2 hj_lt]; exact min_le_left _ _
      have hpre := List.le_lcpLen_iff.mp hq0_lcp
      have htk_eq : (x.drop i).take lam = (x.drop i).take (min lam (x.drop i).length) := by
        by_cases hle : lam ≤ (x.drop i).length
        · rw [Nat.min_eq_left hle]
        · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.take_length]
      have hnb' : nb ∈ editBall k ((x.drop i).take (min lam (x.drop i).length)) := by
        rwa [← htk_eq]
      have hrec := editBall_recovery_sound (min_le_right lam (x.drop i).length) hnb'
        hpre.1 hpre.2.1 hpre.2.2
      exact hrec.trans (Finset.le_sup (f := fun j => lcpEdit k (x.drop i) (y.drop j))
        (Finset.mem_range.mpr hj_lt))
  have hfast_ge : min (lambdaEdit k x y i) lam ≤ fast.1 := by
    set m := min (lambdaEdit k x y i) lam
    by_cases hm0 : m = 0
    · rw [hm0]; exact Nat.zero_le _
    · obtain ⟨j, hj_lt, hm_le⟩ :=
        (le_lambdaEdit_iff (by omega : 1 ≤ m)).mp (min_le_left _ _)
      have hm_lam : m ≤ lam := min_le_right _ _
      obtain ⟨nb, hnb, hrec_ge⟩ := editBall_complete hm_lam hm_le
      have hlen_nb : nb.word.length ≤ lam' := by
        have h1 := editBall_word_length_le hnb
        simp only [List.length_take] at h1; omega
      have hqsp := queryBestOutside_spec hσ hlam' wordsY seed ∅ nb.word
      obtain ⟨p, bestJ, hqeq, hple⟩ := hqsp.2 j (by omega) (Finset.notMem_empty _)
      rw [hwords_getD j hj_lt] at hple
      have hmin_le_p : min (List.lcpLen nb.word (y.drop j)) nb.word.length ≤ p :=
        (min_le_min_left _ hlen_nb).trans hple
      have hqeq' : (queryBestOutside σ lam' sorted trie seed redir nb.word).1 =
          some (p, bestJ) := by
        simpa [hredir_eq] using hqeq
      have hval_nb : val nb = p + nb.del - nb.ins := by simp [val, hqeq']
      have hle_fast : val nb ≤ fast.1 := hfold.2.1 nb hnb
      omega
  have hge_iff : fast.1 ≥ lam ↔ lam ≤ lambdaEdit k x y i := by omega
  have hq_eq : queryLambdaEditPos σ k lam x y sorted trie seed i =
      if fast.1 ≥ lam then ((fallbackLambdaEditPos k x y i).1,
        fast.2 + (fallbackLambdaEditPos k x y i).2)
      else fast := rfl
  rw [hq_eq]
  by_cases hbig : fast.1 ≥ lam
  · have hlam_big : lam ≤ lambdaEdit k x y i := hge_iff.mp hbig
    simp only [hbig, hlam_big, ↓reduceIte]
    refine ⟨fallbackLambdaEditPos_spec k x y i, ?_⟩
    have hfb : (fallbackLambdaEditPos k x y i).2 =
        y.length * (landauVishkinLceQueries k * (max x.length y.length + 1)) + 1 := rfl
    rw [hfb, hfold.2.2, Nat.zero_add]
  · have hlam_lt : ¬ lam ≤ lambdaEdit k x y i := fun h => hbig (hge_iff.mpr h)
    simp only [hbig, hlam_lt, ↓reduceIte, Nat.add_zero]
    refine ⟨by omega, ?_⟩
    rw [hfold.2.2, Nat.zero_add]

/-- Deterministic exactness of `solveLambdaHamming`. -/
theorem solveLambdaHamming_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x y : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let r := solveLambdaHamming σ k lam x y seed
    ∃ hlen : r.lambdaArr.length = x.length,
      ∀ i (hi : i < x.length), r.lambdaArr[i]'(hlen ▸ hi) = lambdaHamming k x y i := by
  refine ⟨by simp [solveLambdaHamming], fun i hi => ?_⟩
  simp only [solveLambdaHamming, List.getElem_map, List.getElem_range]
  exact (queryLambdaHammingPos_spec (k := k) hσ hlam x y seed i).1

/-- Deterministic exactness of `solveLambdaEdit`. -/
theorem solveLambdaEdit_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x y : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let r := solveLambdaEdit σ k lam x y seed
    ∃ hlen : r.lambdaArr.length = x.length,
      ∀ i (hi : i < x.length), r.lambdaArr[i]'(hlen ▸ hi) = lambdaEdit k x y i := by
  refine ⟨by simp [solveLambdaEdit], fun i hi => ?_⟩
  simp only [solveLambdaEdit, List.getElem_map, List.getElem_range]
  exact (queryLambdaEditPos_spec (k := k) hσ hlam x y seed i).1

/-- Deterministic exactness of `solveLcsHamming` for `Λ_{x,y}`, `Λ_{y,x}`, `Dist_k(x, y)`,
and `LCS_k(x, y)`. -/
theorem solveLcsHamming_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x y : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let r := solveLcsHamming σ k lam x y seed
    (∃ h1 : r.lamXY.length = x.length,
      ∀ i (hi : i < x.length), r.lamXY[i]'(h1 ▸ hi) = lambdaHamming k x y i) ∧
    (∃ h2 : r.lamYX.length = y.length,
      ∀ j (hj : j < y.length), r.lamYX[j]'(h2 ▸ hj) = lambdaHamming k y x j) ∧
    r.dist = acsDist (lambdaHamming k x y) (lambdaHamming k y x)
      (lambdaHamming k x x) (lambdaHamming k y y) x.length y.length ∧
    r.lcs = lcsWithErrors (lambdaHamming k x y) x.length := by
  obtain ⟨h1, hxy⟩ := solveLambdaHamming_spec (k := k) hσ hlam x y seed
  obtain ⟨h2, hyx⟩ := solveLambdaHamming_spec (k := k) hσ hlam y x seed
  have hgetXY : ∀ i < x.length,
      (solveLambdaHamming σ k lam x y seed).lambdaArr.getD i 0 = lambdaHamming k x y i := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h1 ▸ hi)]
    exact hxy i hi
  have hgetYX : ∀ j < y.length,
      (solveLambdaHamming σ k lam y x seed).lambdaArr.getD j 0 = lambdaHamming k y x j := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h2 ▸ hj)]
    exact hyx j hj
  refine ⟨⟨h1, hxy⟩, ⟨h2, hyx⟩, ?_, ?_⟩
  · exact acsDist_congr hgetXY hgetYX (fun i hi => (lambdaHamming_self hi).symm)
      (fun j hj => (lambdaHamming_self hj).symm)
  · dsimp only [solveLcsHamming]
    rw [listMax_eq_sup, h1]
    exact lcsWithErrors_congr hgetXY

/-- Deterministic exactness of `solveLcsEdit` for `Λ_{x,y}`, `Λ_{y,x}`, `Dist_k(x, y)`,
and `LCS_k(x, y)`. -/
theorem solveLcsEdit_spec {σ k lam : ℕ} (hσ : 1 ≤ σ) (hlam : 1 ≤ lam)
    (x y : List (Fin σ)) (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let r := solveLcsEdit σ k lam x y seed
    (∃ h1 : r.lamXY.length = x.length,
      ∀ i (hi : i < x.length), r.lamXY[i]'(h1 ▸ hi) = lambdaEdit k x y i) ∧
    (∃ h2 : r.lamYX.length = y.length,
      ∀ j (hj : j < y.length), r.lamYX[j]'(h2 ▸ hj) = lambdaEdit k y x j) ∧
    r.dist = acsDist (lambdaEdit k x y) (lambdaEdit k y x)
      (lambdaEdit k x x) (lambdaEdit k y y) x.length y.length ∧
    r.lcs = lcsWithErrors (lambdaEdit k x y) x.length := by
  obtain ⟨h1, hxy⟩ := solveLambdaEdit_spec (k := k) hσ hlam x y seed
  obtain ⟨h2, hyx⟩ := solveLambdaEdit_spec (k := k) hσ hlam y x seed
  have hgetXY : ∀ i < x.length,
      (solveLambdaEdit σ k lam x y seed).lambdaArr.getD i 0 = lambdaEdit k x y i := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h1 ▸ hi)]
    exact hxy i hi
  have hgetYX : ∀ j < y.length,
      (solveLambdaEdit σ k lam y x seed).lambdaArr.getD j 0 = lambdaEdit k y x j := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h2 ▸ hj)]
    exact hyx j hj
  refine ⟨⟨h1, hxy⟩, ⟨h2, hyx⟩, ?_, ?_⟩
  · exact acsDist_congr hgetXY hgetYX (fun i hi => (lambdaEdit_self hi).symm)
      (fun j hj => (lambdaEdit_self hj).symm)
  · dsimp only [solveLcsEdit]
    rw [listMax_eq_sup, h1]
    exact lcsWithErrors_congr hgetXY

end LambdaAlgorithms

section TwoStringAverageBounds

/-- Number of suffix pairs `(i, j) ∈ [0, nx) × [0, ny)` between two independent strings with
edit `k`-error LCP at least `m`. -/
def longIndepPairsEdit {σ nx ny : ℕ} (k m : ℕ) (xy : Fin (nx + ny) → Fin σ) : ℕ :=
  let x := (toWord xy).take nx
  let y := (toWord xy).drop nx
  ((Finset.range nx ×ˢ Finset.range ny).filter fun p =>
    m ≤ lcpEdit k (x.drop p.1) (y.drop p.2)).card

/-- Number of suffix pairs `(j, i) ∈ [0, ny) × [0, nx)` in the reverse direction `(y, x)` with
edit `k`-error LCP at least `m`. -/
def longIndepPairsEditRev {σ nx ny : ℕ} (k m : ℕ) (xy : Fin (nx + ny) → Fin σ) : ℕ :=
  let x := (toWord xy).take nx
  let y := (toWord xy).drop nx
  ((Finset.range ny ×ˢ Finset.range nx).filter fun p =>
    m ≤ lcpEdit k (y.drop p.1) (x.drop p.2)).card

/-- Coordinate-swap bijection on `Fin (nx + ny) → Fin σ` exchanging `(x, y)` with `(y, x)`. -/
private def swapXY {σ nx ny : ℕ} (xy : Fin (nx + ny) → Fin σ) : Fin (ny + nx) → Fin σ :=
  fun idx =>
    if h : idx.val < ny then xy ⟨nx + idx.val, by omega⟩
    else xy ⟨idx.val - ny, by omega⟩

private theorem toWord_swapXY {σ nx ny : ℕ} (xy : Fin (nx + ny) → Fin σ) :
    (toWord (swapXY xy)).take ny = (toWord xy).drop nx ∧
    (toWord (swapXY xy)).drop ny = (toWord xy).take nx := by
  constructor
  · refine List.ext_getElem (by simp [length_toWord]) fun t ht1 _ => ?_
    have ht : t < ny := by
      simp only [List.length_take, length_toWord, Nat.min_eq_left (Nat.le_add_right ny nx)] at ht1
      exact ht1
    simp only [List.getElem_take, List.getElem_drop, getElem_toWord, swapXY, ht,
      ↓reduceDIte]
  · refine List.ext_getElem (by simp [length_toWord]) fun t ht1 _ => ?_
    have ht : t < nx := by
      simp only [List.length_drop, length_toWord, Nat.add_sub_cancel_left] at ht1
      exact ht1
    have hnot : ¬ (ny + t < ny) := by omega
    simp only [List.getElem_take, List.getElem_drop, getElem_toWord, swapXY, hnot,
      ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)

private theorem prob_lcpEdit_indep_rev_ge_le {σ nx ny k m j i : ℕ} [NeZero σ] (hσ : 1 < σ)
    (hj : j < ny) (hi : i < nx) (hkm : k ≤ m) :
    stringProb σ (nx + ny) (fun xy =>
        let x := (toWord xy).take nx
        let y := (toWord xy).drop nx
        m ≤ lcpEdit k (y.drop j) (x.drop i)) ≤
      (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)) := by
  have heq : stringProb σ (nx + ny) (fun xy =>
        let x := (toWord xy).take nx
        let y := (toWord xy).drop nx
        m ≤ lcpEdit k (y.drop j) (x.drop i)) =
      stringProb σ (ny + nx) (fun yx =>
        let y := (toWord yx).take ny
        let x := (toWord yx).drop ny
        m ≤ lcpEdit k (y.drop j) (x.drop i)) := by
    rw [stringProb_eq_card_div, stringProb_eq_card_div]
    congr 1
    · norm_cast
      refine Finset.card_bij (fun xy _ => swapXY xy) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        obtain ⟨h1, h2⟩ := toWord_swapXY xy
        rwa [h1, h2]
      · intro a _ b _ hEq
        funext idx
        by_cases h1 : idx.val < nx
        · have := congrFun hEq ⟨ny + idx.val, by omega⟩
          have hn : ¬ (ny + idx.val < ny) := by omega
          simp only [swapXY, hn, ↓reduceDIte] at this
          simpa [show ny + idx.val - ny = idx.val by omega] using this
        · have := congrFun hEq ⟨idx.val - nx, by omega⟩
          have hl : idx.val - nx < ny := by omega
          simp only [swapXY, hl, ↓reduceDIte] at this
          simpa [show nx + (idx.val - nx) = idx.val by omega] using this
      · intro yx hyx
        refine ⟨swapXY yx, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyx ⊢
          obtain ⟨h1, h2⟩ := toWord_swapXY yx
          rwa [h1, h2]
        · funext idx
          by_cases h1 : idx.val < ny
          · simp only [swapXY, h1, ↓reduceDIte, show ¬ (nx + idx.val < nx) by omega]
            congr 1; exact Fin.ext (by dsimp; omega)
          · simp only [swapXY, h1, ↓reduceDIte, show idx.val - ny < nx by omega]
            congr 1; exact Fin.ext (by dsimp; omega)
    · rw [Nat.add_comm]
  rw [heq]
  exact prob_lcpEdit_indep_ge_le hσ hj hi hkm

/-- Expected number of long independent edit-distance pairs decays as `4 / n^d` in both
directions (`x` vs `y` and `y` vs `x`). -/
theorem expected_longIndepPairs_edit_both_decay {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) (d : ℕ) :
    ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n nx ny k : ℕ}, 4 ≤ n → nx ≤ n → ny ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let m₀ := Nat.ceil (α * Real.logb σ n)
        stringExpect σ (nx + ny)
            (fun xy => (longIndepPairsEdit (nx := nx) (ny := ny) k m₀ xy : ℝ)) ≤
          4 / ((n : ℝ) ^ d) ∧
        stringExpect σ (nx + ny)
            (fun xy => (longIndepPairsEditRev (nx := nx) (ny := ny) k m₀ xy : ℝ)) ≤
          4 / ((n : ℝ) ^ d) := by
  have htail := tail_sum_edit_bound hσ d
  refine ⟨((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1, htail.1, ?_⟩
  intro n nx ny k hn hnx hny hk hk_le
  dsimp only
  obtain ⟨h6k, hsum⟩ := htail.2 hn hk hk_le
  set m₀ := Nat.ceil ((((3 * (d + 5) + 6 : ℕ) : ℝ) * Real.logb 2 σ + 1) * Real.logb σ n)
  have hcard_le : ((Finset.range nx ×ˢ Finset.range ny).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have : nx * ny ≤ n * n := Nat.mul_le_mul hnx hny
    have hR : ((nx * ny : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    simpa [sq] using hR
  have hcard_rev : ((Finset.range ny ×ˢ Finset.range nx).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have : ny * nx ≤ n * n := Nat.mul_le_mul hny hnx
    have hR : ((ny * nx : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    simpa [sq] using hR
  constructor
  · rw [show (fun xy : Fin (nx + ny) → Fin σ =>
        (longIndepPairsEdit (nx := nx) (ny := ny) k m₀ xy : ℝ)) =
        fun xy => (((Finset.range nx ×ˢ Finset.range ny).filter fun p =>
          m₀ ≤ lcpEdit k (((toWord xy).take nx).drop p.1) (((toWord xy).drop nx).drop p.2)).card :
          ℝ) from rfl,
      stringExpect_sum_indicators]
    by_cases hm₀ : m₀ ≤ n
    · have hsingle : (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) ≤
          4 / ((n : ℝ) ^ d) :=
        (Finset.single_le_sum (f := fun m =>
          (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)))
          (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hm₀⟩)).trans hsum
      calc
        ∑ p ∈ Finset.range nx ×ˢ Finset.range ny, stringProb σ (nx + ny)
            (fun xy => m₀ ≤ lcpEdit k (((toWord xy).take nx).drop p.1)
              (((toWord xy).drop nx).drop p.2))
            ≤ ∑ _p ∈ Finset.range nx ×ˢ Finset.range ny,
                (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpr := Finset.mem_product.mp hp
              exact prob_lcpEdit_indep_ge_le (by omega) (Finset.mem_range.mp hpr.1)
                (Finset.mem_range.mp hpr.2) (by omega)
        _ = ((Finset.range nx ×ˢ Finset.range ny).card : ℝ) *
              ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by gcongr
        _ = (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by ring
        _ ≤ 4 / ((n : ℝ) ^ d) := hsingle
    · have hzero : ∀ p ∈ Finset.range nx ×ˢ Finset.range ny, stringProb σ (nx + ny)
          (fun xy => m₀ ≤ lcpEdit k (((toWord xy).take nx).drop p.1)
            (((toWord xy).drop nx).drop p.2)) = 0 := by
        intro p _
        rw [stringProb_eq_card_div]
        have hemp : (Finset.univ.filter fun xy : Fin (nx + ny) → Fin σ =>
            m₀ ≤ lcpEdit k (((toWord xy).take nx).drop p.1)
              (((toWord xy).drop nx).drop p.2)) = ∅ := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          have hle := lcpEdit_le_length_left k (((toWord xy).take nx).drop p.1)
            (((toWord xy).drop nx).drop p.2)
          simp only [List.length_drop, List.length_take, length_toWord] at hle
          omega
        rw [hemp]; simp
      rw [Finset.sum_eq_zero hzero]; positivity
  · rw [show (fun xy : Fin (nx + ny) → Fin σ =>
        (longIndepPairsEditRev (nx := nx) (ny := ny) k m₀ xy : ℝ)) =
        fun xy => (((Finset.range ny ×ˢ Finset.range nx).filter fun p =>
          m₀ ≤ lcpEdit k (((toWord xy).drop nx).drop p.1) (((toWord xy).take nx).drop p.2)).card :
          ℝ) from rfl,
      stringExpect_sum_indicators]
    by_cases hm₀ : m₀ ≤ n
    · have hsingle : (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) ≤
          4 / ((n : ℝ) ^ d) :=
        (Finset.single_le_sum (f := fun m =>
          (n : ℝ) ^ 2 * (m.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m - k)))
          (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hm₀⟩)).trans hsum
      calc
        ∑ p ∈ Finset.range ny ×ˢ Finset.range nx, stringProb σ (nx + ny)
            (fun xy => m₀ ≤ lcpEdit k (((toWord xy).drop nx).drop p.1)
              (((toWord xy).take nx).drop p.2))
            ≤ ∑ _p ∈ Finset.range ny ×ˢ Finset.range nx,
                (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpr := Finset.mem_product.mp hp
              exact prob_lcpEdit_indep_rev_ge_le (by omega) (Finset.mem_range.mp hpr.1)
                (Finset.mem_range.mp hpr.2) (by omega)
        _ = ((Finset.range ny ×ˢ Finset.range nx).card : ℝ) *
              ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * ((m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k))) := by gcongr
        _ = (n : ℝ) ^ 2 * (m₀.choose k : ℝ) * (3 : ℝ) ^ k / ((σ : ℝ) ^ (m₀ - k)) := by ring
        _ ≤ 4 / ((n : ℝ) ^ d) := hsingle
    · have hzero : ∀ p ∈ Finset.range ny ×ˢ Finset.range nx, stringProb σ (nx + ny)
          (fun xy => m₀ ≤ lcpEdit k (((toWord xy).drop nx).drop p.1)
            (((toWord xy).take nx).drop p.2)) = 0 := by
        intro p _
        rw [stringProb_eq_card_div]
        have hemp : (Finset.univ.filter fun xy : Fin (nx + ny) → Fin σ =>
            m₀ ≤ lcpEdit k (((toWord xy).drop nx).drop p.1)
              (((toWord xy).take nx).drop p.2)) = ∅ := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h
          have hle := lcpEdit_le_length_left k (((toWord xy).drop nx).drop p.1)
            (((toWord xy).take nx).drop p.2)
          simp only [List.length_drop, length_toWord] at hle
          omega
        rw [hemp]; simp
      rw [Finset.sum_eq_zero hzero]; positivity

/-- Number of positions with `λ_k^{edit} ≥ lam` is bounded by `longIndepPairsEdit` in each
direction. -/
theorem card_long_lambdaEdit_le {σ nx ny : ℕ} {k lam : ℕ} (hlam : 1 ≤ lam)
    (xy : Fin (nx + ny) → Fin σ) :
    let x := (toWord xy).take nx
    let y := (toWord xy).drop nx
    ((Finset.range nx).filter fun i => lam ≤ lambdaEdit k x y i).card ≤
      longIndepPairsEdit (nx := nx) (ny := ny) k lam xy ∧
    ((Finset.range ny).filter fun j => lam ≤ lambdaEdit k y x j).card ≤
      longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy := by
  dsimp only
  set x := (toWord xy).take nx
  set y := (toWord xy).drop nx
  have hx_len : x.length = nx := by simp [x, length_toWord]
  have hy_len : y.length = ny := by simp [y, length_toWord]
  constructor
  · let S := (Finset.range nx).filter fun i => lam ≤ lambdaEdit k x y i
    let P := (Finset.range nx ×ˢ Finset.range ny).filter fun p =>
      lam ≤ lcpEdit k (x.drop p.1) (y.drop p.2)
    have hsub : S ⊆ P.image Prod.fst := by
      intro i hi
      have hi_lt : i < nx := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hlam_le : lam ≤ lambdaEdit k x y i := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj_lt_y, hij_ge⟩ := (le_lambdaEdit_iff hlam).mp hlam_le
      have hj_lt : j < ny := by omega
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩,
          hij_ge⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · let S := (Finset.range ny).filter fun j => lam ≤ lambdaEdit k y x j
    let P := (Finset.range ny ×ˢ Finset.range nx).filter fun p =>
      lam ≤ lcpEdit k (y.drop p.1) (x.drop p.2)
    have hsub : S ⊆ P.image Prod.fst := by
      intro j hj
      have hj_lt : j < ny := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hlam_le : lam ≤ lambdaEdit k y x j := (Finset.mem_filter.mp hj).2
      obtain ⟨i, hi_lt_x, hji_ge⟩ := (le_lambdaEdit_iff hlam).mp hlam_le
      have hi_lt : i < nx := by omega
      exact Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt, Finset.mem_range.mpr hi_lt⟩,
          hji_ge⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Number of positions with `λ_k^{Hamming} ≥ lam` is bounded by `longIndepPairsEdit` in each
direction. -/
theorem card_long_lambdaHamming_le {σ nx ny : ℕ} {k lam : ℕ} (hlam : 1 ≤ lam)
    (xy : Fin (nx + ny) → Fin σ) :
    let x := (toWord xy).take nx
    let y := (toWord xy).drop nx
    ((Finset.range nx).filter fun i => lam ≤ lambdaHamming k x y i).card ≤
      longIndepPairsEdit (nx := nx) (ny := ny) k lam xy ∧
    ((Finset.range ny).filter fun j => lam ≤ lambdaHamming k y x j).card ≤
      longIndepPairsEditRev (nx := nx) (ny := ny) k lam xy := by
  have hle : ∀ u v : List (Fin σ), ∀ i, lambdaHamming k u v i ≤ lambdaEdit k u v i := by
    intro u v i
    exact lambdaHamming_le_iff.mpr fun j hj =>
      (lcpHamming_le_lcpEdit k _ _).trans (le_lambdaEdit_of_lt hj)
  have he := card_long_lambdaEdit_le (k := k) hlam xy
  refine ⟨(Finset.card_le_card fun i hi => ?_).trans he.1,
    (Finset.card_le_card fun j hj => ?_).trans he.2⟩
  · have hm := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans (hle _ _ i)⟩
  · have hm := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2.trans (hle _ _ j)⟩

/-- Elementary bound: for `n ≥ 4`, `Real.logb 2 n ≤ 4 * Real.sqrt n` (via `Nat.lt_two_pow_self`). -/
theorem logb_two_le_four_sqrt {n : ℕ} (hn : 4 ≤ n) :
    Real.logb 2 n ≤ 4 * Real.sqrt n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
    have : Real.sqrt (4 : ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt hn4
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hpos : 0 < Real.sqrt n := by linarith
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h1 : Real.logb 2 n = 2 * Real.logb 2 (Real.sqrt n) := by
    conv_lhs => rw [← hsq]
    rw [Real.logb_mul hpos.ne' hpos.ne']; ring
  set u := Nat.ceil (Real.sqrt n)
  have hle_u : Real.sqrt n ≤ (u : ℝ) := Nat.le_ceil _
  have hu_lt : (u : ℝ) < (2 : ℝ) ^ u := by exact_mod_cast Nat.lt_two_pow_self (n := u)
  have hlog_lt : Real.logb 2 (Real.sqrt n) < (u : ℝ) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) hpos (lt_of_le_of_lt hle_u hu_lt)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hu_le : (u : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one hpos.le
  linarith

/-- Radix-sort linear step bound for any array of length `m ≤ n` (`4 ≤ n`) and
`W ≤ CW * log_2 n`. -/
theorem radixSortSteps_le_linear {n m W : ℕ} {CW : ℝ} (hn : 4 ≤ n) (hmn : m ≤ n) (hCW : 1 ≤ CW)
    (hW_le : (W : ℝ) ≤ CW * Real.logb 2 n) :
    (radixSortSteps (max m 2) (radixPasses m W) m : ℝ) ≤
      (12 * ((Nat.ceil CW + 1 : ℕ) : ℝ) + 22 * CW + 12) * (n : ℝ) := by
  set b0 := max m 2
  set P0 := Nat.ceil CW + 1
  have hb2 : 2 ≤ b0 := le_max_right _ _
  have hbn : b0 ≤ n := by omega
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hP0_nn : (0 : ℝ) ≤ P0 := by positivity
  have hstep_m : radixSortSteps b0 (radixPasses m W) m ≤
      radixPasses m W * (5 * b0 + 1) + 1 :=
    radixSortSteps_le_of_le (by omega) le_rfl
  by_cases hbig : n ≤ b0 * b0
  · have hpasses_n : radixPasses n W ≤ P0 := radixPasses_le_const hn hW_le
    have hpass_big : radixPasses m W ≤ 2 * P0 :=
      radixPasses_le_two_mul_of_le_sq hn hbig hpasses_n
    have hnat : radixSortSteps b0 (radixPasses m W) m ≤ (2 * P0) * (5 * n + 1) + 1 :=
      hstep_m.trans (Nat.add_le_add_right (Nat.mul_le_mul hpass_big (by omega)) 1)
    have hR : (radixSortSteps b0 (radixPasses m W) m : ℝ) ≤
        (2 * (P0 : ℝ)) * (5 * (n : ℝ) + 1) + 1 := by exact_mod_cast hnat
    have h1 : (2 * (P0 : ℝ)) * (5 * (n : ℝ) + 1) + 1 ≤ (12 * (P0 : ℝ) + 1) * (n : ℝ) := by
      have hP0n : (P0 : ℝ) ≤ (P0 : ℝ) * (n : ℝ) := le_mul_of_one_le_right hP0_nn (by linarith)
      linarith
    have hCWn : (0 : ℝ) ≤ 22 * CW * (n : ℝ) := by positivity
    linarith
  · have hpass_W : radixPasses m W ≤ W + 1 := radixPasses_le_add_one m W
    have hnat : radixSortSteps b0 (radixPasses m W) m ≤ (W + 1) * (5 * b0 + 1) + 1 :=
      hstep_m.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hpass_W) 1)
    have hR : (radixSortSteps b0 (radixPasses m W) m : ℝ) ≤
        ((W : ℝ) + 1) * (5 * (b0 : ℝ) + 1) + 1 := by exact_mod_cast hnat
    have hb_sq : (b0 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : b0 * b0 ≤ n := by omega
      have h1 : ((b0 * b0 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [sq] using h1
    have hb_sqrt : (b0 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ b0)]
      exact Real.sqrt_le_sqrt hb_sq
    have hb_log : (b0 : ℝ) * Real.logb 2 n ≤ 4 * (n : ℝ) := by
      have h1 : (b0 : ℝ) * Real.logb 2 n ≤ Real.sqrt n * (4 * Real.sqrt n) :=
        mul_le_mul hb_sqrt (logb_two_le_four_sqrt hn) (by linarith [two_le_logb_two hn])
          (by positivity)
      have h2 : Real.sqrt n * (4 * Real.sqrt n) = 4 * (n : ℝ) := by
        rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]
      linarith
    have hbW : (b0 : ℝ) * (W : ℝ) ≤ 4 * CW * (n : ℝ) := by
      have h1 : (b0 : ℝ) * (W : ℝ) ≤ (b0 : ℝ) * (CW * Real.logb 2 n) :=
        mul_le_mul_of_nonneg_left hW_le (by positivity)
      have h2 : (b0 : ℝ) * (CW * Real.logb 2 n) = CW * ((b0 : ℝ) * Real.logb 2 n) := by ring
      have h3 : CW * ((b0 : ℝ) * Real.logb 2 n) ≤ CW * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hb_log (by linarith)
      linarith
    have hW_n : (W : ℝ) ≤ CW * (n : ℝ) :=
      hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
    have hb_n : (b0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
    have hP0n : (0 : ℝ) ≤ 12 * (P0 : ℝ) * (n : ℝ) := by positivity
    have hexp : ((W : ℝ) + 1) * (5 * (b0 : ℝ) + 1) + 1 =
        5 * ((b0 : ℝ) * (W : ℝ)) + (W : ℝ) + 5 * (b0 : ℝ) + 2 := by ring
    linarith

/-- Helper: per-direction step and space bound for `solveLambdaEdit`. -/
theorem solveLambdaEdit_dir_bounds {σ k lam n : ℕ} (hσ : 2 ≤ σ) (hn : 4 ≤ n)
    (hlam : 1 ≤ lam) {CW : ℝ} (hCW : 1 ≤ CW) (hk_le : k ≤ n)
    (hW_le : ((Nat.clog 2 (σ + 1) * (lam + k) : ℕ) : ℝ) ≤ CW * Real.logb 2 n)
    (x y : List (Fin σ)) (hx : x.length ≤ n) (hy : y.length ≤ n)
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * (lam + k) - 1))) :
    let lam' := lam + k
    let W := Nat.clog 2 (σ + 1) * lam'
    let r := solveLambdaEdit σ k lam x y seed
    let wordsY := (List.range y.length).map fun j => y.drop j
    let sorted := buildSortedPacked σ lam' wordsY
    let trie := buildYFastTrie W sorted seed
    (r.extraSpace : ℝ) ≤ (25 * CW + 45) * (n : ℝ) ∧
    (r.steps : ℝ) ≤ (12 * ((Nat.ceil CW + 1 : ℕ) : ℝ) + 62 * CW + 55) * (n : ℝ) +
      (((List.range x.length).flatMap fun i =>
        (editBall k ((x.drop i).take lam)).map fun nb =>
          (queryBestOutside σ lam' sorted trie seed
            (buildRedirectTable y.length ∅) nb.word).2).sum :
        ℝ) +
      (((Finset.range x.length).filter fun i => lam ≤ lambdaEdit k x y i).card : ℝ) *
        (7 * (n : ℝ) ^ 4) := by
  dsimp only
  let lam' := lam + k
  let b := Nat.clog 2 (σ + 1)
  have hb : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  let W := b * lam'
  have hW_pos : 1 ≤ W := Nat.mul_pos hb (by omega)
  have hW_le_n : (W : ℝ) ≤ CW * (n : ℝ) :=
    hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
  let wordsY := (List.range y.length).map fun j => y.drop j
  let sorted := buildSortedPacked σ lam' wordsY
  let trie := buildYFastTrie W sorted seed
  have hsorted_sz : sorted.size = y.length := by rw [buildSortedPacked_size]; simp [wordsY]
  have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
    (buildSortedPacked_sorted σ lam' wordsY) seed
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hsp_trie : trie.wordSpace ≤ 20 * n + 25 * W + 28 := by
      have := htrie.2; rw [hsorted_sz] at this
      dsimp only [trie]
      omega
    have hsp_rad : radixSortSpace (max y.length 2) y.length ≤ 3 * n :=
      radixSortSpace_max_le hy (by omega)
    have hlv : landauVishkinSpace k ≤ 2 * n + 1 := landauVishkinSpace_le_of_le hk_le
    have hnat : (solveLambdaEdit σ k lam x y seed).extraSpace ≤ 24 * n + 25 * W + 33 := by
      dsimp only [solveLambdaEdit, W, lam', b]
      dsimp only [trie, sorted, wordsY, W, lam', b] at hsp_trie
      exact max_le (by omega) (by omega)
    have hR : ((solveLambdaEdit σ k lam x y seed).extraSpace : ℝ) ≤
        24 * (n : ℝ) + 25 * (W : ℝ) + 33 := by exact_mod_cast hnat
    linarith
  · have hrad_le := radixSortSteps_le_linear hn hy hCW hW_le
    have hlv_le : (landauVishkinLceQueries k : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have hnat := landauVishkinLceQueries_le_four_sq hk_le hn
      exact_mod_cast hnat
    have hfb_fac : (y.length : ℝ) * ((landauVishkinLceQueries k : ℝ) *
        ((max x.length y.length : ℝ) + 1)) + 1 ≤ 7 * (n : ℝ) ^ 4 := by
      have hyl : (y.length : ℝ) ≤ n := by exact_mod_cast hy
      have hml : (max x.length y.length : ℝ) ≤ n := by exact_mod_cast (max_le hx hy)
      have h1 : (landauVishkinLceQueries k : ℝ) * ((max x.length y.length : ℝ) + 1) ≤
          (4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1) :=
        mul_le_mul hlv_le (by linarith) (by positivity) (by positivity)
      have h2 : (y.length : ℝ) * ((landauVishkinLceQueries k : ℝ) *
          ((max x.length y.length : ℝ) + 1)) ≤ (n : ℝ) * ((4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1)) :=
        mul_le_mul hyl h1 (by positivity) (by positivity)
      have h3 : 4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        rw [show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hn4 (by positivity)
      have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
        have : (4 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn4 4
        linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
      have h5 : (n : ℝ) * ((4 * (n : ℝ) ^ 2) * ((n : ℝ) + 1)) =
          4 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 := by ring
      linarith
    have hsum_nat :
        ((List.range x.length).map fun i =>
          (queryLambdaEditPos σ k lam x y sorted trie seed i).2).sum =
        ((List.range x.length).flatMap fun i =>
          (editBall k ((x.drop i).take lam)).map fun nb =>
            (queryBestOutside σ lam' sorted trie seed
              (buildRedirectTable y.length ∅) nb.word).2).sum +
        ((Finset.range x.length).filter fun i => lam ≤ lambdaEdit k x y i).card *
          (y.length * (landauVishkinLceQueries k * (max x.length y.length + 1)) + 1) := by
      have hlist : ∀ (is : List ℕ),
          (is.map fun i => (queryLambdaEditPos σ k lam x y sorted trie seed i).2).sum =
          (is.flatMap fun i => (editBall k ((x.drop i).take lam)).map fun nb =>
            (queryBestOutside σ lam' sorted trie seed
              (buildRedirectTable y.length ∅) nb.word).2).sum +
          (is.filter fun i => decide (lam ≤ lambdaEdit k x y i)).length *
            (y.length * (landauVishkinLceQueries k * (max x.length y.length + 1)) + 1) := by
        intro is; induction is with
        | nil => simp
        | cons i is ih =>
          have hq := (queryLambdaEditPos_spec (k := k) (by omega) hlam x y seed i).2
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append,
            List.filter_cons, ih]
          by_cases hlong : lam ≤ lambdaEdit k x y i
          · simp only [hlong, ↓reduceIte, decide_true, List.length_cons] at hq ⊢
            rw [hq]; ring
          · simp only [hlong, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero] at hq ⊢
            dsimp only [wordsY, sorted, trie, W, lam', b] at hq ⊢
            rw [hq]; ring
      rw [hlist (List.range x.length)]
      have hcard : ((List.range x.length).filter fun i =>
            decide (lam ≤ lambdaEdit k x y i)).length =
          ((Finset.range x.length).filter fun i => lam ≤ lambdaEdit k x y i).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext a; simp
      rw [hcard]
    have hsteps_eq : (solveLambdaEdit σ k lam x y seed).steps =
        radixSortSteps (max y.length 2) (radixPasses y.length W) y.length +
          (2 * y.length + 1) + trie.buildSteps +
        ((List.range x.length).map fun i =>
          (queryLambdaEditPos σ k lam x y sorted trie seed i).2).sum := by
      dsimp only [solveLambdaEdit]; rw [List.map_map]; rfl
    have ht_b : trie.buildSteps ≤ 28 * n + 40 * W + 40 := by
      have := htrie.1; rw [hsorted_sz] at this
      dsimp only [trie]
      omega
    have hyl_le : (y.length : ℝ) ≤ n := by exact_mod_cast hy
    have ht_bR : (trie.buildSteps : ℝ) ≤ 28 * (n : ℝ) + 40 * (W : ℝ) + 40 := by exact_mod_cast ht_b
    have hstepsR : ((solveLambdaEdit σ k lam x y seed).steps : ℝ) =
        (radixSortSteps (max y.length 2) (radixPasses y.length W) y.length : ℝ) +
          (2 * (y.length : ℝ) + 1) + (trie.buildSteps : ℝ) +
        (((List.range x.length).flatMap fun i =>
          (editBall k ((x.drop i).take lam)).map fun nb =>
            (queryBestOutside σ lam' sorted trie seed
              (buildRedirectTable y.length ∅) nb.word).2).sum :
          ℝ) +
        (((Finset.range x.length).filter fun i => lam ≤ lambdaEdit k x y i).card : ℝ) *
          ((y.length : ℝ) * ((landauVishkinLceQueries k : ℝ) *
            ((max x.length y.length : ℝ) + 1)) + 1) := by
      rw [hsteps_eq, hsum_nat]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_max]
      ring
    rw [hstepsR]
    have hcard_nn : (0 : ℝ) ≤ (((Finset.range x.length).filter
        fun i => lam ≤ lambdaEdit k x y i).card : ℝ) := by positivity
    have hfb_mul := mul_le_mul_of_nonneg_left hfb_fac hcard_nn
    linarith

/-- Helper: per-direction step and space bound for `solveLambdaHamming`. -/
theorem solveLambdaHamming_dir_bounds {σ k lam n : ℕ} (hσ : 2 ≤ σ) (hn : 4 ≤ n)
    (hlam : 1 ≤ lam) {CW : ℝ} (hCW : 1 ≤ CW)
    (hW_le : ((Nat.clog 2 (σ + 1) * lam : ℕ) : ℝ) ≤ CW * Real.logb 2 n)
    (x y : List (Fin σ)) (hx : x.length ≤ n) (hy : y.length ≤ n)
    (seed : Fin (2 ^ (Nat.clog 2 (σ + 1) * lam - 1))) :
    let W := Nat.clog 2 (σ + 1) * lam
    let r := solveLambdaHamming σ k lam x y seed
    let wordsY := (List.range y.length).map fun j => y.drop j
    let sorted := buildSortedPacked σ lam wordsY
    let trie := buildYFastTrie W sorted seed
    (r.extraSpace : ℝ) ≤ (25 * CW + 45) * (n : ℝ) ∧
    (r.steps : ℝ) ≤ (12 * ((Nat.ceil CW + 1 : ℕ) : ℝ) + 62 * CW + 55) * (n : ℝ) +
      (((List.range x.length).flatMap fun i =>
        (hammingBall k ((x.drop i).take lam)).map fun z =>
          (queryBestOutside σ lam sorted trie seed (buildRedirectTable y.length ∅) z).2).sum : ℝ) +
      (((Finset.range x.length).filter fun i => lam ≤ lambdaHamming k x y i).card : ℝ) *
        (3 * (n : ℝ) ^ 2) := by
  dsimp only
  let b := Nat.clog 2 (σ + 1)
  have hb : 1 ≤ b := Nat.clog_pos (by norm_num) (by omega)
  let W := b * lam
  have hW_pos : 1 ≤ W := Nat.mul_pos hb hlam
  have hW_le_n : (W : ℝ) ≤ CW * (n : ℝ) :=
    hW_le.trans (mul_le_mul_of_nonneg_left (logb_two_le_self hn) (by linarith))
  let wordsY := (List.range y.length).map fun j => y.drop j
  let sorted := buildSortedPacked σ lam wordsY
  let trie := buildYFastTrie W sorted seed
  have hsorted_sz : sorted.size = y.length := by rw [buildSortedPacked_size]; simp [wordsY]
  have htrie := buildYFastTrie_buildSteps_and_space_le hW_pos sorted
    (buildSortedPacked_sorted σ lam wordsY) seed
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hsp_trie : trie.wordSpace ≤ 20 * n + 25 * W + 28 := by
      have := htrie.2; rw [hsorted_sz] at this
      dsimp only [trie]
      omega
    have hsp_rad : radixSortSpace (max y.length 2) y.length ≤ 3 * n :=
      radixSortSpace_max_le hy (by omega)
    have hnat : (solveLambdaHamming σ k lam x y seed).extraSpace ≤ 22 * n + 25 * W + 32 := by
      dsimp only [solveLambdaHamming, W, b]
      dsimp only [trie, sorted, wordsY, W, b] at hsp_trie
      exact max_le (by omega) (by omega)
    have hR : ((solveLambdaHamming σ k lam x y seed).extraSpace : ℝ) ≤
        22 * (n : ℝ) + 25 * (W : ℝ) + 32 := by exact_mod_cast hnat
    linarith
  · have hrad_le := radixSortSteps_le_linear hn hy hCW hW_le
    have hfb_fac : (y.length : ℝ) * ((max x.length y.length : ℝ) + 1) + 1 ≤ 3 * (n : ℝ) ^ 2 := by
      have hyl : (y.length : ℝ) ≤ n := by exact_mod_cast hy
      have hml : (max x.length y.length : ℝ) ≤ n := by exact_mod_cast (max_le hx hy)
      have h1 : (y.length : ℝ) * ((max x.length y.length : ℝ) + 1) ≤ (n : ℝ) * ((n : ℝ) + 1) :=
        mul_le_mul hyl (by linarith) (by positivity) (by positivity)
      have h2 : (n : ℝ) * ((n : ℝ) + 1) = (n : ℝ) ^ 2 + (n : ℝ) := by ring
      have h3 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 2 := by
        have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
        linarith
      linarith
    have hsum_nat :
        ((List.range x.length).map fun i =>
          (queryLambdaHammingPos σ k lam x y sorted trie seed i).2).sum =
        ((List.range x.length).flatMap fun i =>
          (hammingBall k ((x.drop i).take lam)).map fun z =>
            (queryBestOutside σ lam sorted trie seed (buildRedirectTable y.length ∅) z).2).sum +
        ((Finset.range x.length).filter fun i => lam ≤ lambdaHamming k x y i).card *
          (y.length * (max x.length y.length + 1) + 1) := by
      have hlist : ∀ (is : List ℕ),
          (is.map fun i => (queryLambdaHammingPos σ k lam x y sorted trie seed i).2).sum =
          (is.flatMap fun i => (hammingBall k ((x.drop i).take lam)).map fun z =>
            (queryBestOutside σ lam sorted trie seed (buildRedirectTable y.length ∅) z).2).sum +
          (is.filter fun i => decide (lam ≤ lambdaHamming k x y i)).length *
            (y.length * (max x.length y.length + 1) + 1) := by
        intro is; induction is with
        | nil => simp
        | cons i is ih =>
          have hq := (queryLambdaHammingPos_spec (k := k) (by omega) hlam x y seed i).2
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append,
            List.filter_cons, ih]
          by_cases hlong : lam ≤ lambdaHamming k x y i
          · simp only [hlong, ↓reduceIte, decide_true, List.length_cons] at hq ⊢
            rw [hq]; ring
          · simp only [hlong, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero] at hq ⊢
            dsimp only [wordsY, sorted, trie, W, b] at hq ⊢
            rw [hq]; ring
      rw [hlist (List.range x.length)]
      have hcard : ((List.range x.length).filter fun i =>
            decide (lam ≤ lambdaHamming k x y i)).length =
          ((Finset.range x.length).filter fun i => lam ≤ lambdaHamming k x y i).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext a; simp
      rw [hcard]
    have hsteps_eq : (solveLambdaHamming σ k lam x y seed).steps =
        radixSortSteps (max y.length 2) (radixPasses y.length W) y.length +
          (2 * y.length + 1) + trie.buildSteps +
        ((List.range x.length).map fun i =>
          (queryLambdaHammingPos σ k lam x y sorted trie seed i).2).sum := by
      dsimp only [solveLambdaHamming]; rw [List.map_map]; rfl
    have ht_b : trie.buildSteps ≤ 28 * n + 40 * W + 40 := by
      have := htrie.1; rw [hsorted_sz] at this
      dsimp only [trie]
      omega
    have hyl_le : (y.length : ℝ) ≤ n := by exact_mod_cast hy
    have ht_bR : (trie.buildSteps : ℝ) ≤ 28 * (n : ℝ) + 40 * (W : ℝ) + 40 := by exact_mod_cast ht_b
    have hstepsR : ((solveLambdaHamming σ k lam x y seed).steps : ℝ) =
        (radixSortSteps (max y.length 2) (radixPasses y.length W) y.length : ℝ) +
          (2 * (y.length : ℝ) + 1) + (trie.buildSteps : ℝ) +
        (((List.range x.length).flatMap fun i =>
          (hammingBall k ((x.drop i).take lam)).map fun z =>
            (queryBestOutside σ lam sorted trie seed (buildRedirectTable y.length ∅) z).2).sum :
          ℝ) +
        (((Finset.range x.length).filter fun i => lam ≤ lambdaHamming k x y i).card : ℝ) *
          ((y.length : ℝ) * ((max x.length y.length : ℝ) + 1) + 1) := by
      rw [hsteps_eq, hsum_nat]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_max]
      ring
    rw [hstepsR]
    have hcard_nn : (0 : ℝ) ≤ (((Finset.range x.length).filter
        fun i => lam ≤ lambdaHamming k x y i).card : ℝ) := by positivity
    have hfb_mul := mul_le_mul_of_nonneg_left hfb_fac hcard_nn
    linarith


end TwoStringAverageBounds

end Papers.arxiv_1801_04425
