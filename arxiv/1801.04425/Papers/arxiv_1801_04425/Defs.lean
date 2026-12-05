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

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Kasai
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Longest Common Prefixes with `k`-Errors

This module defines the stringology primitives, distance metrics, permuted LCP arrays with
`k`-errors (`PLCP_k` and `P_k`) under both the Hamming distance and Levenshtein edit distance
models, and the application specifications (genome mappability, average `k`-error common
substring, and all-pairs suffix/prefix overlaps) from Section 2 and Sections 4–6 of
Ayad, Charalampopoulos, Iliopoulos, and Pissis (`arXiv:1801.04425`).

Upstream canonical carriers are reused directly:
* `List.lcpLen` (`CslibFrontier.Foundations.Data.List.CommonPrefix`) for exact longest common
  prefix lengths;
* `Cslib.Algorithms.Lean.SuffixArray.{IsSuffixArray, suffixArray, lcpArray, rankArray}` for
  suffix arrays, inverse suffix arrays, and LCP arrays;
* `hammingDist` (`Mathlib.InformationTheory.Hamming`) for fixed-length Hamming distance;
* `Cslib.Algorithms.Lean.EditDistance.{Costs, EditOp, EditScript, editDist}` at `Costs.unit`
  for Levenshtein edit distance.

## Main definitions

* `hammingListDist`, `levenshteinDist`: Hamming distance (extended by `⊤` on unequal lengths)
  and Levenshtein edit distance on lists.
* `plcp`: the exact permuted LCP array `PLCP[i] = LCP[iSA[i]]` (`main.tex:214-216`).
* `lcpHamming`, `plcpHamming`, `IsPlcpHammingSolution`: `lcp_k`, `PLCP_k`, and the
  `PLCP with k-Errors` specification under Hamming distance (`main.tex:216-219`).
* `exclWindow`, `lcpEdit`, `plcpEdit`, `IsPlcpEditSolution`: exclusion window
  `S_{i,k} = {i - k, ..., i + k}`, edit-distance `lcp_k`, `PLCP_k`, and `PLCP with k-Errors`
  under Levenshtein edit distance (`main.tex:407`).
* `mappabilityHamming`, `mappabilityEdit`, `genomeMappabilityQuery`: `k`-mappability and
  minimal length queries for Section 4 (`main.tex:445-451`).
* `lambdaHamming`, `lambdaEdit`, `acsScore`, `acsDist`, `lcsWithErrors`: `Λ_{x,y}`, `Dist_k`,
  and longest common substring with `k`-errors for Section 5 (`main.tex:457-477`).
* `maxOverlapHamming`, `maxOverlapEdit`: all-pairs suffix/prefix overlaps with `k`-errors
  for Section 6 (`main.tex:481-487`).

## Main results

* `hammingListDist_eq_hammingDist`: bridges `hammingListDist` on equal-length lists to
  Mathlib's `hammingDist`.
* `le_lcpHamming_iff`, `le_lcpEdit_iff`: exact prefix-distance characterizations of `lcp_k`.
* `standingRegime_iff`: standing parameter equivalence (`main.tex:221`).
* `remark_factorial_bound`: `(α σ)^k / k! ≤ (α σ)^(α σ)` (`main.tex:393-395`).
* `remark_bille_query_bound`: `O(log log n)` bound for Remark `rem:bille` (`main.tex:397-399`).
-/

public section

namespace Papers.arxiv_1801_04425

open Cslib.Algorithms.Lean.EditDistance
open Cslib.Algorithms.Lean.SuffixArray

section Distances

variable {α : Type*} [DecidableEq α]

/-- Hamming distance between two lists, returning `(d : WithTop ℕ)` when `x.length = y.length`
and `⊤` (`∞`) when `x.length ≠ y.length` (`main.tex:199`). -/
@[expose] def hammingListDist (x y : List α) : WithTop ℕ :=
  if h : x.length = y.length then
    ((Finset.univ.filter fun i : Fin x.length =>
      x[i.val] ≠ y[i.val]'(h ▸ i.isLt)).card : ℕ)
  else
    ⊤

/-- Count of mismatching positions between the common-length prefixes of two lists. -/
@[expose] def hammingPrefixCount : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 0 else 1) + hammingPrefixCount xs ys

@[simp] theorem hammingPrefixCount_nil_right (x : List α) : hammingPrefixCount x [] = 0 := by
  cases x <;> rfl

@[simp] theorem hammingPrefixCount_cons (a b : α) (xs ys : List α) :
    hammingPrefixCount (a :: xs) (b :: ys) =
      (if a = b then 0 else 1) + hammingPrefixCount xs ys :=
  rfl

/-- `hammingListDist` equals `⊤` on lists of different lengths. -/
theorem hammingListDist_of_ne_length {x y : List α} (h : x.length ≠ y.length) :
    hammingListDist x y = ⊤ := by
  simp [hammingListDist, h]

/-- `hammingPrefixCount` equals the cardinality of mismatching indices on equal-length lists. -/
theorem hammingPrefixCount_eq_card {x y : List α} (h : x.length = y.length) :
    hammingPrefixCount x y =
      (Finset.univ.filter fun i : Fin x.length =>
        x[i.val] ≠ y[i.val]'(h ▸ i.isLt)).card := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [hammingPrefixCount]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hlen : xs.length = ys.length := by simpa using h
      simp only [hammingPrefixCount, ih hlen]
      have hrhs : (Finset.univ.filter fun i : Fin (a :: xs).length =>
          (a :: xs)[i.val] ≠ (b :: ys)[i.val]'(h ▸ i.isLt)).card =
          ∑ i : Fin (xs.length + 1),
            if (a :: xs)[i.val] ≠ (b :: ys)[i.val]'(by simpa [hlen] using i.isLt) then 1 else 0 :=
        Finset.card_filter _ _
      rw [hrhs, Fin.sum_univ_succ]
      have htail : (∑ x : Fin xs.length,
          if (a :: xs)[(x.succ : Fin (xs.length + 1)).val] ≠
              (b :: ys)[(x.succ : Fin (xs.length + 1)).val]'(by simpa [hlen] using x.succ.isLt)
            then 1 else 0) =
          (Finset.univ.filter fun i : Fin xs.length =>
            xs[i.val] ≠ ys[i.val]'(hlen ▸ i.isLt)).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ => rfl
      rw [htail]
      simp only [Fin.val_zero, List.getElem_cons_zero]
      by_cases hab : a = b <;> simp [hab]

/-- On equal-length lists, `hammingListDist` agrees with Mathlib's `hammingDist`. -/
theorem hammingListDist_eq_hammingDist {x y : List α} (h : x.length = y.length) :
    hammingListDist x y =
      (hammingDist (fun i : Fin x.length => x[i.val])
        (fun i : Fin x.length => y[i.val]'(h ▸ i.isLt)) : ℕ) := by
  simp only [hammingListDist, h, ↓reduceDIte, hammingDist]

/-- On equal-length lists, `hammingListDist` equals `hammingPrefixCount`. -/
theorem hammingListDist_eq_prefixCount {x y : List α} (h : x.length = y.length) :
    hammingListDist x y = (hammingPrefixCount x y : ℕ) := by
  simp only [hammingListDist, h, ↓reduceDIte, hammingPrefixCount_eq_card h]

/-- `hammingPrefixCount` is symmetric. -/
theorem hammingPrefixCount_comm (x y : List α) :
    hammingPrefixCount x y = hammingPrefixCount y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [hammingPrefixCount, ih ys]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]

/-- `hammingPrefixCount` of a list with itself is zero. -/
@[simp] theorem hammingPrefixCount_self (x : List α) : hammingPrefixCount x x = 0 := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [hammingPrefixCount, ih]

/-- `hammingPrefixCount` vanishes on equal-length lists iff the lists are equal. -/
theorem hammingPrefixCount_eq_zero_iff {x y : List α} (h : x.length = y.length) :
    hammingPrefixCount x y = 0 ↔ x = y := by
  rw [hammingPrefixCount_eq_card h]
  have hhd := @hammingDist_eq_zero (Fin x.length) (fun _ => α) _ _
    (fun i : Fin x.length => x[i.val]) (fun i : Fin x.length => y[i.val]'(h ▸ i.isLt))
  rw [show (Finset.univ.filter fun i : Fin x.length =>
      x[i.val] ≠ y[i.val]'(h ▸ i.isLt)).card =
      hammingDist (fun i : Fin x.length => x[i.val])
        (fun i : Fin x.length => y[i.val]'(h ▸ i.isLt)) from rfl, hhd]
  constructor
  · intro hfun
    refine List.ext_getElem h fun i hi1 hi2 => ?_
    exact congrFun hfun ⟨i, hi1⟩
  · rintro rfl
    rfl

/-- `hammingPrefixCount` is monotone in prefix length. -/
theorem hammingPrefixCount_take_mono (x y : List α) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    hammingPrefixCount (x.take m₁) (y.take m₁) ≤ hammingPrefixCount (x.take m₂) (y.take m₂) := by
  induction x generalizing y m₁ m₂ with
  | nil => simp [hammingPrefixCount]
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      cases m₁ with
      | zero => simp
      | succ n₁ =>
        cases m₂ with
        | zero => omega
        | succ n₂ =>
          simp only [List.take_succ_cons, hammingPrefixCount]
          exact Nat.add_le_add_left (ih ys (by omega)) _

/-- Unit-cost Levenshtein edit distance on lists, delegating directly to
`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit` (`main.tex:199-200`). -/
@[expose] def levenshteinDist (x y : List α) : ℕ :=
  editDist Costs.unit x y

/-- `levenshteinDist` of a list with itself is zero. -/
@[simp] theorem levenshteinDist_self (x : List α) : levenshteinDist x x = 0 := by
  induction x with
  | nil => exact editDist_nil_nil Costs.unit
  | cons a xs ih =>
    have hle : levenshteinDist (a :: xs) (a :: xs) ≤
        Costs.unit.sub a a + levenshteinDist xs xs :=
      editDist_cons_cons_le (C := Costs.unit) a a xs xs
    simp only [Costs.unit_sub_self, ih, Nat.add_zero] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- `levenshteinDist` equals the unit cost of `optScript Costs.unit`. -/
theorem levenshteinDist_eq_optScript_cost (x y : List α) :
    levenshteinDist x y = EditScript.cost Costs.unit (optScript Costs.unit x y) :=
  (optScript_spec Costs.unit x y).2.2.symm

/-- `levenshteinDist` is bounded above by `hammingPrefixCount` on equal-length lists. -/
theorem levenshteinDist_le_hammingPrefixCount {x y : List α} (h : x.length = y.length) :
    levenshteinDist x y ≤ hammingPrefixCount x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact (editDist_nil_nil Costs.unit).le
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hlen : xs.length = ys.length := by simpa using h
      have hle := editDist_cons_cons_le (C := Costs.unit) a b xs ys
      have hsub : Costs.unit.sub a b = if a = b then 0 else 1 := Costs.unit_sub a b
      simpa only [levenshteinDist, hammingPrefixCount, hsub] using
        hle.trans (Nat.add_le_add_left (ih hlen) _)

/-- Deleting all letters from `x` gives `levenshteinDist x [] = x.length`. -/
@[simp] theorem levenshteinDist_nil_right (x : List α) : levenshteinDist x [] = x.length := by
  rw [levenshteinDist, editDist_nil_right]
  induction x with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, Costs.unit_del, List.sum_cons, List.length_cons, ih]
    omega

/-- Inserting all letters of `y` gives `levenshteinDist [] y = y.length`. -/
@[simp] theorem levenshteinDist_nil_left (y : List α) : levenshteinDist [] y = y.length := by
  rw [levenshteinDist, editDist_nil_left]
  induction y with
  | nil => rfl
  | cons b ys ih =>
    simp only [List.map_cons, Costs.unit_ins, List.sum_cons, List.length_cons, ih]
    omega

/-- Length difference lower-bounds Levenshtein edit distance. -/
theorem length_sub_le_levenshteinDist (x y : List α) :
    x.length - y.length ≤ levenshteinDist x y ∧ y.length - x.length ≤ levenshteinDist x y := by
  have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit x y
  set s : EditScript α := optScript Costs.unit x y
  rw [levenshteinDist, ← hcost, ← hsrc, ← htgt]
  induction s with
  | nil => simp [EditScript.src_nil, EditScript.tgt_nil, EditScript.cost_nil]
  | cons o s ih =>
    rw [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
      List.length_append, List.length_append]
    cases o with
    | del a =>
      simp only [EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_del, List.length_singleton,
        List.length_nil]
      omega
    | ins b =>
      simp only [EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_ins, List.length_singleton,
        List.length_nil]
      omega
    | sub a b =>
      simp only [EditOp.src, EditOp.tgt, EditOp.cost, Costs.unit_sub, List.length_singleton]
      split_ifs <;> omega

/-- Reversing an edit operation swaps source and target while preserving unit cost. -/
private def editOpSwap : EditOp α → EditOp α
  | .del a => .ins a
  | .ins b => .del b
  | .sub a b => .sub b a

private theorem editOpSwap_cost (o : EditOp α) :
    (editOpSwap o).cost Costs.unit = o.cost Costs.unit := by
  cases o with
  | del _ | ins _ => rfl
  | sub a b =>
    simp only [editOpSwap, EditOp.cost, Costs.unit_sub]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

private theorem editScript_swap_spec (s : EditScript α) :
    EditScript.src (s.map editOpSwap) = EditScript.tgt s ∧
      EditScript.tgt (s.map editOpSwap) = EditScript.src s ∧
      EditScript.cost Costs.unit (s.map editOpSwap) = EditScript.cost Costs.unit s := by
  induction s with
  | nil => simp [EditScript.src_nil, EditScript.tgt_nil, EditScript.cost_nil]
  | cons o s ih =>
    rw [List.map_cons, EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
      EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
      ih.1, ih.2.1, ih.2.2, editOpSwap_cost]
    cases o <;> simp [editOpSwap, EditOp.src, EditOp.tgt]

/-- Levenshtein edit distance is symmetric. -/
theorem levenshteinDist_comm (x y : List α) : levenshteinDist x y = levenshteinDist y x := by
  apply le_antisymm
  · have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit y x
    set s : EditScript α := optScript Costs.unit y x
    have hsw := editScript_swap_spec s
    have hle : levenshteinDist x y ≤ EditScript.cost Costs.unit (s.map editOpSwap) := by
      have := editDist_le_cost (C := Costs.unit) (s.map editOpSwap)
      rwa [hsw.1, hsw.2.1, hsrc, htgt] at this
    rwa [hsw.2.2, hcost] at hle
  · have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit x y
    set s : EditScript α := optScript Costs.unit x y
    have hsw := editScript_swap_spec s
    have hle : levenshteinDist y x ≤ EditScript.cost Costs.unit (s.map editOpSwap) := by
      have := editDist_le_cost (C := Costs.unit) (s.map editOpSwap)
      rwa [hsw.1, hsw.2.1, hsrc, htgt] at this
    rwa [hsw.2.2, hcost] at hle

/-- Dropping `d` characters from the front of `x` yields a suffix at edit distance at most `d`
(`main.tex:407`). -/
theorem levenshteinDist_drop_le (x : List α) (d : ℕ) :
    levenshteinDist x (x.drop d) ≤ d := by
  induction x generalizing d with
  | nil => simp
  | cons a xs ih =>
    cases d with
    | zero => simp
    | succ d' =>
      simp only [List.drop_succ_cons]
      have h1 := editDist_cons_left_le (C := Costs.unit) a xs (xs.drop d')
      have h2 := ih d'
      simp only [levenshteinDist, Costs.unit_del] at h1 h2 ⊢
      omega

/-- Appending strings satisfies subadditivity of Levenshtein edit distance. -/
theorem levenshteinDist_append_le (x₁ x₂ y₁ y₂ : List α) :
    levenshteinDist (x₁ ++ x₂) (y₁ ++ y₂) ≤ levenshteinDist x₁ y₁ + levenshteinDist x₂ y₂ := by
  have ⟨hsrc₁, htgt₁, hcost₁⟩ := optScript_spec Costs.unit x₁ y₁
  have ⟨hsrc₂, htgt₂, hcost₂⟩ := optScript_spec Costs.unit x₂ y₂
  set s₁ : EditScript α := optScript Costs.unit x₁ y₁
  set s₂ : EditScript α := optScript Costs.unit x₂ y₂
  have hle := editDist_le_cost (C := Costs.unit) (s₁ ++ s₂)
  rw [EditScript.src_append, EditScript.tgt_append, EditScript.cost_append,
    hsrc₁, hsrc₂, htgt₁, htgt₂, hcost₁, hcost₂] at hle
  exact hle

private theorem editScript_src_eq_tgt_of_cost_zero (s : EditScript α)
    (hcost : EditScript.cost Costs.unit s = 0) : EditScript.src s = EditScript.tgt s := by
  induction s with
  | nil => simp [EditScript.src_nil, EditScript.tgt_nil]
  | cons o s ih =>
    rw [EditScript.cost_cons] at hcost
    rw [EditScript.src_cons, EditScript.tgt_cons, ih (by omega)]
    cases o with
    | del _ => simp [EditOp.cost, Costs.unit_del] at hcost
    | ins _ => simp [EditOp.cost, Costs.unit_ins] at hcost
    | sub a b =>
      simp only [EditOp.cost, Costs.unit_sub] at hcost
      split_ifs at hcost with hab
      · subst hab; rfl
      · omega

/-- `levenshteinDist` of a zero-error match implies equality. -/
theorem eq_of_levenshteinDist_eq_zero {x y : List α} (h : levenshteinDist x y = 0) : x = y := by
  have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit x y
  rw [levenshteinDist] at h
  rw [h] at hcost
  calc
    x = (optScript Costs.unit x y).src := hsrc.symm
    _ = (optScript Costs.unit x y).tgt := editScript_src_eq_tgt_of_cost_zero _ hcost
    _ = y := htgt

end Distances

section SuffixAndPLCP

variable {α : Type*}

/-- Exact permuted LCP array `PLCP[i] = LCP[iSA[i]]` for a string `x` over a linearly ordered
alphabet (`main.tex:214-216`). -/
@[expose] def plcp [LinearOrder α] (x : List α) (i : ℕ) : ℕ :=
  let sa := suffixArray x
  let lcp := lcpArray x sa
  let isa := rankArray x.length sa
  lcp.getD (isa.getD i 0) 0

/-- Exact permuted LCP value at position `i` equals `lcpArray x sa` at the rank of `i`. -/
theorem plcp_eq_lcpArray_rank [LinearOrder α] (x : List α) {i : ℕ} (hi : i < x.length) :
    let sa := suffixArray x
    let r := (rankArray x.length sa)[i]'(by rw [size_rankArray]; exact hi)
    plcp x i = (lcpArray x sa).getD r 0 := by
  intro sa r
  have hsz : i < (rankArray x.length sa).size := by rw [size_rankArray]; exact hi
  simp only [plcp, sa, r, Array.getD, hsz, ↓reduceDIte]
  rfl

/-- Longest common prefix with at most `k` Hamming errors between two strings `y` and `z`:
the largest `ℓ ≤ min y.length z.length` such that `y.take ℓ` and `z.take ℓ` have Hamming
distance at most `k` (`main.tex:216`). -/
@[expose] def lcpHamming [DecidableEq α] : ℕ → List α → List α → ℕ
  | _, [], _ => 0
  | _, _, [] => 0
  | k, a :: ys, b :: zs =>
    if a = b then
      lcpHamming k ys zs + 1
    else if k = 0 then
      0
    else
      lcpHamming (k - 1) ys zs + 1

/-- `lcpHamming 0 y z` coincides with `List.lcpLen y z`. -/
@[simp] theorem lcpHamming_zero [DecidableEq α] (y z : List α) :
    lcpHamming 0 y z = List.lcpLen y z := by
  induction y generalizing z with
  | nil => simp [lcpHamming, List.lcpLen_nil_left]
  | cons a ys ih =>
    cases z with
    | nil => simp [lcpHamming, List.lcpLen_nil_right]
    | cons b zs =>
      simp only [lcpHamming, List.lcpLen_cons_cons, ↓reduceIte, ih zs]

/-- `lcpHamming` is bounded by both input lengths. -/
theorem lcpHamming_le_min_length [DecidableEq α] (k : ℕ) (y z : List α) :
    lcpHamming k y z ≤ min y.length z.length := by
  induction y generalizing k z with
  | nil => simp [lcpHamming]
  | cons a ys ih =>
    cases z with
    | nil => simp [lcpHamming]
    | cons b zs =>
      simp only [lcpHamming, List.length_cons]
      split_ifs
      · have := ih k zs; omega
      · omega
      · have := ih (k - 1) zs; omega

/-- Exact characterization of `lcpHamming`: `ℓ ≤ lcpHamming k y z` iff `ℓ ≤ y.length`,
`ℓ ≤ z.length`, and `hammingPrefixCount (y.take ℓ) (z.take ℓ) ≤ k`. -/
theorem le_lcpHamming_iff [DecidableEq α] {k ℓ : ℕ} {y z : List α} :
    ℓ ≤ lcpHamming k y z ↔
      ℓ ≤ y.length ∧ ℓ ≤ z.length ∧ hammingPrefixCount (y.take ℓ) (z.take ℓ) ≤ k := by
  induction y generalizing k ℓ z with
  | nil =>
    cases ℓ <;> simp [lcpHamming, hammingPrefixCount]
  | cons a ys ih =>
    cases z with
    | nil => cases ℓ <;> simp [lcpHamming]
    | cons b zs =>
      cases ℓ with
      | zero => simp
      | succ m =>
        simp only [lcpHamming, List.length_cons, List.take_succ_cons, hammingPrefixCount]
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte, Nat.zero_add, Nat.add_le_add_iff_right]
          exact ih
        · simp only [hab, ↓reduceIte]
          by_cases hk : k = 0
          · subst hk
            simp only [↓reduceIte]
            constructor
            · intro h; omega
            · intro h; omega
          · simp only [hk, ↓reduceIte, Nat.add_le_add_iff_right]
            rw [ih]
            omega

/-- `lcpHamming` is symmetric. -/
theorem lcpHamming_comm [DecidableEq α] (k : ℕ) (y z : List α) :
    lcpHamming k y z = lcpHamming k z y := by
  apply le_antisymm
  · rw [le_lcpHamming_iff]
    have h := le_lcpHamming_iff.mp (le_refl (lcpHamming k y z))
    exact ⟨h.2.1, h.1, by rw [hammingPrefixCount_comm]; exact h.2.2⟩
  · rw [le_lcpHamming_iff]
    have h := le_lcpHamming_iff.mp (le_refl (lcpHamming k z y))
    exact ⟨h.2.1, h.1, by rw [hammingPrefixCount_comm]; exact h.2.2⟩

/-- `lcpHamming` is monotone in the error budget `k`. -/
@[gcongr] theorem lcpHamming_mono [DecidableEq α] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (y z : List α) :
    lcpHamming k₁ y z ≤ lcpHamming k₂ y z := by
  rw [le_lcpHamming_iff]
  have h := le_lcpHamming_iff.mp (le_refl (lcpHamming k₁ y z))
  exact ⟨h.1, h.2.1, h.2.2.trans hk⟩

/-- Permuted LCP array with `k` Hamming errors (`main.tex:216`):
`PLCP_k[i] = max_{j < |x|, j ≠ i} lcp_k(x[i..], x[j..])` (and `0` if no such `j` exists). -/
@[expose] def plcpHamming [DecidableEq α] (k : ℕ) (x : List α) (i : ℕ) : ℕ :=
  ((Finset.range x.length).erase i).sup fun j => lcpHamming k (x.drop i) (x.drop j)

/-- Any distinct position `j < x.length` lower-bounds `plcpHamming k x i`. -/
theorem le_plcpHamming_of_ne [DecidableEq α] {k i j : ℕ} {x : List α}
    (hj : j < x.length) (hne : j ≠ i) :
    lcpHamming k (x.drop i) (x.drop j) ≤ plcpHamming k x i :=
  Finset.le_sup (f := fun j => lcpHamming k (x.drop i) (x.drop j))
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hj⟩)

/-- Upper-bound characterization of `plcpHamming k x i`. -/
theorem plcpHamming_le_iff [DecidableEq α] {k i m : ℕ} {x : List α} :
    plcpHamming k x i ≤ m ↔ ∀ j < x.length, j ≠ i → lcpHamming k (x.drop i) (x.drop j) ≤ m := by
  unfold plcpHamming
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_erase, Finset.mem_range]
  exact ⟨fun h j hj hne => h j ⟨hne, hj⟩, fun h j ⟨hne, hj⟩ => h j hj hne⟩

/-- Strict upper-bound characterization of `plcpHamming k x i` for `m ≥ 1`. -/
theorem plcpHamming_lt_iff [DecidableEq α] {k i m : ℕ} {x : List α} (hm : 1 ≤ m) :
    plcpHamming k x i < m ↔ ∀ j < x.length, j ≠ i → lcpHamming k (x.drop i) (x.drop j) < m := by
  constructor
  · intro hlt j hj hne
    exact lt_of_le_of_lt (le_plcpHamming_of_ne hj hne) hlt
  · intro hall
    have hle : plcpHamming k x i ≤ m - 1 :=
      plcpHamming_le_iff.mpr fun j hj hne => Nat.le_sub_one_of_lt (hall j hj hne)
    omega

/-- Lower-bound characterization of `plcpHamming k x i` for `m ≥ 1`. -/
theorem le_plcpHamming_iff [DecidableEq α] {k i m : ℕ} {x : List α} (hm : 1 ≤ m) :
    m ≤ plcpHamming k x i ↔ ∃ j < x.length, j ≠ i ∧ m ≤ lcpHamming k (x.drop i) (x.drop j) := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hlt := (plcpHamming_lt_iff hm).mpr hno
    omega
  · rintro ⟨j, hj, hne, hle⟩
    exact hle.trans (le_plcpHamming_of_ne hj hne)

/-- `plcpHamming` vanishes when `x.length ≤ 1` and `i < x.length`. -/
theorem plcpHamming_eq_zero_of_length_le_one [DecidableEq α] {k i : ℕ} {x : List α}
    (hx : x.length ≤ 1) (hi : i < x.length) :
    plcpHamming k x i = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [plcpHamming_le_iff]
  intro j hj hne
  omega

/-- Exact specification of the output `(plcpArr, posArr)` of Problem `PLCP with k-Errors`
under Hamming distance (`main.tex:218-219`). -/
structure IsPlcpHammingSolution [DecidableEq α] (k : ℕ) (x : List α)
    (plcpArr posArr : List ℕ) : Prop where
  /-- Length of `PLCP_k` equals `|x|`. -/
  len_plcp : plcpArr.length = x.length
  /-- Length of `P_k` equals `|x|`. -/
  len_pos : posArr.length = x.length
  /-- Every entry of `PLCP_k` equals `plcpHamming k x i`. -/
  plcp_eq : ∀ (i : ℕ) (hi : i < x.length), plcpArr[i]'(len_plcp ▸ hi) = plcpHamming k x i
  /-- When `|x| ≥ 2`, every witness `P_k[i]` is a valid distinct position realizing `PLCP_k[i]`. -/
  pos_valid : ∀ (i : ℕ) (hi : i < x.length), 2 ≤ x.length →
    let j := posArr[i]'(len_pos ▸ hi)
    let ℓ := plcpArr[i]'(len_plcp ▸ hi)
    j < x.length ∧ j ≠ i ∧
      ℓ ≤ x.length - i ∧ ℓ ≤ x.length - j ∧
      hammingListDist ((x.drop i).take ℓ) ((x.drop j).take ℓ) ≤ (k : WithTop ℕ)

/-- Exclusion window `S_{i,k} = {j | i - k ≤ j ≤ i + k}` for the edit-distance model
(`main.tex:407`). -/
@[expose] def exclWindow (i k j : ℕ) : Prop :=
  j ≤ i + k ∧ i ≤ j + k

instance instDecidableExclWindow (i k j : ℕ) : Decidable (exclWindow i k j) :=
  inferInstanceAs (Decidable (j ≤ i + k ∧ i ≤ j + k))

/-- `j ∉ S_{i,k}` iff `i + k < j ∨ j + k < i`. -/
theorem not_exclWindow_iff (i k j : ℕ) :
    ¬ exclWindow i k j ↔ i + k < j ∨ j + k < i := by
  simp only [exclWindow, not_and_or, not_le]

/-- Every element of `S_{i,k}` lies in `Finset.Icc (i - k) (i + k)`. -/
theorem exclWindow_mem_Icc {i k j : ℕ} (h : exclWindow i k j) :
    j ∈ Finset.Icc (i - k) (i + k) := by
  simp only [exclWindow] at h
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Decidable check whether `y.take ℓ` lies within Levenshtein edit distance `k` of some prefix
of `z`. -/
@[expose] def hasEditPrefixMatch [DecidableEq α] (k : ℕ) (y z : List α) (ℓ : ℕ) : Bool :=
  (List.range (z.length + 1)).any fun ℓ' => decide (levenshteinDist (y.take ℓ) (z.take ℓ') ≤ k)

/-- Exact propositional characterization of `hasEditPrefixMatch`. -/
theorem hasEditPrefixMatch_eq_true_iff [DecidableEq α] (k : ℕ) (y z : List α) (ℓ : ℕ) :
    hasEditPrefixMatch k y z ℓ = true ↔
      ∃ ℓ' ≤ z.length, levenshteinDist (y.take ℓ) (z.take ℓ') ≤ k := by
  simp only [hasEditPrefixMatch, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff]

/-- Longest common prefix with at most `k` Levenshtein edit errors between `y` and `z`:
the largest `ℓ ≤ y.length` such that `y.take ℓ` is at Levenshtein distance at most `k` from
some prefix `z.take ℓ'` of `z` (`main.tex:407-416`). -/
@[expose] def lcpEdit [DecidableEq α] (k : ℕ) (y z : List α) : ℕ :=
  ((Finset.range (y.length + 1)).filter fun ℓ => hasEditPrefixMatch k y z ℓ = true).sup id

/-- `lcpEdit k y z` is bounded above by `y.length`. -/
theorem lcpEdit_le_length_left [DecidableEq α] (k : ℕ) (y z : List α) :
    lcpEdit k y z ≤ y.length := by
  unfold lcpEdit
  refine Finset.sup_le fun ℓ hℓ => ?_
  have hr := (Finset.mem_filter.mp hℓ).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)

/-- Any prefix length `ℓ ≤ y.length` with a matching prefix `z.take ℓ'` at edit distance `≤ k`
is bounded above by `lcpEdit k y z`. -/
theorem le_lcpEdit_of_exists [DecidableEq α] {k ℓ ℓ' : ℕ} {y z : List α}
    (hℓ : ℓ ≤ y.length) (hℓ' : ℓ' ≤ z.length)
    (hd : levenshteinDist (y.take ℓ) (z.take ℓ') ≤ k) :
    ℓ ≤ lcpEdit k y z := by
  unfold lcpEdit
  refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
  rw [hasEditPrefixMatch_eq_true_iff]
  exact ⟨ℓ', hℓ', hd⟩

/-- Prefix monotonicity for edit distance to some prefix: if `y.take m` is within edit distance
`k` of some prefix of `z`, then every shorter prefix `y.take ℓ` (`ℓ ≤ m`) is also within edit
distance `k` of some prefix of `z`. -/
theorem exists_prefix_levenshteinDist_of_le [DecidableEq α] {k ℓ m : ℕ} {y z : List α}
    (hℓm : ℓ ≤ m) {m' : ℕ} (hm' : m' ≤ z.length)
    (hd : levenshteinDist (y.take m) (z.take m') ≤ k) :
    ∃ ℓ' ≤ z.length, levenshteinDist (y.take ℓ) (z.take ℓ') ≤ k := by
  have ⟨hsrc, htgt, hcost⟩ := optScript_spec Costs.unit (y.take m) (z.take m')
  set s : EditScript α := optScript Costs.unit (y.take m) (z.take m')
  rw [levenshteinDist] at hd
  rw [← hcost] at hd
  have htake : (y.take m).take ℓ = y.take ℓ := by rw [List.take_take, Nat.min_eq_left hℓm]
  suffices hsplit : ∀ (t : EditScript α) (r : ℕ), r ≤ t.src.length →
      ∃ t₁ : EditScript α, t₁.src = t.src.take r ∧ t₁.tgt <+: t.tgt ∧
        t₁.cost Costs.unit ≤ t.cost Costs.unit by
    have hr : min ℓ y.length ≤ s.src.length := by
      rw [hsrc, List.length_take]
      omega
    obtain ⟨t₁, ht₁src, ht₁tgt, ht₁cost⟩ := hsplit s (min ℓ y.length) hr
    have hlen_t₁ : t₁.tgt.length ≤ (z.take m').length := htgt ▸ ht₁tgt.length_le
    refine ⟨t₁.tgt.length, ?_, ?_⟩
    · rw [List.length_take] at hlen_t₁
      exact hlen_t₁.trans ((min_le_left _ _).trans hm')
    · have ht₁eq : t₁.tgt = z.take t₁.tgt.length := by
        obtain ⟨u, hu⟩ := ht₁tgt
        have h1 : t₁.tgt = (z.take m').take t₁.tgt.length := by
          rw [← htgt, ← hu, List.take_left]
        have hle_m' : t₁.tgt.length ≤ m' := by
          rw [List.length_take] at hlen_t₁
          exact hlen_t₁.trans (min_le_left _ _)
        exact h1.trans (by rw [List.take_take, Nat.min_eq_left hle_m'])
      have hsrc_eq : (y.take m).take (min ℓ y.length) = y.take ℓ := by
        rw [List.take_take, show min (min ℓ y.length) m = min ℓ y.length by omega]
        by_cases hly : ℓ ≤ y.length
        · rw [Nat.min_eq_left hly]
        · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
      have hle := editDist_le_cost (C := Costs.unit) t₁
      rw [ht₁src, hsrc, hsrc_eq, ht₁eq] at hle
      exact hle.trans (ht₁cost.trans hd)
  intro t
  induction t with
  | nil =>
    intro r hr
    simp only [EditScript.src_nil, List.length_nil, Nat.le_zero] at hr
    subst hr
    exact ⟨[], by simp [EditScript.src_nil], by simp [EditScript.tgt_nil], le_rfl⟩
  | cons o t ih =>
    intro r hr
    cases r with
    | zero =>
      exact ⟨[], by simp [EditScript.src_nil], by rw [EditScript.tgt_nil]; exact List.nil_prefix,
        by rw [EditScript.cost_nil]; exact Nat.zero_le _⟩
    | succ r' =>
      cases o with
      | ins b =>
        rw [EditScript.src_cons, EditOp.src, List.nil_append] at hr
        obtain ⟨t₁, hs₁, ht₁, hc₁⟩ := ih (r' + 1) hr
        refine ⟨.ins b :: t₁, ?_, ?_, ?_⟩
        · simpa [EditScript.src_cons, EditOp.src] using hs₁
        · rw [EditScript.tgt_cons, EditScript.tgt_cons]
          obtain ⟨u, hu⟩ := ht₁
          exact ⟨u, by simp [EditOp.tgt, ← hu]⟩
        · rw [EditScript.cost_cons, EditScript.cost_cons]
          exact Nat.add_le_add_left hc₁ _
      | del a =>
        rw [EditScript.src_cons, EditOp.src, List.singleton_append, List.length_cons] at hr
        obtain ⟨t₁, hs₁, ht₁, hc₁⟩ := ih r' (by omega)
        refine ⟨.del a :: t₁, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hs₁]
        · simpa [EditScript.tgt_cons, EditOp.tgt] using ht₁
        · rw [EditScript.cost_cons, EditScript.cost_cons]
          exact Nat.add_le_add_left hc₁ _
      | sub a b =>
        rw [EditScript.src_cons, EditOp.src, List.singleton_append, List.length_cons] at hr
        obtain ⟨t₁, hs₁, ht₁, hc₁⟩ := ih r' (by omega)
        refine ⟨.sub a b :: t₁, ?_, ?_, ?_⟩
        · simp [EditScript.src_cons, EditOp.src, hs₁]
        · rw [EditScript.tgt_cons, EditScript.tgt_cons]
          obtain ⟨u, hu⟩ := ht₁
          exact ⟨u, by simp [EditOp.tgt, ← hu]⟩
        · rw [EditScript.cost_cons, EditScript.cost_cons]
          exact Nat.add_le_add_left hc₁ _

/-- Exact characterization of `lcpEdit`: `ℓ ≤ lcpEdit k y z` iff `ℓ ≤ y.length` and there
exists a prefix `z.take ℓ'` (`ℓ' ≤ z.length`) with `levenshteinDist (y.take ℓ) (z.take ℓ') ≤ k`.
-/
theorem le_lcpEdit_iff [DecidableEq α] {k ℓ : ℕ} {y z : List α} :
    ℓ ≤ lcpEdit k y z ↔
      ℓ ≤ y.length ∧ ∃ ℓ' ≤ z.length, levenshteinDist (y.take ℓ) (z.take ℓ') ≤ k := by
  constructor
  · intro hle
    have hmem0 : 0 ∈ (Finset.range (y.length + 1)).filter
        (fun m => hasEditPrefixMatch k y z m = true) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
      rw [hasEditPrefixMatch_eq_true_iff]
      exact ⟨0, Nat.zero_le _, by simp⟩
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup _ ⟨0, hmem0⟩ id
    have hmf := Finset.mem_filter.mp hm
    have hm_le : m ≤ y.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmf.1)
    obtain ⟨m', hm'_le, hmd⟩ := (hasEditPrefixMatch_eq_true_iff k y z m).mp hmf.2
    have hℓm : ℓ ≤ m := by simpa [lcpEdit, hmeq] using hle
    exact ⟨hℓm.trans hm_le, exists_prefix_levenshteinDist_of_le hℓm hm'_le hmd⟩
  · rintro ⟨hℓ, ℓ', hℓ', hd⟩
    exact le_lcpEdit_of_exists hℓ hℓ' hd

/-- `lcpEdit 0 y z` coincides with `List.lcpLen y z`. -/
@[simp] theorem lcpEdit_zero [DecidableEq α] (y z : List α) :
    lcpEdit 0 y z = List.lcpLen y z := by
  apply le_antisymm
  · rw [List.le_lcpLen_iff]
    obtain ⟨hℓ, ℓ', hℓ', hd⟩ := le_lcpEdit_iff.mp (le_refl (lcpEdit 0 y z))
    have heq := eq_of_levenshteinDist_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hlen : (y.take (lcpEdit 0 y z)).length = (z.take ℓ').length := congrArg List.length heq
    rw [List.length_take_of_le hℓ, List.length_take_of_le hℓ'] at hlen
    subst hlen
    exact ⟨hℓ, hℓ', heq⟩
  · rw [le_lcpEdit_iff]
    have h := List.le_lcpLen_iff.mp (le_refl (List.lcpLen y z))
    exact ⟨h.1, List.lcpLen y z, h.2.1, by rw [h.2.2, levenshteinDist_self]⟩

/-- `lcpHamming k y z ≤ lcpEdit k y z` since substitutions are unit-cost edits. -/
theorem lcpHamming_le_lcpEdit [DecidableEq α] (k : ℕ) (y z : List α) :
    lcpHamming k y z ≤ lcpEdit k y z := by
  rw [le_lcpEdit_iff]
  have h := le_lcpHamming_iff.mp (le_refl (lcpHamming k y z))
  refine ⟨h.1, lcpHamming k y z, h.2.1, ?_⟩
  have hlen : (y.take (lcpHamming k y z)).length = (z.take (lcpHamming k y z)).length := by
    rw [List.length_take_of_le h.1, List.length_take_of_le h.2.1]
  exact (levenshteinDist_le_hammingPrefixCount hlen).trans h.2.2

/-- Permuted LCP array with `k` Levenshtein edit errors (`main.tex:407`):
`PLCP_k[i] = max_{j < |x|, j ∉ S_{i,k}} lcp_k^{edit}(x[i..], x[j..])`. -/
@[expose] def plcpEdit [DecidableEq α] (k : ℕ) (x : List α) (i : ℕ) : ℕ :=
  ((Finset.range x.length).filter fun j => ¬ exclWindow i k j).sup
    fun j => lcpEdit k (x.drop i) (x.drop j)

/-- Any position `j < x.length` outside `S_{i,k}` lower-bounds `plcpEdit k x i`. -/
theorem le_plcpEdit_of_not_excl [DecidableEq α] {k i j : ℕ} {x : List α}
    (hj : j < x.length) (hne : ¬ exclWindow i k j) :
    lcpEdit k (x.drop i) (x.drop j) ≤ plcpEdit k x i :=
  Finset.le_sup (f := fun j => lcpEdit k (x.drop i) (x.drop j))
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hne⟩)

/-- Upper-bound characterization of `plcpEdit k x i`. -/
theorem plcpEdit_le_iff [DecidableEq α] {k i m : ℕ} {x : List α} :
    plcpEdit k x i ≤ m ↔
      ∀ j < x.length, ¬ exclWindow i k j → lcpEdit k (x.drop i) (x.drop j) ≤ m := by
  unfold plcpEdit
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h j hj hne => h j ⟨hj, hne⟩, fun h j ⟨hj, hne⟩ => h j hj hne⟩

/-- Strict upper-bound characterization of `plcpEdit k x i` for `m ≥ 1`. -/
theorem plcpEdit_lt_iff [DecidableEq α] {k i m : ℕ} {x : List α} (hm : 1 ≤ m) :
    plcpEdit k x i < m ↔
      ∀ j < x.length, ¬ exclWindow i k j → lcpEdit k (x.drop i) (x.drop j) < m := by
  constructor
  · intro hlt j hj hne
    exact lt_of_le_of_lt (le_plcpEdit_of_not_excl hj hne) hlt
  · intro hall
    have hle : plcpEdit k x i ≤ m - 1 :=
      plcpEdit_le_iff.mpr fun j hj hne => Nat.le_sub_one_of_lt (hall j hj hne)
    omega

/-- Lower-bound characterization of `plcpEdit k x i` for `m ≥ 1`. -/
theorem le_plcpEdit_iff [DecidableEq α] {k i m : ℕ} {x : List α} (hm : 1 ≤ m) :
    m ≤ plcpEdit k x i ↔
      ∃ j < x.length, ¬ exclWindow i k j ∧ m ≤ lcpEdit k (x.drop i) (x.drop j) := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hlt := (plcpEdit_lt_iff hm).mpr hno
    omega
  · rintro ⟨j, hj, hne, hle⟩
    exact hle.trans (le_plcpEdit_of_not_excl hj hne)

/-- `plcpEdit` vanishes when every position of `x` lies inside `S_{i,k}`. -/
theorem plcpEdit_eq_zero_of_forall_excl [DecidableEq α] {k i : ℕ} {x : List α}
    (h : ∀ j < x.length, exclWindow i k j) :
    plcpEdit k x i = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [plcpEdit_le_iff]
  intro j hj hne
  exact absurd (h j hj) hne

/-- Exact specification of the output `(plcpArr, posArr)` of Problem `PLCP with k-Errors`
under Levenshtein edit distance (`main.tex:218-219`, `main.tex:407`). -/
structure IsPlcpEditSolution [DecidableEq α] (k : ℕ) (x : List α)
    (plcpArr posArr : List ℕ) : Prop where
  /-- Length of `PLCP_k` equals `|x|`. -/
  len_plcp : plcpArr.length = x.length
  /-- Length of `P_k` equals `|x|`. -/
  len_pos : posArr.length = x.length
  /-- Every entry of `PLCP_k` equals `plcpEdit k x i`. -/
  plcp_eq : ∀ (i : ℕ) (hi : i < x.length), plcpArr[i]'(len_plcp ▸ hi) = plcpEdit k x i
  /-- Whenever there exists a position outside `S_{i,k}`, `P_k[i]` is such a position
  realizing `PLCP_k[i]`. -/
  pos_valid : ∀ (i : ℕ) (hi : i < x.length),
    (∃ j < x.length, ¬ exclWindow i k j) →
    let j := posArr[i]'(len_pos ▸ hi)
    let ℓ := plcpArr[i]'(len_plcp ▸ hi)
    j < x.length ∧ ¬ exclWindow i k j ∧
      ℓ ≤ x.length - i ∧
      ∃ ℓ' ≤ x.length - j, levenshteinDist ((x.drop i).take ℓ) ((x.drop j).take ℓ') ≤ k

end SuffixAndPLCP

section ApplicationsDefs

variable {α : Type*} [DecidableEq α]

/-- Hamming `k`-mappability of the length-`m` substring `x[i..i+m-1]` (`main.tex:445`):
number of positions `j ≠ i` with `j + m ≤ |x|` whose length-`m` substring has Hamming distance
at most `k` from `x[i..i+m-1]`. -/
@[expose] def mappabilityHamming (k : ℕ) (x : List α) (m i : ℕ) : ℕ :=
  (((Finset.range (x.length + 1 - m)).erase i).filter fun j =>
    hammingPrefixCount ((x.drop i).take m) ((x.drop j).take m) ≤ k).card

/-- Edit-distance `k`-mappability of the length-`m` substring `x[i..i+m-1]` (`main.tex:445`):
number of positions `j ∉ S_{i,k}` (`j < |x|`) at which some substring starting at `j` has
Levenshtein edit distance at most `k` from `x[i..i+m-1]`. -/
@[expose] def mappabilityEdit (k : ℕ) (x : List α) (m i : ℕ) : ℕ :=
  (((Finset.range x.length).filter fun j => ¬ exclWindow i k j).filter fun j =>
    hasEditPrefixMatch k (x.drop i) (x.drop j) m = true).card

/-- Number of length-`m` substrings of `x` (`0 ≤ i ≤ |x| - m`, `1 ≤ m ≤ |x|`) whose Hamming
`k`-mappability equals `0` (`main.tex:445`). -/
@[expose] def uniqueSubstringsHamming (k : ℕ) (x : List α) (m : ℕ) : ℕ :=
  if 1 ≤ m ∧ m ≤ x.length then
    ((Finset.range (x.length + 1 - m)).filter fun i => mappabilityHamming k x m i = 0).card
  else 0

/-- Number of length-`m` substrings of `x` (`0 ≤ i ≤ |x| - m`, `1 ≤ m ≤ |x|`) whose edit
`k`-mappability equals `0` (`main.tex:445`). -/
@[expose] def uniqueSubstringsEdit (k : ℕ) (x : List α) (m : ℕ) : ℕ :=
  if 1 ≤ m ∧ m ≤ x.length then
    ((Finset.range (x.length + 1 - m)).filter fun i => mappabilityEdit k x m i = 0).card
  else 0

/-- Minimal substring length `m ∈ {1, ..., |x|}` forcing at least `μ` length-`m` substrings
to have `k`-mappability equal to `0` (`0` if no such `m` exists; `main.tex:445-451`). -/
@[expose] def genomeMappabilityQuery (count : ℕ → ℕ) (n μ : ℕ) : ℕ :=
  let s := (Finset.Icc 1 n).filter fun m => μ ≤ count m
  if h : s.Nonempty then s.min' h else 0

/-- Array `Λ_{x,y}[i] = max_{0 ≤ j < |y|} lcp_k(x[i..], y[j..])` under Hamming distance
(`main.tex:463`). -/
@[expose] def lambdaHamming (k : ℕ) (x y : List α) (i : ℕ) : ℕ :=
  (Finset.range y.length).sup fun j => lcpHamming k (x.drop i) (y.drop j)

/-- Array `Λ_{x,y}[i] = max_{0 ≤ j < |y|} lcp_k^{edit}(x[i..], y[j..])` under Levenshtein
edit distance (`main.tex:463-465`). -/
@[expose] def lambdaEdit (k : ℕ) (x y : List α) (i : ℕ) : ℕ :=
  (Finset.range y.length).sup fun j => lcpEdit k (x.drop i) (y.drop j)

/-- Average `k`-error common substring score `ACS_k(x, y) = (1 / |x|) ∑_{i < |x|} Λ_{x,y}[i]`
(Ulitsky et al. 2006; `main.tex:461`). -/
@[expose] noncomputable def acsScore (lam : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (∑ i ∈ Finset.range n, (lam i : ℝ)) / (n : ℝ)

/-- Induced average `k`-error common substring dissimilarity `Dist_k(x, y)` computed in `O(|x|+|y|)`
from `Λ_{x,y}`, `Λ_{y,x}`, `Λ_{x,x}`, and `Λ_{y,y}` (Ulitsky et al. 2006; `main.tex:461`). -/
@[expose] noncomputable def acsDist (lamXY lamYX lamXX lamYY : ℕ → ℕ) (nx ny : ℕ) : ℝ :=
  let sXY := acsScore lamXY nx
  let sYX := acsScore lamYX ny
  let sXX := acsScore lamXX nx
  let sYY := acsScore lamYY ny
  (1 / 2 : ℝ) * (Real.log ny / sXY + Real.log nx / sYX) -
    (1 / 2 : ℝ) * (Real.log nx / sXX + Real.log ny / sYY)

/-- Longest common substring length with `k`-errors between `x` and `y` (`main.tex:475-477`):
`max_{0 ≤ i < |x|} Λ_{x,y}[i]`. -/
@[expose] def lcsWithErrors (lamXY : ℕ → ℕ) (nx : ℕ) : ℕ :=
  (Finset.range nx).sup lamXY

/-- Maximal longest suffix/prefix overlap length of string `s_a` against all other strings `s_b`
(`b ≠ a`) within Hamming distance `k` (`main.tex:485-487`). -/
@[expose] def maxOverlapHamming (k : ℕ) (S : List (List α)) (a : ℕ) : ℕ :=
  let sa := S.getD a []
  ((Finset.range (sa.length + 1)).filter fun p =>
    (List.range S.length).any fun b =>
      decide (b ≠ a ∧
        let L := sa.length - p
        L ≤ (S.getD b []).length ∧
          hammingPrefixCount (sa.drop p) ((S.getD b []).take L) ≤ k)).sup
    fun p => sa.length - p

/-- Maximal longest suffix/prefix overlap length of string `s_a` against all other strings `s_b`
(`b ≠ a`) within Levenshtein edit distance `k` (`main.tex:485-487`). -/
@[expose] def maxOverlapEdit (k : ℕ) (S : List (List α)) (a : ℕ) : ℕ :=
  let sa := S.getD a []
  ((Finset.range (sa.length + 1)).filter fun p =>
    (List.range S.length).any fun b =>
      decide (b ≠ a) && hasEditPrefixMatch k (sa.drop p) (S.getD b []) (sa.length - p)).sup
    fun p => sa.length - p

/-- Characterization of `mappabilityHamming k x m i = 0`. -/
theorem mappabilityHamming_eq_zero_iff {k m i : ℕ} {x : List α} :
    mappabilityHamming k x m i = 0 ↔
      ∀ j < x.length + 1 - m, j ≠ i →
        k < hammingPrefixCount ((x.drop i).take m) ((x.drop j).take m) := by
  unfold mappabilityHamming
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_erase, Finset.mem_range, not_le]
  exact ⟨fun h j hj hne => h ⟨hne, hj⟩, fun h j ⟨hne, hj⟩ => h j hj hne⟩

/-- Characterization of `mappabilityEdit k x m i = 0`. -/
theorem mappabilityEdit_eq_zero_iff {k m i : ℕ} {x : List α} :
    mappabilityEdit k x m i = 0 ↔
      ∀ j < x.length, ¬ exclWindow i k j →
        hasEditPrefixMatch k (x.drop i) (x.drop j) m ≠ true := by
  unfold mappabilityEdit
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h j hj hne => h ⟨hj, hne⟩, fun h j ⟨hj, hne⟩ => h j hj hne⟩

/-- Value of `uniqueSubstringsHamming` on valid lengths `1 ≤ m ≤ x.length`. -/
theorem uniqueSubstringsHamming_eq_card_of_bounds {k m : ℕ} {x : List α}
    (h1 : 1 ≤ m) (h2 : m ≤ x.length) :
    uniqueSubstringsHamming k x m =
      ((Finset.range (x.length + 1 - m)).filter fun i => mappabilityHamming k x m i = 0).card := by
  unfold uniqueSubstringsHamming
  simp [h1, h2]

/-- `uniqueSubstringsHamming` vanishes outside `1 ≤ m ≤ x.length`. -/
theorem uniqueSubstringsHamming_eq_zero_of_not_bounds {k m : ℕ} {x : List α}
    (h : ¬ (1 ≤ m ∧ m ≤ x.length)) :
    uniqueSubstringsHamming k x m = 0 := by
  unfold uniqueSubstringsHamming
  simp [h]

/-- Value of `uniqueSubstringsEdit` on valid lengths `1 ≤ m ≤ x.length`. -/
theorem uniqueSubstringsEdit_eq_card_of_bounds {k m : ℕ} {x : List α}
    (h1 : 1 ≤ m) (h2 : m ≤ x.length) :
    uniqueSubstringsEdit k x m =
      ((Finset.range (x.length + 1 - m)).filter fun i => mappabilityEdit k x m i = 0).card := by
  unfold uniqueSubstringsEdit
  simp [h1, h2]

/-- `uniqueSubstringsEdit` vanishes outside `1 ≤ m ≤ x.length`. -/
theorem uniqueSubstringsEdit_eq_zero_of_not_bounds {k m : ℕ} {x : List α}
    (h : ¬ (1 ≤ m ∧ m ≤ x.length)) :
    uniqueSubstringsEdit k x m = 0 := by
  unfold uniqueSubstringsEdit
  simp [h]

/-- Congruence of `genomeMappabilityQuery` under count-function agreement on `[1, n]`. -/
theorem genomeMappabilityQuery_congr {c₁ c₂ : ℕ → ℕ} {n μ : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → c₁ m = c₂ m) :
    genomeMappabilityQuery c₁ n μ = genomeMappabilityQuery c₂ n μ := by
  unfold genomeMappabilityQuery
  have hset : ((Finset.Icc 1 n).filter fun m => μ ≤ c₁ m) =
      ((Finset.Icc 1 n).filter fun m => μ ≤ c₂ m) := by
    refine Finset.filter_congr fun m hm => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    rw [h m h1 h2]
  simp only [hset]

/-- `genomeMappabilityQuery count n μ = 0` iff every `m ∈ [1, n]` has `count m < μ`. -/
theorem genomeMappabilityQuery_eq_zero_iff {count : ℕ → ℕ} {n μ : ℕ} :
    genomeMappabilityQuery count n μ = 0 ↔ ∀ m, 1 ≤ m → m ≤ n → count m < μ := by
  unfold genomeMappabilityQuery
  dsimp only
  split_ifs with hne
  · constructor
    · intro h0
      have hmem : 0 ∈ (Finset.Icc 1 n).filter fun m => μ ≤ count m := h0 ▸ Finset.min'_mem _ hne
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
      omega
    · intro hall
      obtain ⟨m, hm⟩ := hne
      have hmf := Finset.mem_filter.mp hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmf.1
      have := hall m h1 h2
      omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    simp only [Finset.mem_Icc, not_le, and_imp] at hne
    exact ⟨fun _ => hne, fun _ => rfl⟩

/-- Exact value of `genomeMappabilityQuery` at the least feasible length `m₀ ∈ [1, n]`. -/
theorem genomeMappabilityQuery_eq_of_isLeast {count : ℕ → ℕ} {n μ m₀ : ℕ}
    (h1 : 1 ≤ m₀) (h2 : m₀ ≤ n) (hge : μ ≤ count m₀)
    (hmin : ∀ m, 1 ≤ m → m < m₀ → count m < μ) :
    genomeMappabilityQuery count n μ = m₀ := by
  unfold genomeMappabilityQuery
  dsimp only
  have hm0 : m₀ ∈ (Finset.Icc 1 n).filter fun m => μ ≤ count m :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hge⟩
  have hne : ((Finset.Icc 1 n).filter fun m => μ ≤ count m).Nonempty := ⟨m₀, hm0⟩
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.min'_le _ _ hm0
  · refine Finset.le_min' _ _ _ fun m hm => ?_
    have hmf := Finset.mem_filter.mp hm
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hmf.1
    by_contra hlt
    have := hmin m hm1 (by omega)
    omega

/-- Any index `j < y.length` lower-bounds `lambdaHamming k x y i`. -/
theorem le_lambdaHamming_of_lt {k i j : ℕ} {x y : List α} (hj : j < y.length) :
    lcpHamming k (x.drop i) (y.drop j) ≤ lambdaHamming k x y i :=
  Finset.le_sup (f := fun j => lcpHamming k (x.drop i) (y.drop j)) (Finset.mem_range.mpr hj)

/-- Upper-bound characterization of `lambdaHamming k x y i`. -/
theorem lambdaHamming_le_iff {k i m : ℕ} {x y : List α} :
    lambdaHamming k x y i ≤ m ↔ ∀ j < y.length, lcpHamming k (x.drop i) (y.drop j) ≤ m := by
  unfold lambdaHamming
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_range]

/-- Lower-bound characterization of `lambdaHamming k x y i` for `m ≥ 1`. -/
theorem le_lambdaHamming_iff {k i m : ℕ} {x y : List α} (hm : 1 ≤ m) :
    m ≤ lambdaHamming k x y i ↔ ∃ j < y.length, m ≤ lcpHamming k (x.drop i) (y.drop j) := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hup : lambdaHamming k x y i ≤ m - 1 :=
      lambdaHamming_le_iff.mpr fun j hj => Nat.le_sub_one_of_lt (hno j hj)
    omega
  · rintro ⟨j, hj, hle⟩
    exact hle.trans (le_lambdaHamming_of_lt hj)

/-- Any index `j < y.length` lower-bounds `lambdaEdit k x y i`. -/
theorem le_lambdaEdit_of_lt {k i j : ℕ} {x y : List α} (hj : j < y.length) :
    lcpEdit k (x.drop i) (y.drop j) ≤ lambdaEdit k x y i :=
  Finset.le_sup (f := fun j => lcpEdit k (x.drop i) (y.drop j)) (Finset.mem_range.mpr hj)

/-- Upper-bound characterization of `lambdaEdit k x y i`. -/
theorem lambdaEdit_le_iff {k i m : ℕ} {x y : List α} :
    lambdaEdit k x y i ≤ m ↔ ∀ j < y.length, lcpEdit k (x.drop i) (y.drop j) ≤ m := by
  unfold lambdaEdit
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_range]

/-- Lower-bound characterization of `lambdaEdit k x y i` for `m ≥ 1`. -/
theorem le_lambdaEdit_iff {k i m : ℕ} {x y : List α} (hm : 1 ≤ m) :
    m ≤ lambdaEdit k x y i ↔ ∃ j < y.length, m ≤ lcpEdit k (x.drop i) (y.drop j) := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hup : lambdaEdit k x y i ≤ m - 1 :=
      lambdaEdit_le_iff.mpr fun j hj => Nat.le_sub_one_of_lt (hno j hj)
    omega
  · rintro ⟨j, hj, hle⟩
    exact hle.trans (le_lambdaEdit_of_lt hj)

/-- Congruence of `acsScore` under agreement on `[0, n)`. -/
theorem acsScore_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    acsScore f n = acsScore g n := by
  unfold acsScore
  split_ifs
  · rfl
  · congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- Congruence of `acsDist` under pointwise agreement on the four `Λ` arrays. -/
theorem acsDist_congr {fXY gXY fYX gYX fXX gXX fYY gYY : ℕ → ℕ} {nx ny : ℕ}
    (h1 : ∀ i < nx, fXY i = gXY i) (h2 : ∀ j < ny, fYX j = gYX j)
    (h3 : ∀ i < nx, fXX i = gXX i) (h4 : ∀ j < ny, fYY j = gYY j) :
    acsDist fXY fYX fXX fYY nx ny = acsDist gXY gYX gXX gYY nx ny := by
  unfold acsDist
  rw [acsScore_congr h1, acsScore_congr h2, acsScore_congr h3, acsScore_congr h4]

/-- Any position `i < nx` lower-bounds `lcsWithErrors lamXY nx`. -/
theorem le_lcsWithErrors_of_lt {lamXY : ℕ → ℕ} {nx i : ℕ} (hi : i < nx) :
    lamXY i ≤ lcsWithErrors lamXY nx :=
  Finset.le_sup (f := lamXY) (Finset.mem_range.mpr hi)

/-- Upper-bound characterization of `lcsWithErrors lamXY nx`. -/
theorem lcsWithErrors_le_iff {lamXY : ℕ → ℕ} {nx m : ℕ} :
    lcsWithErrors lamXY nx ≤ m ↔ ∀ i < nx, lamXY i ≤ m := by
  unfold lcsWithErrors
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_range]

/-- Lower-bound characterization of `lcsWithErrors lamXY nx` for `m ≥ 1`. -/
theorem le_lcsWithErrors_iff {lamXY : ℕ → ℕ} {nx m : ℕ} (hm : 1 ≤ m) :
    m ≤ lcsWithErrors lamXY nx ↔ ∃ i < nx, m ≤ lamXY i := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hup : lcsWithErrors lamXY nx ≤ m - 1 :=
      lcsWithErrors_le_iff.mpr fun i hi => Nat.le_sub_one_of_lt (hno i hi)
    omega
  · rintro ⟨i, hi, hle⟩
    exact hle.trans (le_lcsWithErrors_of_lt hi)

/-- Congruence of `lcsWithErrors` under agreement on `[0, nx)`. -/
theorem lcsWithErrors_congr {f g : ℕ → ℕ} {nx : ℕ} (h : ∀ i < nx, f i = g i) :
    lcsWithErrors f nx = lcsWithErrors g nx := by
  unfold lcsWithErrors
  exact Finset.sup_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

/-- Any witnessing overlap under Hamming distance lower-bounds `maxOverlapHamming`. -/
theorem le_maxOverlapHamming_of_witness {k a p b : ℕ} {S : List (List α)}
    (hp : p ≤ (S.getD a []).length) (hb : b < S.length) (hne : b ≠ a)
    (hlen : (S.getD a []).length - p ≤ (S.getD b []).length)
    (hd : hammingPrefixCount ((S.getD a []).drop p)
      ((S.getD b []).take ((S.getD a []).length - p)) ≤ k) :
    (S.getD a []).length - p ≤ maxOverlapHamming k S a := by
  unfold maxOverlapHamming
  dsimp only
  refine Finset.le_sup (f := fun p => (S.getD a []).length - p) ?_
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  rw [List.any_eq_true]
  exact ⟨b, List.mem_range.mpr hb, by simp only [decide_eq_true_eq]; exact ⟨hne, hlen, hd⟩⟩

/-- Upper-bound characterization of `maxOverlapHamming`. -/
theorem maxOverlapHamming_le_iff {k a m : ℕ} {S : List (List α)} :
    maxOverlapHamming k S a ≤ m ↔
      ∀ p ≤ (S.getD a []).length,
        (∃ b < S.length, b ≠ a ∧
          (S.getD a []).length - p ≤ (S.getD b []).length ∧
          hammingPrefixCount ((S.getD a []).drop p)
            ((S.getD b []).take ((S.getD a []).length - p)) ≤ k) →
        (S.getD a []).length - p ≤ m := by
  unfold maxOverlapHamming
  dsimp only
  rw [Finset.sup_le_iff]
  constructor
  · intro h p hp ⟨b, hb, hne, hlen, hd⟩
    refine h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
    rw [List.any_eq_true]
    exact ⟨b, List.mem_range.mpr hb, by simp only [decide_eq_true_eq]; exact ⟨hne, hlen, hd⟩⟩
  · intro h p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_r, hany⟩
    rw [List.any_eq_true] at hany
    rcases hany with ⟨b, hb_r, hb_cond⟩
    simp only [decide_eq_true_eq] at hb_cond
    exact h p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_r))
      ⟨b, List.mem_range.mp hb_r, hb_cond⟩

/-- Any witnessing overlap under Levenshtein edit distance lower-bounds `maxOverlapEdit`. -/
theorem le_maxOverlapEdit_of_witness {k a p b : ℕ} {S : List (List α)}
    (hp : p ≤ (S.getD a []).length) (hb : b < S.length) (hne : b ≠ a)
    (hm : hasEditPrefixMatch k ((S.getD a []).drop p) (S.getD b [])
      ((S.getD a []).length - p) = true) :
    (S.getD a []).length - p ≤ maxOverlapEdit k S a := by
  unfold maxOverlapEdit
  dsimp only
  refine Finset.le_sup (f := fun p => (S.getD a []).length - p) ?_
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  rw [List.any_eq_true]
  exact ⟨b, List.mem_range.mpr hb, by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hne, hm⟩⟩

/-- Upper-bound characterization of `maxOverlapEdit`. -/
theorem maxOverlapEdit_le_iff {k a m : ℕ} {S : List (List α)} :
    maxOverlapEdit k S a ≤ m ↔
      ∀ p ≤ (S.getD a []).length,
        (∃ b < S.length, b ≠ a ∧
          hasEditPrefixMatch k ((S.getD a []).drop p) (S.getD b [])
            ((S.getD a []).length - p) = true) →
        (S.getD a []).length - p ≤ m := by
  unfold maxOverlapEdit
  dsimp only
  rw [Finset.sup_le_iff]
  constructor
  · intro h p hp ⟨b, hb, hne, hm⟩
    refine h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
    rw [List.any_eq_true]
    exact ⟨b, List.mem_range.mpr hb, by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hne, hm⟩⟩
  · intro h p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_r, hany⟩
    rw [List.any_eq_true] at hany
    rcases hany with ⟨b, hb_r, hb_cond⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb_cond
    exact h p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_r))
      ⟨b, List.mem_range.mp hb_r, hb_cond⟩

end ApplicationsDefs

section AlgebraicRemarks

private theorem logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

private theorem two_le_logb_two_of_four_le {n : ℕ} (hn : 4 ≤ n) : (2 : ℝ) ≤ Real.logb 2 n := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    (2 : ℝ) = Real.logb 2 4 := logb_two_four.symm
    _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn4

private theorem one_le_logb_two_logb_two {n : ℕ} (hn : 4 ≤ n) :
    (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
  have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  rw [← h2]
  exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
    (two_le_logb_two_of_four_le hn)

/-- Standing regime equivalence (`main.tex:221`): for `n ≥ 4` (so `log_2(log_2 n) > 0`),
`c ≥ 1`, and `k : ℕ`,
`n * (log_2 n)^k ≤ c * n^2 ↔ k * log_2(log_2 n) ≤ log_2(c * n) ↔
k ≤ (log_2 c + log_2 n) / log_2(log_2 n)`. -/
theorem standingRegime_iff {n : ℕ} (hn : 4 ≤ n) {c : ℝ} (hc : 1 ≤ c) (k : ℕ) :
    ((n : ℝ) * (Real.logb 2 n) ^ k ≤ c * (n : ℝ) ^ 2 ↔
      (k : ℝ) * Real.logb 2 (Real.logb 2 n) ≤ Real.logb 2 (c * n)) ∧
    ((k : ℝ) * Real.logb 2 (Real.logb 2 n) ≤ Real.logb 2 (c * n) ↔
      (k : ℝ) ≤ (Real.logb 2 c + Real.logb 2 n) / Real.logb 2 (Real.logb 2 n)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : (0 : ℝ) < Real.logb 2 n := by linarith [two_le_logb_two_of_four_le hn]
  have hloglogn_pos : (0 : ℝ) < Real.logb 2 (Real.logb 2 n) := by
    linarith [one_le_logb_two_logb_two hn]
  have hc_pos : (0 : ℝ) < c := by linarith
  constructor
  · have h1 : (n : ℝ) * (Real.logb 2 n) ^ k ≤ c * (n : ℝ) ^ 2 ↔
        (Real.logb 2 n) ^ k ≤ c * n := by
      constructor
      · intro h
        have h' : (n : ℝ) * (Real.logb 2 n) ^ k ≤ (n : ℝ) * (c * n) := by linarith
        exact le_of_mul_le_mul_left h' hn_pos
      · intro h
        have h' := mul_le_mul_of_nonneg_left h hn_pos.le
        linarith
    rw [h1]
    have hpow_pos : (0 : ℝ) < (Real.logb 2 n) ^ k := pow_pos hlogn_pos k
    have hcn_pos : (0 : ℝ) < c * n := mul_pos hc_pos hn_pos
    rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpow_pos hcn_pos, Real.logb_pow]
  · rw [le_div_iff₀ hloglogn_pos, Real.logb_mul hc_pos.ne' hn_pos.ne']

/-- Remark (`main.tex:393-395`): for any real `x ≥ 1` (in particular `x = α * σ`) and any `k : ℕ`,
`x ^ k / k! ≤ x ^ x`. -/
theorem remark_factorial_bound {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    x ^ k / (Nat.factorial k : ℝ) ≤ x ^ x := by
  have hx_pos : 0 < x := by linarith
  let m : ℕ := Nat.floor x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  -- Step 1: `k ↦ x^k / k!` is maximized at `m = ⌊x⌋`.
  have hmax : x ^ k / (Nat.factorial k : ℝ) ≤ x ^ m / (Nat.factorial m : ℝ) := by
    rcases le_total k m with hkm | hmk
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
      have hinc : ∀ j : ℕ, k + j ≤ m →
          x ^ k / (Nat.factorial k : ℝ) ≤ x ^ (k + j) / (Nat.factorial (k + j) : ℝ) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hstep : x ^ (k + j) / (Nat.factorial (k + j) : ℝ) ≤
              x ^ (k + j + 1) / (Nat.factorial (k + j + 1) : ℝ) := by
            have hkj : ((k + j + 1 : ℕ) : ℝ) ≤ x :=
              (Nat.cast_le.mpr (by omega : k + j + 1 ≤ m)).trans hm_le
            have hfac : (Nat.factorial (k + j + 1) : ℝ) =
                ((k + j + 1 : ℕ) : ℝ) * (Nat.factorial (k + j) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            rw [pow_succ, hfac, div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hkj (pow_nonneg hx_pos.le (k + j))
            have hmul2 := mul_le_mul_of_nonneg_right hmul
              (show (0 : ℝ) ≤ (Nat.factorial (k + j) : ℝ) by positivity)
            linarith
          exact (ih (by omega)).trans hstep
      simpa only [← hd] using hinc d (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
      have hdec : ∀ j : ℕ,
          x ^ (m + j) / (Nat.factorial (m + j) : ℝ) ≤ x ^ m / (Nat.factorial m : ℝ) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hstep : x ^ (m + j + 1) / (Nat.factorial (m + j + 1) : ℝ) ≤
              x ^ (m + j) / (Nat.factorial (m + j) : ℝ) := by
            have hmj : x ≤ ((m + j + 1 : ℕ) : ℝ) := by
              have : (m : ℝ) + 1 ≤ ((m + j + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact hx_lt.le.trans this
            have hfac : (Nat.factorial (m + j + 1) : ℝ) =
                ((m + j + 1 : ℕ) : ℝ) * (Nat.factorial (m + j) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            rw [pow_succ, hfac, div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hmj (pow_nonneg hx_pos.le (m + j))
            have hmul2 := mul_le_mul_of_nonneg_right hmul
              (show (0 : ℝ) ≤ (Nat.factorial (m + j) : ℝ) by positivity)
            linarith
          exact hstep.trans ih
      simpa only [← hd] using hdec d
  -- Step 2: `x^m / m! ≤ x^m ≤ x^x` since `m! ≥ 1` and `x ≥ 1`.
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdiv : x ^ m / (Nat.factorial m : ℝ) ≤ x ^ m :=
    div_le_self (pow_nonneg hx_pos.le m) hfac1
  have hrpow : x ^ m ≤ x ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx hm_le
  exact hmax.trans (hdiv.trans hrpow)

/-- Remark `rem:bille` (`main.tex:397-399`): for `|p| ≤ α * log_2 n`, `w ≥ c_w * log_2 n`
(`c_w > 0`), and fixed alphabet size `σ ≥ 2`, the Bille–Gørtz–Skjoldjensen query bound
`|p| * log_2 σ / w + log_2 |p| + log_2(log_2 σ)` is `O(log_2(log_2 n))`. -/
theorem remark_bille_query_bound {α cw : ℝ} (hα : 1 ≤ α) (hcw : 0 < cw)
    {σ : ℕ} (hσ : 2 ≤ σ) :
    ∃ C > 0, ∀ {n p w : ℕ}, 4 ≤ n → 1 ≤ p → (p : ℝ) ≤ α * Real.logb 2 n →
      cw * Real.logb 2 n ≤ (w : ℝ) →
      (p : ℝ) * Real.logb 2 σ / (w : ℝ) + Real.logb 2 p +
          Real.logb 2 (Real.logb 2 σ) ≤
        C * Real.logb 2 (Real.logb 2 n) := by
  have hσ2 : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hlogσ_ge1 : (1 : ℝ) ≤ Real.logb 2 σ := by
    have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h2]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hσ2
  have hlogσ_pos : (0 : ℝ) < Real.logb 2 σ := by linarith
  have hloglogσ_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 σ) :=
    Real.logb_nonneg (by norm_num) hlogσ_ge1
  have hlogα_nonneg : 0 ≤ Real.logb 2 α := Real.logb_nonneg (by norm_num) hα
  refine ⟨α * Real.logb 2 σ / cw + Real.logb 2 α + 1 + Real.logb 2 (Real.logb 2 σ),
    by positivity, ?_⟩
  intro n p w hn hp hple hwge
  have hlogn_ge2 : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two_of_four_le hn
  have hlogn_pos : (0 : ℝ) < Real.logb 2 n := by linarith
  have hloglogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_logb_two_logb_two hn
  have hw_pos : (0 : ℝ) < w := by nlinarith
  have hterm1 : (p : ℝ) * Real.logb 2 σ / (w : ℝ) ≤ α * Real.logb 2 σ / cw := by
    rw [div_le_div_iff₀ hw_pos hcw]
    have h1 : (p : ℝ) * (Real.logb 2 σ * cw) ≤ (α * Real.logb 2 n) * (Real.logb 2 σ * cw) :=
      mul_le_mul_of_nonneg_right hple (by positivity)
    have h2 : (α * Real.logb 2 σ) * (cw * Real.logb 2 n) ≤ (α * Real.logb 2 σ) * (w : ℝ) :=
      mul_le_mul_of_nonneg_left hwge (by positivity)
    linarith
  have hp_pos : (0 : ℝ) < p := by positivity
  have hterm2 : Real.logb 2 p ≤ Real.logb 2 α + Real.logb 2 (Real.logb 2 n) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp_pos hple
    rwa [Real.logb_mul (by linarith) hlogn_pos.ne'] at h
  have hterm1' : α * Real.logb 2 σ / cw ≤
      (α * Real.logb 2 σ / cw) * Real.logb 2 (Real.logb 2 n) :=
    le_mul_of_one_le_right (by positivity) hloglogn_ge1
  have hlogα' : Real.logb 2 α ≤ Real.logb 2 α * Real.logb 2 (Real.logb 2 n) :=
    le_mul_of_one_le_right hlogα_nonneg hloglogn_ge1
  have hloglogσ' : Real.logb 2 (Real.logb 2 σ) ≤
      Real.logb 2 (Real.logb 2 σ) * Real.logb 2 (Real.logb 2 n) :=
    le_mul_of_one_le_right hloglogσ_nonneg hloglogn_ge1
  linarith

end AlgebraicRemarks

end Papers.arxiv_1801_04425
