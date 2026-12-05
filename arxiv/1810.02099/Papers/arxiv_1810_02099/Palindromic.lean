module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.Defs
public import CslibFrontier.Algorithms.Lean.Palindrome.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix

import CslibFrontier.Foundations.Data.List.Palindrome
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Longest Palindromic-Preserved Common Factor (`arXiv:1810.02099`, Section 4)

This module formalizes the combinatorial theory and algorithm `lPalcf` of Section 4 of
`arXiv:1810.02099`:

* **Observation 3 (`obs:pal`, `main.tex:354-356`)**: every palindromic factor common to `x` and `y`
  is a factor of a maximal palindrome of `x` with the same center and of a maximal palindrome of
  `y` with the same center (`observation_pal`).
* **Algorithm `lPalcf` (`main.tex:338-363`)**: collecting right halves of maximal odd-length and
  even-length palindromes (`oddHalves`, `evenHalves`), lexicographically sorting the combined
  tagged list `L`, and taking the maximum consecutive cross-string longest common prefix
  (`maxAdjCrossLcp`). We prove:
  - `maxAdjCrossLcp_eq_maxCrossLcp`: consecutive opposite-source entries in any sorted permutation
    of `L` attain the global maximum pairwise LCP across `x` and `y`.
  - `lpalcfOdd_eq_alg`, `lpalcfEven_eq_alg`, `lpalcf_eq_alg`: exact correctness for odd-length,
    even-length, and general palindromic common factors (including the `ℓ = 0` empty-intersection
    boundary case).
* **LCP-truncation bridge** (`lcpLen_extract_eq_min_lcpLen_drop`): connects the pairwise right-half
  LCP to truncated suffix LCPs on the concatenated sentinel string `x ++ [s₁] ++ y ++ [s₂]`, used
  by the `O(|x| + |y|)` Word-RAM implementation.
* **Example 4 (`main.tex:367-385`)**: concrete verification for `x = ababaa` and `y = bababb`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.Algorithms.Lean.Palindrome

variable {α : Type*}

/-! ## Observation 3: Maximal Palindrome Containment (`main.tex:354-356`) -/

/-- Any palindromic factor `x.extract a b` (`a ≤ b ≤ x.length`) is a factor of the maximal
palindrome `maxPalindrome x (a + b)` centered at the same center `a + b` (in `Cslib` double-index
coordinates, corresponding to center `(a + b - 1) / 2` in 0-indexed inclusive notation). -/
theorem extract_isInfix_maxPalindrome [DecidableEq α] {x : List α} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ x.length) (hpal : (x.extract a b).Palindrome) :
    x.extract a b <:+: maxPalindrome x (a + b) := by
  have hle : b - a ≤ 2 * radius x (a + b) + (a + b) % 2 :=
    (palindrome_extract_iff_le_radius hab hb).mp hpal
  have hr_half : radius x (a + b) ≤ (a + b) / 2 := radius_le_half x (a + b)
  have hr_right : (a + b + 1) / 2 + radius x (a + b) ≤ x.length :=
    add_radius_le_length x (by omega)
  have hL : (a + b) / 2 - radius x (a + b) ≤ a := by omega
  have hR : b ≤ (a + b + 1) / 2 + radius x (a + b) := by omega
  have hsub : (maxPalindrome x (a + b)).extract
      (a - ((a + b) / 2 - radius x (a + b)))
      (b - ((a + b) / 2 - radius x (a + b))) = x.extract a b := by
    unfold maxPalindrome
    rw [List.extract_extract x (by omega)]
    congr 1 <;> omega
  rw [← hsub]
  exact List.extract_isInfix _ _ _

/-- **Observation 3 (`obs:pal`, `main.tex:354-356`)**: any palindromic common factor `w` of `x`
and `y` (in particular any longest palindromic-preserved common factor) occurs at some positions
`[a, b)` in `x` and `[a', b')` in `y` such that `w` is a factor of `maxPalindrome x (a + b)` with
the same center and a factor of `maxPalindrome y (a' + b')` with the same center. -/
theorem observation_pal [DecidableEq α] {x y w : List α}
    (hx : w <:+: x) (hy : w <:+: y) (hpal : w.Palindrome) :
    ∃ a b a' b', a ≤ b ∧ b ≤ x.length ∧ a' ≤ b' ∧ b' ≤ y.length ∧
      x.extract a b = w ∧ y.extract a' b' = w ∧
      w <:+: maxPalindrome x (a + b) ∧ w <:+: maxPalindrome y (a' + b') := by
  obtain ⟨a, ha, hex⟩ := isInfix_iff_exists_extract.mp hx
  obtain ⟨a', ha', hey⟩ := isInfix_iff_exists_extract.mp hy
  refine ⟨a, a + w.length, a', a' + w.length, by omega, ha, by omega, ha', hex, hey, ?_, ?_⟩
  · have h := extract_isInfix_maxPalindrome (x := x) (a := a) (b := a + w.length)
      (by omega) ha (hex.symm ▸ hpal)
    rwa [hex] at h
  · have h := extract_isInfix_maxPalindrome (x := y) (a := a') (b := a' + w.length)
      (by omega) ha' (hey.symm ▸ hpal)
    rwa [hey] at h

/-! ## Algorithm `lPalcf`: Right-Half Factors, Sorted List, and Adjacent Cross-LCP -/

/-- Right half `x[i..i']` of the maximal odd-length palindrome centered at index `i` of `x`
(`main.tex:340-341`, Step 2). -/
def oddHalf [DecidableEq α] (x : List α) (i : ℕ) : List α :=
  x.extract i (i + radius x (2 * i + 1) + 1)

/-- Right half `x[i..i']` of the maximal even-length palindrome centered between `i - 1` and `i`
of `x` (length `radius x (2 * i)`). -/
def evenHalf [DecidableEq α] (x : List α) (i : ℕ) : List α :=
  x.extract i (i + radius x (2 * i))

/-- All odd-length maximal palindrome right halves of `x` (Step 2 of `lPalcf`). -/
def oddHalves [DecidableEq α] (x : List α) : List (List α) :=
  (List.range x.length).map (oddHalf x)

/-- All even-length maximal palindrome right halves of `x`. -/
def evenHalves [DecidableEq α] (x : List α) : List (List α) :=
  (List.range (x.length + 1)).map (evenHalf x)

/-- Membership characterization for `oddHalves`. -/
theorem mem_oddHalves [DecidableEq α] {x u : List α} :
    u ∈ oddHalves x ↔ ∃ i < x.length, x.extract i (i + radius x (2 * i + 1) + 1) = u := by
  simp [oddHalves, oddHalf]

/-- Membership characterization for `evenHalves`. -/
theorem mem_evenHalves [DecidableEq α] {x u : List α} :
    u ∈ evenHalves x ↔ ∃ i < x.length + 1, x.extract i (i + radius x (2 * i)) = u := by
  simp [evenHalves, evenHalf]

/-- Maximum LCP between consecutive entries of a tagged list `L` originating from different strings
(Steps 4–5 of `lPalcf`, `main.tex:343-344`). -/
def maxAdjCrossLcp [DecidableEq α] : List (List α × Bool) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    max (if a.2 ≠ b.2 then List.lcpLen a.1 b.1 else 0) (maxAdjCrossLcp (b :: rest))

/-- Maximum pairwise LCP between any string in `A` and any string in `B`. -/
def maxCrossLcp [DecidableEq α] (A B : List (List α)) : ℕ :=
  A.foldl (fun acc u => B.foldl (fun m v => max m (List.lcpLen u v)) acc) 0

private theorem maxCrossLcp_le_iff [DecidableEq α] {A B : List (List α)} {k : ℕ} :
    maxCrossLcp A B ≤ k ↔ ∀ u ∈ A, ∀ v ∈ B, List.lcpLen u v ≤ k := by
  have hinner : ∀ (l : List (List α)) (u : List α) (init : ℕ),
      l.foldl (fun m v => max m (List.lcpLen u v)) init ≤ k ↔
        init ≤ k ∧ ∀ v ∈ l, List.lcpLen u v ≤ k := by
    intro l u
    induction l with
    | nil => intro init; simp
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto
  have houter : ∀ (l : List (List α)) (init : ℕ),
      l.foldl (fun acc u => B.foldl (fun m v => max m (List.lcpLen u v)) acc) init ≤ k ↔
        init ≤ k ∧ ∀ u ∈ l, ∀ v ∈ B, List.lcpLen u v ≤ k := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, ih, hinner, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa [maxCrossLcp] using houter A 0

/-- Every pair `(u, v) ∈ A × B` has `lcpLen u v ≤ maxCrossLcp A B`. -/
theorem lcpLen_le_maxCrossLcp [DecidableEq α] {A B : List (List α)} {u v : List α}
    (hu : u ∈ A) (hv : v ∈ B) : List.lcpLen u v ≤ maxCrossLcp A B :=
  maxCrossLcp_le_iff.mp (le_refl _) u hu v hv

/-- If `maxCrossLcp A B > 0`, some pair `(u, v) ∈ A × B` attains it. -/
theorem exists_pair_maxCrossLcp_of_pos [DecidableEq α] {A B : List (List α)}
    (hpos : 0 < maxCrossLcp A B) :
    ∃ u ∈ A, ∃ v ∈ B, List.lcpLen u v = maxCrossLcp A B := by
  by_contra hno
  push Not at hno
  have hle : maxCrossLcp A B ≤ maxCrossLcp A B - 1 := by
    rw [maxCrossLcp_le_iff]
    intro u hu v hv
    have h1 := lcpLen_le_maxCrossLcp hu hv
    have h2 := hno u hu v hv
    omega
  omega

private theorem le_maxAdjCrossLcp_of_adj [DecidableEq α] {L : List (List α × Bool)} {t : ℕ}
    (ht : t + 1 < L.length) (hne : L[t].2 ≠ L[t + 1].2) :
    List.lcpLen L[t].1 L[t + 1].1 ≤ maxAdjCrossLcp L := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a rest ih =>
    cases rest with
    | nil => simp at ht
    | cons b rest' =>
      cases t with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne ⊢
        unfold maxAdjCrossLcp
        split_ifs
        exact le_max_left _ _
      | succ t' =>
        simp only [List.getElem_cons_succ] at hne ⊢
        unfold maxAdjCrossLcp
        exact le_trans (ih (by simp at ht ⊢; omega) hne) (le_max_right _ _)

private theorem maxAdjCrossLcp_le_of_perm [DecidableEq α] {A B : List (List α)}
    {L : List (List α × Bool)}
    (hperm : L.Perm (A.map (·, false) ++ B.map (·, true))) :
    maxAdjCrossLcp L ≤ maxCrossLcp A B := by
  have hmem : ∀ p ∈ L, (p.2 = false ∧ p.1 ∈ A) ∨ (p.2 = true ∧ p.1 ∈ B) := by
    intro p hp
    have hp' := hperm.mem_iff.mp hp
    rcases List.mem_append.mp hp' with hA | hB
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hA
      exact Or.inl ⟨rfl, hu⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hB
      exact Or.inr ⟨rfl, hv⟩
  clear hperm
  induction L with
  | nil => simp [maxAdjCrossLcp]
  | cons a rest ih =>
    cases rest with
    | nil => simp [maxAdjCrossLcp]
    | cons b rest' =>
      unfold maxAdjCrossLcp
      apply max_le
      · split_ifs with hne
        · rcases hmem a (by simp) with ⟨ha0, haA⟩ | ⟨ha1, haB⟩ <;>
          rcases hmem b (by simp) with ⟨hb0, hbA⟩ | ⟨hb1, hbB⟩
          · exact False.elim (hne (ha0.trans hb0.symm))
          · exact lcpLen_le_maxCrossLcp haA hbB
          · rw [List.lcpLen_comm]; exact lcpLen_le_maxCrossLcp hbA haB
          · exact False.elim (hne (ha1.trans hb1.symm))
        · exact Nat.zero_le _
      · exact ih (fun p hp => hmem p (List.mem_cons_of_mem a hp))

/-- **Adjacent cross-LCP theorem (Steps 3–5 of `lPalcf`, `main.tex:342-345`)**: in any
lexicographically sorted list `L` merging tagged strings from `A` and `B`, the maximum LCP of
consecutive opposite-tag entries equals the global maximum pairwise LCP across `A × B`. -/
theorem maxAdjCrossLcp_eq_maxCrossLcp [LinearOrder α] {A B : List (List α)}
    {L : List (List α × Bool)}
    (hperm : L.Perm (A.map (·, false) ++ B.map (·, true)))
    (hsort : L.Pairwise (fun p q => p.1 ≤ q.1)) :
    maxAdjCrossLcp L = maxCrossLcp A B := by
  apply le_antisymm (maxAdjCrossLcp_le_of_perm hperm)
  by_cases h0 : maxCrossLcp A B = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨u, huA, v, hvB, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
    rw [← hlcp]
    have huL : (u, false) ∈ L :=
      hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨u, huA, rfl⟩))
    have hvL : (v, true) ∈ L :=
      hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨v, hvB, rfl⟩))
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem huL
    obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hvL
    have hmono : ∀ a b (ha : a < L.length) (hb : b < L.length), a ≤ b → L[a].1 ≤ L[b].1 := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort a b ha hb hlt
    have hex_adj : ∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[a].2 ≠ L[b].2 →
        ∃ (t : ℕ) (ht : t + 1 < L.length), a ≤ t ∧ t + 1 ≤ b ∧
          (L[t]'(by omega)).2 ≠ L[t + 1].2 := by
      intro a b
      induction b with
      | zero => intro _ _ hab _; omega
      | succ b ih =>
        intro ha hb hab hne
        by_cases hlast : (L[b]'(by omega)).2 ≠ L[b + 1].2
        · exact ⟨b, hb, by omega, le_refl _, hlast⟩
        · have heq : (L[b]'(by omega)).2 = L[b + 1].2 := by
            by_contra hc; exact hlast hc
          have hab' : a < b := by
            by_contra hge
            have : a = b := by omega
            subst this
            exact hne heq
          obtain ⟨t, ht, h1, h2, h3⟩ := ih ha (by omega) hab' (by rwa [heq])
          exact ⟨t, ht, h1, by omega, h3⟩
    have hne_ij : i ≠ j := by
      intro heq; subst heq
      have h1 : (u, false) = (v, true) := hLi.symm.trans hLj
      cases h1
    rcases lt_or_gt_of_ne hne_ij with hij | hji
    · obtain ⟨t, ht, hit, ht1j, htne⟩ := hex_adj i j hi hj hij (by rw [hLi, hLj]; simp)
      have h1 : List.lcpLen L[i].1 L[j].1 ≤ List.lcpLen (L[t]'(by omega)).1 L[j].1 :=
        List.lcpLen_le_lcpLen_of_le_of_le_right
          (hmono i t hi (by omega) hit) (hmono t j (by omega) hj (by omega))
      have h2 : List.lcpLen (L[t]'(by omega)).1 L[j].1 ≤
          List.lcpLen (L[t]'(by omega)).1 L[t + 1].1 :=
        List.lcpLen_le_lcpLen_of_le_of_le_left
          (hmono t (t + 1) (by omega) ht (by omega))
          (hmono (t + 1) j ht hj ht1j)
      have h3 := le_maxAdjCrossLcp_of_adj ht htne
      have h123 : List.lcpLen L[i].1 L[j].1 ≤ maxAdjCrossLcp L := le_trans h1 (le_trans h2 h3)
      rwa [hLi, hLj] at h123
    · obtain ⟨t, ht, hjt, ht1i, htne⟩ := hex_adj j i hj hi hji (by rw [hLi, hLj]; simp)
      have h1 : List.lcpLen L[j].1 L[i].1 ≤ List.lcpLen (L[t]'(by omega)).1 L[i].1 :=
        List.lcpLen_le_lcpLen_of_le_of_le_right
          (hmono j t hj (by omega) hjt) (hmono t i (by omega) hi (by omega))
      have h2 : List.lcpLen (L[t]'(by omega)).1 L[i].1 ≤
          List.lcpLen (L[t]'(by omega)).1 L[t + 1].1 :=
        List.lcpLen_le_lcpLen_of_le_of_le_left
          (hmono t (t + 1) (by omega) ht (by omega))
          (hmono (t + 1) i ht hi ht1i)
      have h3 := le_maxAdjCrossLcp_of_adj ht htne
      have h123 : List.lcpLen L[j].1 L[i].1 ≤ maxAdjCrossLcp L := le_trans h1 (le_trans h2 h3)
      rw [hLi, hLj, List.lcpLen_comm] at h123
      exact h123

/-- Correctness of `lPalcf` for **odd-length palindromes** (`main.tex:338-345, 347-363`):
if `ℓ = maxCrossLcp (oddHalves x) (oddHalves y)` (equivalently `maxAdjCrossLcp L` for any sorted
tagged merge `L`), then `lpalcfOdd x y = 2 * ℓ - 1` (which is `0` when `ℓ = 0`, and `2 * ℓ - 1`
when `ℓ ≥ 1`). -/
theorem lpalcfOdd_eq_two_mul_maxCrossLcp_sub_one [DecidableEq α] (x y : List α) :
    lpalcfOdd x y = 2 * maxCrossLcp (oddHalves x) (oddHalves y) - 1 := by
  classical
  set ℓ := maxCrossLcp (oddHalves x) (oddHalves y)
  apply le_antisymm
  · by_cases h0 : lpalcfOdd x y = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hodd, w, hwlen, hx, hy, hpal⟩ := exists_lpalcfOdd_of_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨a, ha, hex⟩ := isInfix_iff_exists_extract.mp hx
      obtain ⟨b, hb, hey⟩ := isInfix_iff_exists_extract.mp hy
      set r := w.length / 2
      have hlen_w : w.length = 2 * r + 1 := by omega
      set i := a + r
      set j := b + r
      have hi_lt : i < x.length := by omega
      have hj_lt : j < y.length := by omega
      have hcenter_x : a + (a + w.length) = 2 * i + 1 := by omega
      have hcenter_y : b + (b + w.length) = 2 * j + 1 := by omega
      have hrad_x : r ≤ radius x (2 * i + 1) := by
        have h := (palindrome_extract_iff_le_radius (w := x) (a := a) (b := a + w.length)
          (by omega) ha).mp (hex.symm ▸ hpal)
        rw [hcenter_x] at h
        omega
      have hrad_y : r ≤ radius y (2 * j + 1) := by
        have h := (palindrome_extract_iff_le_radius (w := y) (a := b) (b := b + w.length)
          (by omega) hb).mp (hey.symm ▸ hpal)
        rw [hcenter_y] at h
        omega
      have hrx_bound : i + radius x (2 * i + 1) + 1 ≤ x.length := by
        have := add_radius_le_length x (c := 2 * i + 1) (by omega)
        omega
      have hry_bound : j + radius y (2 * j + 1) + 1 ≤ y.length := by
        have := add_radius_le_length y (c := 2 * j + 1) (by omega)
        omega
      have hlcp_ge : r + 1 ≤ List.lcpLen (oddHalf x i) (oddHalf y j) := by
        rw [List.le_lcpLen_iff]
        have hlx : (oddHalf x i).length = radius x (2 * i + 1) + 1 := by
          unfold oddHalf; rw [length_extract_of_le x hrx_bound]; omega
        have hly : (oddHalf y j).length = radius y (2 * j + 1) + 1 := by
          unfold oddHalf; rw [length_extract_of_le y hry_bound]; omega
        refine ⟨by omega, by omega, ?_⟩
        unfold oddHalf
        have htx : (x.extract i (i + radius x (2 * i + 1) + 1)).take (r + 1) =
            x.extract i (i + r + 1) := by
          have h := List.take_extract x (a := i) (b := i + (r + 1))
            (c := i + radius x (2 * i + 1) + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel_left] at h
          rwa [show i + (r + 1) = i + r + 1 by omega] at h
        have hty : (y.extract j (j + radius y (2 * j + 1) + 1)).take (r + 1) =
            y.extract j (j + r + 1) := by
          have h := List.take_extract y (a := j) (b := j + (r + 1))
            (c := j + radius y (2 * j + 1) + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel_left] at h
          rwa [show j + (r + 1) = j + r + 1 by omega] at h
        rw [htx, hty]
        have hwx : x.extract i (i + r + 1) = w.extract r (2 * r + 1) := by
          rw [← hex, List.extract_extract x (by omega)]
          congr 1; omega
        have hwy : y.extract j (j + r + 1) = w.extract r (2 * r + 1) := by
          rw [← hey, List.extract_extract y (by omega)]
          congr 1; omega
        rw [hwx, hwy]
      have hmem_x : oddHalf x i ∈ oddHalves x :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩
      have hmem_y : oddHalf y j ∈ oddHalves y :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩
      have hle_ℓ : r + 1 ≤ ℓ := le_trans hlcp_ge (lcpLen_le_maxCrossLcp hmem_x hmem_y)
      omega
  · by_cases h0 : ℓ = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨u, hu, v, hv, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hi hj
      have hrx_bound : i + radius x (2 * i + 1) + 1 ≤ x.length := by
        have := add_radius_le_length x (c := 2 * i + 1) (by omega)
        omega
      have hry_bound : j + radius y (2 * j + 1) + 1 ≤ y.length := by
        have := add_radius_le_length y (c := 2 * j + 1) (by omega)
        omega
      have hrx_half : radius x (2 * i + 1) ≤ i := by
        have := radius_le_half x (2 * i + 1); omega
      have hry_half : radius y (2 * j + 1) ≤ j := by
        have := radius_le_half y (2 * j + 1); omega
      have htake_eq := (List.le_lcpLen_iff.mp (le_of_eq hlcp.symm))
      have hlen_ux : (oddHalf x i).length = radius x (2 * i + 1) + 1 := by
        unfold oddHalf; rw [length_extract_of_le x hrx_bound]; omega
      have hlen_vy : (oddHalf y j).length = radius y (2 * j + 1) + 1 := by
        unfold oddHalf; rw [length_extract_of_le y hry_bound]; omega
      set r := ℓ - 1
      have hr_x : r ≤ radius x (2 * i + 1) := by omega
      have hr_y : r ≤ radius y (2 * j + 1) := by omega
      have hpal_x : (x.extract (i - r) (i + r + 1)).Palindrome := by
        have h := (isPalRadius_iff_le_radius (w := x) (c := 2 * i + 1) (k := r) (by omega)).mpr hr_x
        have h1 : (2 * i + 1) / 2 - r = i - r := by omega
        have h2 : (2 * i + 1 + 1) / 2 + r = i + r + 1 := by omega
        simpa [IsPalRadius, h1, h2] using h.2.2
      have hpal_y : (y.extract (j - r) (j + r + 1)).Palindrome := by
        have h := (isPalRadius_iff_le_radius (w := y) (c := 2 * j + 1) (k := r) (by omega)).mpr hr_y
        have h1 : (2 * j + 1) / 2 - r = j - r := by omega
        have h2 : (2 * j + 1 + 1) / 2 + r = j + r + 1 := by omega
        simpa [IsPalRadius, h1, h2] using h.2.2
      have hright_eq : x.extract i (i + r + 1) = y.extract j (j + r + 1) := by
        have htx : (oddHalf x i).take ℓ = x.extract i (i + r + 1) := by
          unfold oddHalf
          have h := List.take_extract x (a := i) (b := i + ℓ) (c := i + radius x (2 * i + 1) + 1)
            (by omega) (by omega)
          rw [Nat.add_sub_cancel_left] at h
          rw [h, show i + ℓ = i + r + 1 by omega]
        have hty : (oddHalf y j).take ℓ = y.extract j (j + r + 1) := by
          unfold oddHalf
          have h := List.take_extract y (a := j) (b := j + ℓ) (c := j + radius y (2 * j + 1) + 1)
            (by omega) (by omega)
          rw [Nat.add_sub_cancel_left] at h
          rw [h, show j + ℓ = j + r + 1 by omega]
        rw [← htx, ← hty, htake_eq.2.2]
      have hfull_eq : x.extract (i - r) (i + r + 1) = y.extract (j - r) (j + r + 1) := by
        rw [extract_eq_extract_iff (by omega) (by omega)]
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hkr : r ≤ k
        · have h1 := congrArg (·[k - r]?) hright_eq
          rw [List.getElem?_extract x (by omega), List.getElem?_extract y (by omega)] at h1
          convert h1 using 2 <;> omega
        · have hpx := (List.palindrome_extract_iff (by omega)).mp hpal_x (i - r + k)
            (by omega) (by omega)
          have hpy := (List.palindrome_extract_iff (by omega)).mp hpal_y (j - r + k)
            (by omega) (by omega)
          rw [hpx, hpy]
          have h1 := congrArg (·[r - k]?) hright_eq
          rw [List.getElem?_extract x (by omega), List.getElem?_extract y (by omega)] at h1
          convert h1 using 2 <;> omega
      have hlen_w : (x.extract (i - r) (i + r + 1)).length = 2 * ℓ - 1 := by
        rw [length_extract_of_le x (by omega)]; omega
      rw [← hlen_w]
      exact length_le_lpalcfOdd (by omega) (List.extract_isInfix _ _ _)
        (hfull_eq ▸ List.extract_isInfix _ _ _) hpal_x

/-- Correctness of `lPalcf` for **even-length palindromes**:
if `ℓ = maxCrossLcp (evenHalves x) (evenHalves y)` (equivalently `maxAdjCrossLcp L` for any sorted
tagged merge `L`), then `lpalcfEven x y = 2 * ℓ`. -/
theorem lpalcfEven_eq_two_mul_maxCrossLcp [DecidableEq α] (x y : List α) :
    lpalcfEven x y = 2 * maxCrossLcp (evenHalves x) (evenHalves y) := by
  classical
  set ℓ := maxCrossLcp (evenHalves x) (evenHalves y)
  apply le_antisymm
  · by_cases h0 : lpalcfEven x y = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨heven, w, hwlen, hx, hy, hpal⟩ := exists_lpalcfEven_of_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨a, ha, hex⟩ := isInfix_iff_exists_extract.mp hx
      obtain ⟨b, hb, hey⟩ := isInfix_iff_exists_extract.mp hy
      set r := w.length / 2
      have hlen_w : w.length = 2 * r := by omega
      set i := a + r
      set j := b + r
      have hi_le : i ≤ x.length := by omega
      have hj_le : j ≤ y.length := by omega
      have hcenter_x : a + (a + w.length) = 2 * i := by omega
      have hcenter_y : b + (b + w.length) = 2 * j := by omega
      have hrad_x : r ≤ radius x (2 * i) := by
        have h := (palindrome_extract_iff_le_radius (w := x) (a := a) (b := a + w.length)
          (by omega) ha).mp (hex.symm ▸ hpal)
        rw [hcenter_x] at h
        omega
      have hrad_y : r ≤ radius y (2 * j) := by
        have h := (palindrome_extract_iff_le_radius (w := y) (a := b) (b := b + w.length)
          (by omega) hb).mp (hey.symm ▸ hpal)
        rw [hcenter_y] at h
        omega
      have hrx_bound : i + radius x (2 * i) ≤ x.length := by
        have := add_radius_le_length x (c := 2 * i) (by omega)
        omega
      have hry_bound : j + radius y (2 * j) ≤ y.length := by
        have := add_radius_le_length y (c := 2 * j) (by omega)
        omega
      have hlcp_ge : r ≤ List.lcpLen (evenHalf x i) (evenHalf y j) := by
        rw [List.le_lcpLen_iff]
        have hlx : (evenHalf x i).length = radius x (2 * i) := by
          unfold evenHalf; rw [length_extract_of_le x hrx_bound]; omega
        have hly : (evenHalf y j).length = radius y (2 * j) := by
          unfold evenHalf; rw [length_extract_of_le y hry_bound]; omega
        refine ⟨by omega, by omega, ?_⟩
        unfold evenHalf
        have htx : (x.extract i (i + radius x (2 * i))).take r = x.extract i (i + r) := by
          simpa [Nat.add_sub_cancel_left] using
            List.take_extract x (a := i) (b := i + r) (c := i + radius x (2 * i))
              (by omega) (by omega)
        have hty : (y.extract j (j + radius y (2 * j))).take r = y.extract j (j + r) := by
          simpa [Nat.add_sub_cancel_left] using
            List.take_extract y (a := j) (b := j + r) (c := j + radius y (2 * j))
              (by omega) (by omega)
        rw [htx, hty]
        have hwx : x.extract i (i + r) = w.extract r (2 * r) := by
          rw [← hex, List.extract_extract x (by omega)]
          congr 1; omega
        have hwy : y.extract j (j + r) = w.extract r (2 * r) := by
          rw [← hey, List.extract_extract y (by omega)]
          congr 1; omega
        rw [hwx, hwy]
      have hmem_x : evenHalf x i ∈ evenHalves x :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
      have hmem_y : evenHalf y j ∈ evenHalves y :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
      have hle_ℓ : r ≤ ℓ := le_trans hlcp_ge (lcpLen_le_maxCrossLcp hmem_x hmem_y)
      omega
  · by_cases h0 : ℓ = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨u, hu, v, hv, hlcp⟩ := exists_pair_maxCrossLcp_of_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [List.mem_range] at hi hj
      have hrx_bound : i + radius x (2 * i) ≤ x.length := by
        have := add_radius_le_length x (c := 2 * i) (by omega)
        omega
      have hry_bound : j + radius y (2 * j) ≤ y.length := by
        have := add_radius_le_length y (c := 2 * j) (by omega)
        omega
      have hrx_half : radius x (2 * i) ≤ i := by
        have := radius_le_half x (2 * i); omega
      have hry_half : radius y (2 * j) ≤ j := by
        have := radius_le_half y (2 * j); omega
      have htake_eq := (List.le_lcpLen_iff.mp (le_of_eq hlcp.symm))
      have hlen_ux : (evenHalf x i).length = radius x (2 * i) := by
        unfold evenHalf; rw [length_extract_of_le x hrx_bound]; omega
      have hlen_vy : (evenHalf y j).length = radius y (2 * j) := by
        unfold evenHalf; rw [length_extract_of_le y hry_bound]; omega
      have hpal_x : (x.extract (i - ℓ) (i + ℓ)).Palindrome := by
        have h := (isPalRadius_iff_le_radius (w := x) (c := 2 * i) (k := ℓ) (by omega)).mpr
          (by omega)
        have h1 : (2 * i) / 2 - ℓ = i - ℓ := by omega
        have h2 : (2 * i + 1) / 2 + ℓ = i + ℓ := by omega
        simpa [IsPalRadius, h1, h2] using h.2.2
      have hpal_y : (y.extract (j - ℓ) (j + ℓ)).Palindrome := by
        have h := (isPalRadius_iff_le_radius (w := y) (c := 2 * j) (k := ℓ) (by omega)).mpr
          (by omega)
        have h1 : (2 * j) / 2 - ℓ = j - ℓ := by omega
        have h2 : (2 * j + 1) / 2 + ℓ = j + ℓ := by omega
        simpa [IsPalRadius, h1, h2] using h.2.2
      have hright_eq : x.extract i (i + ℓ) = y.extract j (j + ℓ) := by
        have htx : (evenHalf x i).take ℓ = x.extract i (i + ℓ) := by
          unfold evenHalf
          simpa [Nat.add_sub_cancel_left] using
            List.take_extract x (a := i) (b := i + ℓ) (c := i + radius x (2 * i))
              (by omega) (by omega)
        have hty : (evenHalf y j).take ℓ = y.extract j (j + ℓ) := by
          unfold evenHalf
          simpa [Nat.add_sub_cancel_left] using
            List.take_extract y (a := j) (b := j + ℓ) (c := j + radius y (2 * j))
              (by omega) (by omega)
        rw [← htx, ← hty, htake_eq.2.2]
      have hfull_eq : x.extract (i - ℓ) (i + ℓ) = y.extract (j - ℓ) (j + ℓ) := by
        rw [extract_eq_extract_iff (by omega) (by omega)]
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hkr : ℓ ≤ k
        · have h1 := congrArg (·[k - ℓ]?) hright_eq
          rw [List.getElem?_extract x (by omega), List.getElem?_extract y (by omega)] at h1
          convert h1 using 2 <;> omega
        · have hpx := (List.palindrome_extract_iff (by omega)).mp hpal_x (i - ℓ + k)
            (by omega) (by omega)
          have hpy := (List.palindrome_extract_iff (by omega)).mp hpal_y (j - ℓ + k)
            (by omega) (by omega)
          rw [hpx, hpy]
          have h1 := congrArg (·[ℓ - 1 - k]?) hright_eq
          rw [List.getElem?_extract x (by omega), List.getElem?_extract y (by omega)] at h1
          convert h1 using 2 <;> omega
      have hlen_w : (x.extract (i - ℓ) (i + ℓ)).length = 2 * ℓ := by
        rw [length_extract_of_le x (by omega)]; omega
      rw [← hlen_w]
      exact length_le_lpalcfEven (by omega) (List.extract_isInfix _ _ _)
        (hfull_eq ▸ List.extract_isInfix _ _ _) hpal_x

/-- **Theorem 3 (Combinatorial correctness of `lPalcf`, `main.tex:347-363`)**: for any sorted
tagged lists `L_odd` (merging `oddHalves x` and `oddHalves y`) and `L_even` (merging
`evenHalves x` and `evenHalves y`), the algorithm `lPalcf` computes `lpalcf x y` exactly. -/
theorem lpalcf_eq_alg [LinearOrder α] {x y : List α}
    {L_odd L_even : List (List α × Bool)}
    (hperm_odd : L_odd.Perm ((oddHalves x).map (·, false) ++ (oddHalves y).map (·, true)))
    (hsort_odd : L_odd.Pairwise (fun p q => p.1 ≤ q.1))
    (hperm_even : L_even.Perm ((evenHalves x).map (·, false) ++ (evenHalves y).map (·, true)))
    (hsort_even : L_even.Pairwise (fun p q => p.1 ≤ q.1)) :
    lpalcf x y = max (2 * maxAdjCrossLcp L_odd - 1) (2 * maxAdjCrossLcp L_even) := by
  rw [lpalcf_eq_max_odd_even, lpalcfOdd_eq_two_mul_maxCrossLcp_sub_one,
    lpalcfEven_eq_two_mul_maxCrossLcp,
    maxAdjCrossLcp_eq_maxCrossLcp hperm_odd hsort_odd,
    maxAdjCrossLcp_eq_maxCrossLcp hperm_even hsort_even]

/-! ## LCP-Truncation Bridge for Linear-Time Suffix-Array Execution -/

/-- For two strings `x` and `y` separated by distinct sentinels `s₁ ≠ s₂` not occurring in `x` or
`y`, let `T = x ++ [s₁] ++ y ++ [s₂]`. Then for any `i ≤ x.length`, `j ≤ y.length`, and lengths
`rx ≤ x.length - i`, `ry ≤ y.length - j`, the LCP of the truncated factors
`x.extract i (i + rx)` and `y.extract j (j + ry)` equals
`min (List.lcpLen (T.drop i) (T.drop (x.length + 1 + j))) (min rx ry)`. -/
theorem lcpLen_extract_eq_min_lcpLen_drop [DecidableEq α] {x y : List α} {s₁ s₂ : α}
    {i j rx ry : ℕ} (hrx : i + rx ≤ x.length) (hry : j + ry ≤ y.length) :
    let T := x ++ [s₁] ++ y ++ [s₂]
    List.lcpLen (x.extract i (i + rx)) (y.extract j (j + ry)) =
      min (List.lcpLen (T.drop i) (T.drop (x.length + 1 + j))) (min rx ry) := by
  intro T
  have hT_x : ∀ t < x.length, T[t]? = x[t]? := by
    intro t ht
    simp only [T, List.append_assoc]
    rw [List.getElem?_append_left ht]
  have hT_y : ∀ t < y.length, T[x.length + 1 + t]? = y[t]? := by
    intro t ht
    simp only [T, List.append_assoc, List.singleton_append]
    rw [List.getElem?_append_right (by omega),
      show x.length + 1 + t - x.length = t + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_left ht]
  have hT_len : T.length = x.length + 1 + y.length + 1 := by simp [T]; omega
  apply le_antisymm
  · rw [le_min_iff, le_min_iff]
    set k := List.lcpLen (x.extract i (i + rx)) (y.extract j (j + ry))
    have hk_le_x : k ≤ rx := by
      have := List.lcpLen_le_length_left (x.extract i (i + rx)) (y.extract j (j + ry))
      rw [length_extract_of_le x hrx] at this; omega
    have hk_le_y : k ≤ ry := by
      have := List.lcpLen_le_length_right (x.extract i (i + rx)) (y.extract j (j + ry))
      rw [length_extract_of_le y hry] at this; omega
    refine ⟨?_, hk_le_x, hk_le_y⟩
    rw [List.le_lcpLen_iff]
    refine ⟨by simp [hT_len]; omega, by simp [hT_len]; omega, ?_⟩
    have htake := (List.le_lcpLen_iff.mp (le_refl k)).2.2
    apply List.ext_getElem?
    intro t
    by_cases ht : t < k
    · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
        List.getElem?_drop, List.getElem?_drop, hT_x (i + t) (by omega),
        show x.length + 1 + j + t = x.length + 1 + (j + t) by omega,
        hT_y (j + t) (by omega)]
      have h1 := congrArg (·[t]?) htake
      rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
        List.getElem?_extract x (by omega), List.getElem?_extract y (by omega)] at h1
      exact h1
    · rw [List.getElem?_eq_none (by simp [hT_len]; omega),
        List.getElem?_eq_none (by simp [hT_len]; omega)]
  · set m := min (List.lcpLen (T.drop i) (T.drop (x.length + 1 + j))) (min rx ry)
    rw [List.le_lcpLen_iff]
    have hm_lcp : m ≤ List.lcpLen (T.drop i) (T.drop (x.length + 1 + j)) := min_le_left _ _
    have hm_rx : m ≤ rx := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm_ry : m ≤ ry := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨by rw [length_extract_of_le x hrx]; omega,
      by rw [length_extract_of_le y hry]; omega, ?_⟩
    have htake := (List.le_lcpLen_iff.mp hm_lcp).2.2
    apply List.ext_getElem?
    intro t
    by_cases ht : t < m
    · rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
        List.getElem?_extract x (by omega), List.getElem?_extract y (by omega)]
      have h1 := congrArg (·[t]?) htake
      rw [List.getElem?_take_of_lt ht, List.getElem?_take_of_lt ht,
        List.getElem?_drop, List.getElem?_drop, hT_x (i + t) (by omega),
        show x.length + 1 + j + t = x.length + 1 + (j + t) by omega,
        hT_y (j + t) (by omega)] at h1
      exact h1
    · rw [List.getElem?_eq_none (by rw [List.length_take, length_extract_of_le x hrx]; omega),
        List.getElem?_eq_none (by rw [List.length_take, length_extract_of_le y hry]; omega)]

/-! ## Example 4 (`main.tex:367-385`) -/

/-- **Example 4 (`main.tex:367-385`)**: for `x = ababaa` and `y = bababb`, the odd-length maximal
palindrome right halves match the paper's list, `maxCrossLcp (oddHalves x) (oddHalves y) = 2`,
`lpalcfOdd x y = 3`, and `lpalcf x y = 3` (attained by `aba` and `bab`). -/
theorem example4_lpalcf :
    let x : List Char := ['a', 'b', 'a', 'b', 'a', 'a']
    let y : List Char := ['b', 'a', 'b', 'a', 'b', 'b']
    oddHalves x = [['a'], ['b', 'a'], ['a', 'b', 'a'], ['b', 'a'], ['a'], ['a']] ∧
    oddHalves y = [['b'], ['a', 'b'], ['b', 'a', 'b'], ['a', 'b'], ['b'], ['b']] ∧
    maxCrossLcp (oddHalves x) (oddHalves y) = 2 ∧
    lpalcfOdd x y = 3 ∧
    lpalcf x y = 3 := by
  intro x y
  have hx_odd : oddHalves x = [['a'], ['b', 'a'], ['a', 'b', 'a'], ['b', 'a'], ['a'], ['a']] := by
    decide
  have hy_odd : oddHalves y = [['b'], ['a', 'b'], ['b', 'a', 'b'], ['a', 'b'], ['b'], ['b']] := by
    decide
  have hx_even : evenHalves x = [[], [], [], [], [], ['a'], []] := by decide
  have hy_even : evenHalves y = [[], [], [], [], [], ['b'], []] := by decide
  have hodd_lcp : maxCrossLcp (oddHalves x) (oddHalves y) = 2 := by
    rw [hx_odd, hy_odd]
    simp [maxCrossLcp, List.lcpLen_cons_cons, List.lcpLen_nil_left, List.lcpLen_nil_right]
  have heven_lcp : maxCrossLcp (evenHalves x) (evenHalves y) = 0 := by
    rw [hx_even, hy_even]
    simp [maxCrossLcp, List.lcpLen_cons_cons, List.lcpLen_nil_left, List.lcpLen_nil_right]
  refine ⟨hx_odd, hy_odd, hodd_lcp, ?_, ?_⟩
  · rw [lpalcfOdd_eq_two_mul_maxCrossLcp_sub_one, hodd_lcp]
  · rw [lpalcf_eq_max_odd_even, lpalcfOdd_eq_two_mul_maxCrossLcp_sub_one,
      lpalcfEven_eq_two_mul_maxCrossLcp, hodd_lcp, heven_lcp]
    decide

end Papers.arxiv_1810_02099
