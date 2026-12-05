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

public import Papers.arxiv_1810_07422.Runs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
import CslibFrontier.Foundations.Combinatorics.ErdosSzekeres
import CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth

/-!
# Subsequence Extrema, Classical Theorems, and Rollercoaster Gluing

This module defines subsequence predicates, range LIS/LDS lengths, and prefix $k$-rollercoaster
lengths (`lisRange`, `ldsRange`, `maxKRollercoasterLength`, `incLen`, `decLen`, `resLen`) on top
of `Runs.lean`, and proves Theorems 1–2 (Erdős–Szekeres and Dilworth) and Lemmas 6–7 of
Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters" (`arXiv:1810.07422`).

## Main definitions

* `Papers.arxiv_1810_07422.IsSubseqIdx`, `IsIncSubseq`, `IsDecSubseq`, `IsKRollercoasterSubseq`,
  `InRange`: subsequence predicates on strictly increasing index lists `List (Fin n)`.
* `Papers.arxiv_1810_07422.lisRange`, `ldsRange`, `lisLength`, `ldsLength`: range and full
  LIS/LDS lengths.
* `Papers.arxiv_1810_07422.maxKRollercoasterLength`, `incLen`, `decLen`, `resLen`: longest
  $k$-rollercoaster lengths on `S` and its prefixes `S[0..x)`.

## Main results

* `Papers.arxiv_1810_07422.erdosSzekeres_theorem` (Theorem 1).
* `Papers.arxiv_1810_07422.dilworth_sequence_theorem` (Theorem 2).
* `Papers.arxiv_1810_07422.mirsky_sequence_theorem`: dual partition into `lisLength S`
  decreasing subsequences.
* `Papers.arxiv_1810_07422.rollercoaster_glue_inc` (Lemma 6) and
  `rollercoaster_glue_dec`.
* `Papers.arxiv_1810_07422.longest_rollercoaster_last_run_is_lis`
  (Lemma 7) and `longest_rollercoaster_last_run_is_lds`.
-/

public section

namespace Papers.arxiv_1810_07422

section Subsequences

variable {α : Type*} [LinearOrder α] {n : ℕ}

private theorem getElem_congr' {β : Type*} {l : List β} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- A valid subsequence index list of a sequence of length `n`: strictly increasing indices. -/
def IsSubseqIdx (idx : List (Fin n)) : Prop :=
  idx.Pairwise (· < ·)

/-- `idx` defines a strictly increasing subsequence of `S`. -/
def IsIncSubseq (S : Fin n → α) (idx : List (Fin n)) : Prop :=
  idx.Pairwise (fun i j => i < j ∧ S i < S j)

/-- `idx` defines a strictly decreasing subsequence of `S`. -/
def IsDecSubseq (S : Fin n → α) (idx : List (Fin n)) : Prop :=
  idx.Pairwise (fun i j => i < j ∧ S j < S i)

/-- `idx` defines a `k`-rollercoaster subsequence of `S`. -/
def IsKRollercoasterSubseq (k : ℕ) (S : Fin n → α) (idx : List (Fin n)) : Prop :=
  IsSubseqIdx idx ∧ IsKRollercoaster k (idx.map S)

/-- All indices in `idx` lie in the half-open range `[l, r)` (matching 1-indexed `S[l+1:r]`). -/
def InRange (l r : ℕ) (idx : List (Fin n)) : Prop :=
  ∀ i ∈ idx, l ≤ i.val ∧ i.val < r

theorem isSubseqIdx_iff {idx : List (Fin n)} :
    IsSubseqIdx idx ↔ idx.Pairwise (· < ·) := Iff.rfl

theorem isIncSubseq_iff {S : Fin n → α} {idx : List (Fin n)} :
    IsIncSubseq S idx ↔ idx.Pairwise (fun i j => i < j ∧ S i < S j) := Iff.rfl

theorem isDecSubseq_iff {S : Fin n → α} {idx : List (Fin n)} :
    IsDecSubseq S idx ↔ idx.Pairwise (fun i j => i < j ∧ S j < S i) := Iff.rfl

theorem isKRollercoasterSubseq_iff {k : ℕ} {S : Fin n → α} {idx : List (Fin n)} :
    IsKRollercoasterSubseq k S idx ↔ IsSubseqIdx idx ∧ IsKRollercoaster k (idx.map S) := Iff.rfl

theorem inRange_iff {l r : ℕ} {idx : List (Fin n)} :
    InRange l r idx ↔ ∀ i ∈ idx, l ≤ i.val ∧ i.val < r := Iff.rfl

theorem InRange.mono {l₁ l₂ r₁ r₂ : ℕ} {idx : List (Fin n)}
    (hl : l₁ ≤ l₂) (hr : r₂ ≤ r₁) (h : InRange l₂ r₂ idx) : InRange l₁ r₁ idx :=
  fun i hi => ⟨le_trans hl (h i hi).1, lt_of_lt_of_le (h i hi).2 hr⟩

theorem IsSubseqIdx.nodup {idx : List (Fin n)} (h : IsSubseqIdx idx) : idx.Nodup :=
  h.imp ne_of_lt

omit [LinearOrder α] in
theorem IsSubseqIdx.adjDistinct_map {S : Fin n → α} (hS : Function.Injective S)
    {idx : List (Fin n)} (h : IsSubseqIdx idx) : AdjDistinct (idx.map S) :=
  AdjDistinct.of_nodup (h.nodup.map hS)

theorem IsIncSubseq.isSubseqIdx {S : Fin n → α} {idx : List (Fin n)} (h : IsIncSubseq S idx) :
    IsSubseqIdx idx :=
  h.imp (fun h' => h'.1)

theorem IsDecSubseq.isSubseqIdx {S : Fin n → α} {idx : List (Fin n)} (h : IsDecSubseq S idx) :
    IsSubseqIdx idx :=
  h.imp (fun h' => h'.1)

theorem IsIncSubseq.pairwise_lt_map {S : Fin n → α} {idx : List (Fin n)}
    (h : IsIncSubseq S idx) : (idx.map S).Pairwise (· < ·) :=
  List.pairwise_map.mpr (h.imp fun h' => h'.2)

theorem IsDecSubseq.pairwise_gt_map {S : Fin n → α} {idx : List (Fin n)}
    (h : IsDecSubseq S idx) : (idx.map S).Pairwise (· > ·) :=
  List.pairwise_map.mpr (h.imp fun h' => h'.2)

theorem isDecSubseq_iff_dual {S : Fin n → α} {idx : List (Fin n)} :
    IsDecSubseq S idx ↔ IsIncSubseq (OrderDual.toDual ∘ S) idx :=
  Iff.rfl

/-- Canonical sorted index list of a `Finset (Fin n)`. -/
@[expose] def finsetToIdx (t : Finset (Fin n)) : List (Fin n) :=
  t.sort (· ≤ ·)

theorem isSubseqIdx_finsetToIdx (t : Finset (Fin n)) : IsSubseqIdx (finsetToIdx t) := by
  have h1 : (t.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort t (· ≤ ·)
  have h2 : (t.sort (· ≤ ·)).Nodup := Finset.sort_nodup t (· ≤ ·)
  exact (h1.and h2).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne

theorem length_finsetToIdx (t : Finset (Fin n)) : (finsetToIdx t).length = t.card :=
  Finset.length_sort (· ≤ ·)

theorem mem_finsetToIdx {t : Finset (Fin n)} {i : Fin n} : i ∈ finsetToIdx t ↔ i ∈ t :=
  Finset.mem_sort (· ≤ ·)

theorem finsetToIdx_toFinset {idx : List (Fin n)} (h : IsSubseqIdx idx) :
    finsetToIdx idx.toFinset = idx := by
  have hperm : (finsetToIdx idx.toFinset).Perm idx := by
    unfold finsetToIdx
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup idx.toFinset (· ≤ ·)) h.nodup]
    intro x
    rw [Finset.mem_sort, List.mem_toFinset]
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) (h.imp le_of_lt)

theorem isIncSubseq_finsetToIdx_iff {S : Fin n → α} {t : Finset (Fin n)} :
    IsIncSubseq S (finsetToIdx t) ↔ StrictMonoOn S (t : Set (Fin n)) := by
  constructor
  · intro h i hi j hj hij
    have hi' : i ∈ finsetToIdx t := mem_finsetToIdx.mpr hi
    have hj' : j ∈ finsetToIdx t := mem_finsetToIdx.mpr hj
    rw [List.mem_iff_getElem] at hi' hj'
    obtain ⟨p, hp, rfl⟩ := hi'
    obtain ⟨q, hq, rfl⟩ := hj'
    have hpq : p < q := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hqp
      · exact lt_irrefl _ hij
      · exact lt_asymm hij
          ((List.pairwise_iff_getElem.mp (isSubseqIdx_finsetToIdx t)) q p hq hp hqp)
    exact ((List.pairwise_iff_getElem.mp h) p q hp hq hpq).2
  · intro h
    refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
    have hlt := (List.pairwise_iff_getElem.mp (isSubseqIdx_finsetToIdx t)) p q hp hq hpq
    exact ⟨hlt, h (mem_finsetToIdx.mp (List.getElem_mem hp))
      (mem_finsetToIdx.mp (List.getElem_mem hq)) hlt⟩

theorem isDecSubseq_finsetToIdx_iff {S : Fin n → α} {t : Finset (Fin n)} :
    IsDecSubseq S (finsetToIdx t) ↔ StrictAntiOn S (t : Set (Fin n)) := by
  constructor
  · intro h i hi j hj hij
    have hi' : i ∈ finsetToIdx t := mem_finsetToIdx.mpr hi
    have hj' : j ∈ finsetToIdx t := mem_finsetToIdx.mpr hj
    rw [List.mem_iff_getElem] at hi' hj'
    obtain ⟨p, hp, rfl⟩ := hi'
    obtain ⟨q, hq, rfl⟩ := hj'
    have hpq : p < q := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hqp
      · exact lt_irrefl _ hij
      · exact lt_asymm hij
          ((List.pairwise_iff_getElem.mp (isSubseqIdx_finsetToIdx t)) q p hq hp hqp)
    exact ((List.pairwise_iff_getElem.mp h) p q hp hq hpq).2
  · intro h
    refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
    have hlt := (List.pairwise_iff_getElem.mp (isSubseqIdx_finsetToIdx t)) p q hp hq hpq
    exact ⟨hlt, h (mem_finsetToIdx.mp (List.getElem_mem hp))
      (mem_finsetToIdx.mp (List.getElem_mem hq)) hlt⟩

/-- All subsets of `Fin n` as a `Finset`. -/
@[expose] def allSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset

theorem mem_allSubsets (t : Finset (Fin n)) : t ∈ allSubsets n :=
  Finset.mem_powerset.mpr (Finset.subset_univ t)

/-- Length of a longest increasing subsequence of `S` in the half-open index range `[l, r)`. -/
noncomputable def lisRange (S : Fin n → α) (l r : ℕ) : ℕ := by
  classical
  exact ((allSubsets n).filter fun t =>
    InRange l r (finsetToIdx t) ∧ IsIncSubseq S (finsetToIdx t)).sup Finset.card

/-- Length of a longest decreasing subsequence of `S` in the half-open index range `[l, r)`. -/
noncomputable def ldsRange (S : Fin n → α) (l r : ℕ) : ℕ := by
  classical
  exact ((allSubsets n).filter fun t =>
    InRange l r (finsetToIdx t) ∧ IsDecSubseq S (finsetToIdx t)).sup Finset.card

/-- Length of a longest increasing subsequence of `S`. -/
noncomputable def lisLength (S : Fin n → α) : ℕ := lisRange S 0 n

/-- Length of a longest decreasing subsequence of `S`. -/
noncomputable def ldsLength (S : Fin n → α) : ℕ := ldsRange S 0 n

/-- Length of a longest `k`-rollercoaster subsequence of `S`. -/
noncomputable def maxKRollercoasterLength (k : ℕ) (S : Fin n → α) : ℕ := by
  classical
  exact ((allSubsets n).filter fun t =>
    IsKRollercoasterSubseq k S (finsetToIdx t)).sup Finset.card

/-- Length of a longest `k`-rollercoaster in `S[0..x)` ending with an increasing run (`0` if none).
Matches `\inc[x]` in Section 4 (`main.tex:630`). -/
noncomputable def incLen (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ := by
  classical
  exact ((allSubsets n).filter fun t =>
    InRange 0 x (finsetToIdx t) ∧ IsKRollercoasterSubseq k S (finsetToIdx t) ∧
      EndsInc ((finsetToIdx t).map S)).sup Finset.card

/-- Length of a longest `k`-rollercoaster in `S[0..x)` ending with a decreasing run (`0` if none).
Matches `\dec[x]` in Section 4 (`main.tex:630`). -/
noncomputable def decLen (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ := by
  classical
  exact ((allSubsets n).filter fun t =>
    InRange 0 x (finsetToIdx t) ∧ IsKRollercoasterSubseq k S (finsetToIdx t) ∧
      EndsDec ((finsetToIdx t).map S)).sup Finset.card

/-- Length of a longest `k`-rollercoaster in `S[0..x)`: `\res[x] = max(\dec[x], \inc[x])`. -/
noncomputable def resLen (k : ℕ) (S : Fin n → α) (x : ℕ) : ℕ :=
  max (decLen k S x) (incLen k S x)

theorem length_le_lisRange {S : Fin n → α} {l r : ℕ} {idx : List (Fin n)}
    (hr : InRange l r idx) (hinc : IsIncSubseq S idx) : idx.length ≤ lisRange S l r := by
  classical
  have hsub := hinc.isSubseqIdx
  have hcard : idx.length = idx.toFinset.card := by
    rw [← length_finsetToIdx, finsetToIdx_toFinset hsub]
  rw [hcard, lisRange]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, mem_allSubsets, true_and, finsetToIdx_toFinset hsub]
  exact ⟨hr, hinc⟩

theorem exists_lisRange {S : Fin n → α} (l r : ℕ) :
    ∃ idx : List (Fin n), InRange l r idx ∧ IsIncSubseq S idx ∧ idx.length = lisRange S l r := by
  classical
  let F := (allSubsets n).filter fun t =>
    InRange l r (finsetToIdx t) ∧ IsIncSubseq S (finsetToIdx t)
  have hne : F.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [F, mem_allSubsets, finsetToIdx, InRange, IsIncSubseq]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  simp only [F, Finset.mem_filter, mem_allSubsets, true_and] at ht
  exact ⟨finsetToIdx t, ht.1, ht.2, by rw [length_finsetToIdx, ← hmax]; rfl⟩

theorem length_le_ldsRange {S : Fin n → α} {l r : ℕ} {idx : List (Fin n)}
    (hr : InRange l r idx) (hdec : IsDecSubseq S idx) : idx.length ≤ ldsRange S l r := by
  classical
  have hsub := hdec.isSubseqIdx
  have hcard : idx.length = idx.toFinset.card := by
    rw [← length_finsetToIdx, finsetToIdx_toFinset hsub]
  rw [hcard, ldsRange]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, mem_allSubsets, true_and, finsetToIdx_toFinset hsub]
  exact ⟨hr, hdec⟩

theorem exists_ldsRange {S : Fin n → α} (l r : ℕ) :
    ∃ idx : List (Fin n), InRange l r idx ∧ IsDecSubseq S idx ∧ idx.length = ldsRange S l r := by
  classical
  let F := (allSubsets n).filter fun t =>
    InRange l r (finsetToIdx t) ∧ IsDecSubseq S (finsetToIdx t)
  have hne : F.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [F, mem_allSubsets, finsetToIdx, InRange, IsDecSubseq]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  simp only [F, Finset.mem_filter, mem_allSubsets, true_and] at ht
  exact ⟨finsetToIdx t, ht.1, ht.2, by rw [length_finsetToIdx, ← hmax]; rfl⟩

/-- Every increasing subsequence of `S` has length at most `lisLength S`. -/
theorem length_le_lisLength {S : Fin n → α} {idx : List (Fin n)} (hinc : IsIncSubseq S idx) :
    idx.length ≤ lisLength S :=
  length_le_lisRange (fun i _ => ⟨Nat.zero_le _, i.isLt⟩) hinc

/-- There exists an increasing subsequence of `S` attaining `lisLength S`. -/
theorem exists_lisLength (S : Fin n → α) :
    ∃ idx : List (Fin n), IsIncSubseq S idx ∧ idx.length = lisLength S := by
  obtain ⟨idx, _, hinc, hlen⟩ := exists_lisRange (S := S) 0 n
  exact ⟨idx, hinc, hlen⟩

/-- Every decreasing subsequence of `S` has length at most `ldsLength S`. -/
theorem length_le_ldsLength {S : Fin n → α} {idx : List (Fin n)} (hdec : IsDecSubseq S idx) :
    idx.length ≤ ldsLength S :=
  length_le_ldsRange (fun i _ => ⟨Nat.zero_le _, i.isLt⟩) hdec

/-- There exists a decreasing subsequence of `S` attaining `ldsLength S`. -/
theorem exists_ldsLength (S : Fin n → α) :
    ∃ idx : List (Fin n), IsDecSubseq S idx ∧ idx.length = ldsLength S := by
  obtain ⟨idx, _, hdec, hlen⟩ := exists_ldsRange (S := S) 0 n
  exact ⟨idx, hdec, hlen⟩

theorem ldsRange_eq_lisRange_dual (S : Fin n → α) (l r : ℕ) :
    ldsRange S l r = lisRange (OrderDual.toDual ∘ S) l r := by
  classical
  simp [ldsRange, lisRange, isDecSubseq_iff_dual]

/-- Dual identity equating `ldsLength S` with `lisLength` of the order-dual sequence. -/
theorem ldsLength_eq_lisLength_dual (S : Fin n → α) :
    ldsLength S = lisLength (OrderDual.toDual ∘ S) :=
  ldsRange_eq_lisRange_dual S 0 n

theorem lisRange_mono {S : Fin n → α} {l₁ l₂ r₁ r₂ : ℕ} (hl : l₁ ≤ l₂) (hr : r₂ ≤ r₁) :
    lisRange S l₂ r₂ ≤ lisRange S l₁ r₁ := by
  obtain ⟨idx, hrg, hinc, hlen⟩ := exists_lisRange (S := S) l₂ r₂
  rw [← hlen]
  exact length_le_lisRange (fun i hi => ⟨le_trans hl (hrg i hi).1, lt_of_lt_of_le (hrg i hi).2 hr⟩)
    hinc

theorem lisRange_le_sub (S : Fin n → α) (l r : ℕ) : lisRange S l r ≤ r - l := by
  obtain ⟨idx, hrg, hinc, hlen⟩ := exists_lisRange (S := S) l r
  rw [← hlen]
  have hsub : idx.toFinset.image Fin.val ⊆ Finset.Ico l r := by
    intro v hv
    simp only [Finset.mem_image, List.mem_toFinset] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact Finset.mem_Ico.mpr (hrg i hi)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1
  rwa [List.toFinset_card_of_nodup hinc.isSubseqIdx.nodup] at h1

theorem length_le_maxKRollercoasterLength {k : ℕ} {S : Fin n → α} {idx : List (Fin n)}
    (hrc : IsKRollercoasterSubseq k S idx) : idx.length ≤ maxKRollercoasterLength k S := by
  classical
  have hcard : idx.length = idx.toFinset.card := by
    rw [← length_finsetToIdx, finsetToIdx_toFinset hrc.1]
  rw [hcard, maxKRollercoasterLength]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, mem_allSubsets, true_and, finsetToIdx_toFinset hrc.1]
  exact hrc

theorem exists_maxKRollercoaster (k : ℕ) (S : Fin n → α) :
    ∃ idx : List (Fin n),
      IsKRollercoasterSubseq k S idx ∧ idx.length = maxKRollercoasterLength k S := by
  classical
  let F := (allSubsets n).filter fun t => IsKRollercoasterSubseq k S (finsetToIdx t)
  have hne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩⟩
    exact ⟨by simp [finsetToIdx, IsSubseqIdx], by simp [finsetToIdx, isKRollercoaster_nil]⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  simp only [F, Finset.mem_filter, mem_allSubsets, true_and] at ht
  exact ⟨finsetToIdx t, ht, by rw [length_finsetToIdx, ← hmax]; rfl⟩

theorem length_le_incLen {k : ℕ} {S : Fin n → α} {x : ℕ} {idx : List (Fin n)}
    (hr : InRange 0 x idx) (hrc : IsKRollercoasterSubseq k S idx) (he : EndsInc (idx.map S)) :
    idx.length ≤ incLen k S x := by
  classical
  have hcard : idx.length = idx.toFinset.card := by
    rw [← length_finsetToIdx, finsetToIdx_toFinset hrc.1]
  rw [hcard, incLen]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, mem_allSubsets, true_and, finsetToIdx_toFinset hrc.1]
  exact ⟨hr, hrc, he⟩

theorem length_le_decLen {k : ℕ} {S : Fin n → α} {x : ℕ} {idx : List (Fin n)}
    (hr : InRange 0 x idx) (hrc : IsKRollercoasterSubseq k S idx) (he : EndsDec (idx.map S)) :
    idx.length ≤ decLen k S x := by
  classical
  have hcard : idx.length = idx.toFinset.card := by
    rw [← length_finsetToIdx, finsetToIdx_toFinset hrc.1]
  rw [hcard, decLen]
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, mem_allSubsets, true_and, finsetToIdx_toFinset hrc.1]
  exact ⟨hr, hrc, he⟩

theorem exists_incLen_of_pos {k : ℕ} {S : Fin n → α} {x : ℕ} (hpos : 0 < incLen k S x) :
    ∃ idx : List (Fin n), InRange 0 x idx ∧ IsKRollercoasterSubseq k S idx ∧
      EndsInc (idx.map S) ∧ idx.length = incLen k S x := by
  classical
  let F := (allSubsets n).filter fun t =>
    InRange 0 x (finsetToIdx t) ∧ IsKRollercoasterSubseq k S (finsetToIdx t) ∧
      EndsInc ((finsetToIdx t).map S)
  have hne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : incLen k S x = 0 := by
      change F.sup Finset.card = 0
      rw [hemp, Finset.sup_empty]
      rfl
    omega
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  simp only [F, Finset.mem_filter, mem_allSubsets, true_and] at ht
  exact ⟨finsetToIdx t, ht.1, ht.2.1, ht.2.2, by rw [length_finsetToIdx, ← hmax]; rfl⟩

theorem exists_decLen_of_pos {k : ℕ} {S : Fin n → α} {x : ℕ} (hpos : 0 < decLen k S x) :
    ∃ idx : List (Fin n), InRange 0 x idx ∧ IsKRollercoasterSubseq k S idx ∧
      EndsDec (idx.map S) ∧ idx.length = decLen k S x := by
  classical
  let F := (allSubsets n).filter fun t =>
    InRange 0 x (finsetToIdx t) ∧ IsKRollercoasterSubseq k S (finsetToIdx t) ∧
      EndsDec ((finsetToIdx t).map S)
  have hne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : decLen k S x = 0 := by
      change F.sup Finset.card = 0
      rw [hemp, Finset.sup_empty]
      rfl
    omega
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  simp only [F, Finset.mem_filter, mem_allSubsets, true_and] at ht
  exact ⟨finsetToIdx t, ht.1, ht.2.1, ht.2.2, by rw [length_finsetToIdx, ← hmax]; rfl⟩

theorem decLen_eq_incLen_dual (k : ℕ) (S : Fin n → α) (x : ℕ) :
    decLen k S x = incLen k (OrderDual.toDual ∘ S) x := by
  apply le_antisymm
  · by_cases h0 : decLen k S x = 0
    · omega
    · obtain ⟨idx, hrg, hrc, hdec, hlen⟩ := exists_decLen_of_pos (Nat.pos_of_ne_zero h0)
      rw [← hlen]
      refine length_le_incLen hrg ⟨hrc.1, ?_⟩ ?_
      · rw [← List.map_map]; exact isKRollercoaster_map_toDual_iff.mpr hrc.2
      · rw [← List.map_map]; exact endsInc_map_toDual_iff.mpr hdec
  · by_cases h0 : incLen k (OrderDual.toDual ∘ S) x = 0
    · omega
    · obtain ⟨idx, hrg, hrc, hinc, hlen⟩ := exists_incLen_of_pos (Nat.pos_of_ne_zero h0)
      rw [← hlen]
      refine length_le_decLen hrg ⟨hrc.1, ?_⟩ ?_
      · exact isKRollercoaster_map_toDual_iff.mp (by rw [List.map_map]; exact hrc.2)
      · exact endsInc_map_toDual_iff.mp (by rw [List.map_map]; exact hinc)

theorem resLen_eq_maxKRollercoasterLength {k : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) :
    resLen k S n = maxKRollercoasterLength k S := by
  apply le_antisymm
  · rw [resLen]
    apply max_le
    · by_cases h0 : decLen k S n = 0
      · omega
      · obtain ⟨idx, _, hrc, _, hlen⟩ := exists_decLen_of_pos (Nat.pos_of_ne_zero h0)
        rw [← hlen]
        exact length_le_maxKRollercoasterLength hrc
    · by_cases h0 : incLen k S n = 0
      · omega
      · obtain ⟨idx, _, hrc, _, hlen⟩ := exists_incLen_of_pos (Nat.pos_of_ne_zero h0)
        rw [← hlen]
        exact length_le_maxKRollercoasterLength hrc
  · obtain ⟨idx, hrc, hlen⟩ := exists_maxKRollercoaster k S
    rw [← hlen]
    by_cases hnil : idx = []
    · simp [hnil]
    · have hne : idx.map S ≠ [] := by simp [hnil]
      have hr : InRange 0 n idx := fun i _ => ⟨Nat.zero_le _, i.isLt⟩
      rcases hrc.2.endsInc_or_endsDec hk (hrc.1.adjDistinct_map hS) hne with hi | hd
      · exact le_trans (length_le_incLen hr hrc hi) (le_max_right _ _)
      · exact le_trans (length_le_decLen hr hrc hd) (le_max_left _ _)

/-- The maximum of `decLen k S n` and `incLen k S n` equals `maxKRollercoasterLength k S`. -/
theorem max_decLen_incLen_eq_maxKRollercoasterLength {k : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) :
    max (decLen k S n) (incLen k S n) = maxKRollercoasterLength k S :=
  resLen_eq_maxKRollercoasterLength hk hS

/-! ## Section 1 Classical Theorems (Erdős–Szekeres & Dilworth) -/

/-- **Theorem 1** (`\label{thr-ES}`, Erdős–Szekeres 1935): every sequence of `a * b + 1` distinct
elements in a linear order contains a strictly increasing subsequence of length at least `a + 1`
or a strictly decreasing subsequence of length at least `b + 1`. -/
theorem erdosSzekeres_theorem {a b : ℕ} {S : Fin (a * b + 1) → α} (hS : Function.Injective S) :
    (∃ idx : List (Fin (a * b + 1)), IsIncSubseq S idx ∧ a + 1 ≤ idx.length) ∨
      ∃ idx : List (Fin (a * b + 1)), IsDecSubseq S idx ∧ b + 1 ≤ idx.length := by
  rcases exists_strictMonoOn_or_strictAntiOn_of_mul_lt hS (Nat.lt_succ_self (a * b)) with
    ⟨t, ht, hmono⟩ | ⟨t, ht, hanti⟩
  · exact .inl ⟨finsetToIdx t, isIncSubseq_finsetToIdx_iff.mpr hmono,
      by rw [length_finsetToIdx]; omega⟩
  · exact .inr ⟨finsetToIdx t, isDecSubseq_finsetToIdx_iff.mpr hanti,
      by rw [length_finsetToIdx]; omega⟩

/-- Private wrapper type for the sequence dominance poset `(i ≤ j ∧ S i ≤ S j)`. -/
private def SeqDom (_S : Fin n → α) : Type := Fin n

private def SeqDom.equiv (S : Fin n → α) : SeqDom S ≃ Fin n := Equiv.refl _

private instance (S : Fin n → α) : PartialOrder (SeqDom S) :=
  PartialOrder.lift (fun i : Fin n => (i, S i)) fun _ _ h => congrArg Prod.fst h

private instance (S : Fin n → α) : Fintype (SeqDom S) := inferInstanceAs (Fintype (Fin n))

private theorem SeqDom.le_iff (S : Fin n → α) {i j : SeqDom S} :
    i ≤ j ↔ SeqDom.equiv S i ≤ SeqDom.equiv S j ∧ S (SeqDom.equiv S i) ≤ S (SeqDom.equiv S j) :=
  Iff.rfl

/-- **Theorem 2** (`\label{thr-Dilworth}`, Dilworth 1950): any finite sequence `S` of distinct
elements can be partitioned into `k = ldsLength S` strictly increasing subsequences, where `k` is
the maximum length of a strictly decreasing subsequence in `S`. -/
theorem dilworth_sequence_theorem {S : Fin n → α} (hS : Function.Injective S) :
    ∃ f : Fin n → Fin (ldsLength S),
      ∀ c : Fin (ldsLength S),
        IsIncSubseq S (finsetToIdx (Finset.univ.filter fun i => f i = c)) := by
  classical
  let e := SeqDom.equiv S
  obtain ⟨A, f, hA, hf⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_isAntichain_and_chain_coloring (α := SeqDom S)
  let A' : Finset (Fin n) := A.map e.toEmbedding
  have hA_dec : IsDecSubseq S (finsetToIdx A') := by
    rw [isDecSubseq_finsetToIdx_iff]
    intro i hi j hj hij
    simp only [A', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hi hj
    obtain ⟨u, hu, rfl⟩ := hi
    obtain ⟨v, hv, rfl⟩ := hj
    by_contra hle
    exact hA hu hv (fun heq => (ne_of_lt hij) (congrArg e heq))
      ((SeqDom.le_iff S).mpr ⟨hij.le, not_lt.mp hle⟩)
  have hA_le : A.card ≤ ldsLength S := by
    have hcard : A.card = (finsetToIdx A').length := by
      rw [length_finsetToIdx, Finset.card_map]
    rw [hcard]
    exact length_le_ldsRange (fun i _ => ⟨Nat.zero_le _, i.isLt⟩) hA_dec
  refine ⟨fun i => Fin.castLE hA_le (f (e.symm i)), fun c => ?_⟩
  rw [isIncSubseq_finsetToIdx_iff]
  intro i hi j hj hij
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  have hfeq : f (e.symm i) = f (e.symm j) := Fin.castLE_injective hA_le (hi.trans hj.symm)
  have hne : e.symm i ≠ e.symm j := fun h => (ne_of_lt hij) (e.symm.injective h)
  rcases hf (f (e.symm j)) hfeq rfl hne with h1 | h2
  · have hle := ((SeqDom.le_iff S).mp h1).2
    simp only [e, Equiv.apply_symm_apply] at hle
    exact lt_of_le_of_ne hle (fun heq => (ne_of_lt hij) (hS heq))
  · exfalso
    have hle := ((SeqDom.le_iff S).mp h2).1
    simp only [e, Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle hij

/-- Dual of Dilworth's theorem (Mirsky's theorem) for sequences: any finite sequence `S` of
distinct elements can be partitioned into `lisLength S` strictly decreasing subsequences. -/
theorem mirsky_sequence_theorem {S : Fin n → α} (hS : Function.Injective S) :
    ∃ f : Fin n → Fin (lisLength S),
      ∀ c : Fin (lisLength S),
        IsDecSubseq S (finsetToIdx (Finset.univ.filter fun i => f i = c)) := by
  classical
  let e := SeqDom.equiv S
  obtain ⟨C, f, hC, hf⟩ := exists_isChain_and_antichain_coloring (α := SeqDom S)
  let C' : Finset (Fin n) := C.map e.toEmbedding
  have hC_inc : IsIncSubseq S (finsetToIdx C') := by
    rw [isIncSubseq_finsetToIdx_iff]
    intro i hi j hj hij
    simp only [C', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hi hj
    obtain ⟨u, hu, rfl⟩ := hi
    obtain ⟨v, hv, rfl⟩ := hj
    rcases hC hu hv (fun heq => (ne_of_lt hij) (congrArg e heq)) with h1 | h2
    · exact lt_of_le_of_ne ((SeqDom.le_iff S).mp h1).2 (fun heq => (ne_of_lt hij) (hS heq))
    · exfalso
      exact not_lt_of_ge ((SeqDom.le_iff S).mp h2).1 hij
  have hC_le : C.card ≤ lisLength S := by
    have hcard : C.card = (finsetToIdx C').length := by
      rw [length_finsetToIdx, Finset.card_map]
    rw [hcard]
    exact length_le_lisRange (fun i _ => ⟨Nat.zero_le _, i.isLt⟩) hC_inc
  refine ⟨fun i => Fin.castLE hC_le (f (e.symm i)), fun c => ?_⟩
  rw [isDecSubseq_finsetToIdx_iff]
  intro i hi j hj hij
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  have hfeq : f (e.symm i) = f (e.symm j) := Fin.castLE_injective hC_le (hi.trans hj.symm)
  have hne : e.symm i ≠ e.symm j := fun h => (ne_of_lt hij) (e.symm.injective h)
  by_contra hle
  exact hf (f (e.symm j)) hfeq rfl hne
    ((SeqDom.le_iff S).mpr (by simpa [e] using And.intro hij.le (not_lt.mp hle)))

/-! ## Section 4 Structural Gluing & Optimal Last-Run Lemmas (Lemmas 6 and 7) -/

/-- **Lemma 6** (`\label{lem:rollercoaster1}`, `main.tex:634-639`):
Let `A` be a `k`-rollercoaster in `S[0..i]` (indices `< i + 1`, matching 1-indexed `S[1:i+1]`)
with last run decreasing, and let `r` be an increasing subsequence in `S[i..x)` with `|r| ≥ k`.
Then there exists a `k`-rollercoaster in `S[0..x)` of length at least `|A| + |r| - 1` with last
run increasing. Moreover, if `A` does not end at `i` or `r` does not start at `i`, the length is
`A.length + r.length`. -/
theorem rollercoaster_glue_inc {k i x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (hix : i < x)
    {A r : List (Fin n)}
    (hA_range : InRange 0 (i + 1) A) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_dec : EndsDec (A.map S))
    (hr_range : InRange i x r) (hr_inc : IsIncSubseq S r) (hr_len : k ≤ r.length) :
    ∃ C : List (Fin n), InRange 0 x C ∧ IsKRollercoasterSubseq k S C ∧ EndsInc (C.map S) ∧
      A.length + r.length - 1 ≤ C.length ∧
      (A[A.length - 1]'(by obtain ⟨h, _⟩ := endsDec_iff.mp hA_dec; simp at h; omega) ≠
        r[0]'(by omega) → C.length = A.length + r.length) := by
  obtain ⟨hAlen, hAdec⟩ := endsDec_iff.mp hA_dec
  simp only [List.length_map] at hAlen
  have hrlen : 2 ≤ r.length := le_trans hk hr_len
  have hAlast_lt : A.length - 1 < A.length := by omega
  have hr0_lt : 0 < r.length := by omega
  have hr_rc : IsKRollercoaster k (r.map S) :=
    isKRollercoaster_of_strictInc hr_inc.pairwise_lt_map (by simpa using hr_len)
  have hr_start : StartsInc (r.map S) := startsInc_iff.mpr <| by
    refine ⟨by simpa using hrlen, ?_⟩
    rw [List.getElem_map, List.getElem_map]
    exact ((List.pairwise_iff_getElem.mp hr_inc) 0 1 (by omega) (by omega) (by omega)).2
  have hr_end_val : S (r[r.length - 2]'(by omega)) < S (r[r.length - 1]'(by omega)) :=
    ((List.pairwise_iff_getElem.mp hr_inc) (r.length - 2) (r.length - 1)
      (by omega) (by omega) (by omega)).2
  have hA_le_r : ∀ a ∈ A, ∀ b ∈ r, a ≤ b := by
    intro a ha b hb
    have h1 := (hA_range a ha).2
    have h2 := (hr_range b hb).1
    exact Fin.le_iff_val_le_val.mpr (by omega)
  by_cases hEq : A[A.length - 1]'hAlast_lt = r[0]'hr0_lt
  · refine ⟨A ++ r.tail, ?_, ?_, ?_, ?_, fun hne => absurd hEq hne⟩
    · intro u hu
      rcases List.mem_append.mp hu with huA | hur
      · exact ⟨Nat.zero_le _, lt_of_lt_of_le (hA_range u huA).2 (by omega)⟩
      · exact ⟨Nat.zero_le _, (hr_range u (List.mem_of_mem_tail hur)).2⟩
    · refine ⟨?_, ?_⟩
      · rw [IsSubseqIdx, List.pairwise_append]
        refine ⟨hA_rc.1, hr_inc.isSubseqIdx.tail, fun a ha b hb => ?_⟩
        have hb_gt : r[0]'hr0_lt < b := by
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hb
          simp only [List.length_tail] at ht
          rw [List.getElem_tail]
          exact (List.pairwise_iff_getElem.mp hr_inc.isSubseqIdx) 0 (t + 1) hr0_lt (by omega)
            (by omega)
        exact lt_of_le_of_lt (hA_le_r a ha (r[0]'hr0_lt) (List.getElem_mem hr0_lt)) hb_gt
      · rw [List.map_append, List.map_tail]
        exact glue_shared_endsDec_startsInc (hA_rc.1.adjDistinct_map hS)
          (hr_inc.isSubseqIdx.adjDistinct_map hS) hA_rc.2 hr_rc
          (endsDec_iff.mpr ⟨by simpa using hAlen, hAdec⟩) hr_start (by simpa using congrArg S hEq)
    · rw [endsInc_iff]
      have hlenC : ((A ++ r.tail).map S).length = A.length + (r.length - 1) := by simp
      refine ⟨by omega, ?_⟩
      rw [List.getElem_map, List.getElem_map]
      by_cases hr2 : r.length = 2
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_tail]
        rw [getElem_congr' (by omega) hAlast_lt (by omega), hEq,
          getElem_congr' (by omega) (by omega) (show 0 = r.length - 2 by omega),
          getElem_congr' (by omega) (by omega)
            (show ((A ++ r.tail).map S).length - 1 - A.length + 1 = r.length - 1 by omega)]
        exact hr_end_val
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_tail, List.getElem_tail]
        rw [getElem_congr' (by omega) (by omega)
            (show ((A ++ r.tail).map S).length - 2 - A.length + 1 = r.length - 2 by omega),
          getElem_congr' (by omega) (by omega)
            (show ((A ++ r.tail).map S).length - 1 - A.length + 1 = r.length - 1 by omega)]
        exact hr_end_val
    · simp; omega
  · have hA_lt_r : ∀ a ∈ A, ∀ b ∈ r, a < b := by
      intro a ha b hb
      have hle := hA_le_r a ha b hb
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact hlt
      · exfalso
        have ha_le_last : a ≤ A[A.length - 1]'hAlast_lt := by
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hp) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt
              ((List.pairwise_iff_getElem.mp hA_rc.1) p (A.length - 1) hp hAlast_lt hlt)
        have hr0_le_a : r[0]'hr0_lt ≤ a := by
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hb
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hr_inc.isSubseqIdx) 0 q hr0_lt hq hpos)
        have hlast_le_r0 := hA_le_r _ (List.getElem_mem hAlast_lt) _ (List.getElem_mem hr0_lt)
        exact hEq (le_antisymm hlast_le_r0 (le_trans hr0_le_a ha_le_last))
    refine ⟨A ++ r, ?_, ?_, ?_, ?_, fun _ => List.length_append⟩
    · intro u hu
      rcases List.mem_append.mp hu with huA | hur
      · exact ⟨Nat.zero_le _, lt_of_lt_of_le (hA_range u huA).2 (by omega)⟩
      · exact ⟨Nat.zero_le _, (hr_range u hur).2⟩
    · refine ⟨?_, ?_⟩
      · rw [IsSubseqIdx, List.pairwise_append]
        exact ⟨hA_rc.1, hr_inc.isSubseqIdx, hA_lt_r⟩
      · rw [List.map_append]
        exact glue_disjoint_endsDec_startsInc (hA_rc.1.adjDistinct_map hS)
          (hr_inc.isSubseqIdx.adjDistinct_map hS) hA_rc.2 hr_rc
          (endsDec_iff.mpr ⟨by simpa using hAlen, hAdec⟩) hr_start
          (by simpa using fun h => hEq (hS h))
    · rw [endsInc_iff]
      have hlenC : ((A ++ r).map S).length = A.length + r.length := by simp
      refine ⟨by omega, ?_⟩
      rw [List.getElem_map, List.getElem_map,
        List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rw [getElem_congr' (by omega) (by omega)
          (show ((A ++ r).map S).length - 2 - A.length = r.length - 2 by omega),
        getElem_congr' (by omega) (by omega)
          (show ((A ++ r).map S).length - 1 - A.length = r.length - 1 by omega)]
      exact hr_end_val
    · simp

/-- Order-dual of Lemma 6: gluing a `k`-rollercoaster ending
increasing with a decreasing subsequence of length at least `k`. -/
theorem rollercoaster_glue_dec {k i x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) (hix : i < x)
    {A r : List (Fin n)}
    (hA_range : InRange 0 (i + 1) A) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_inc : EndsInc (A.map S))
    (hr_range : InRange i x r) (hr_dec : IsDecSubseq S r) (hr_len : k ≤ r.length) :
    ∃ C : List (Fin n), InRange 0 x C ∧ IsKRollercoasterSubseq k S C ∧ EndsDec (C.map S) ∧
      A.length + r.length - 1 ≤ C.length ∧
      (A[A.length - 1]'(by obtain ⟨h, _⟩ := endsInc_iff.mp hA_inc; simp at h; omega) ≠
        r[0]'(by omega) → C.length = A.length + r.length) := by
  have hS' : Function.Injective (OrderDual.toDual ∘ S) :=
    OrderDual.toDual.injective.comp hS
  have hA_rc' : IsKRollercoasterSubseq k (OrderDual.toDual ∘ S) A :=
    ⟨hA_rc.1, by rw [← List.map_map]; exact isKRollercoaster_map_toDual_iff.mpr hA_rc.2⟩
  have hA_dec' : EndsDec (A.map (OrderDual.toDual ∘ S)) := by
    rw [← List.map_map]
    exact endsDec_map_toDual_iff.mpr hA_inc
  obtain ⟨C, hCr, hCrc, hCinc, hClen, hCdisj⟩ :=
    rollercoaster_glue_inc hk hS' hix hA_range hA_rc' hA_dec' hr_range
      (isDecSubseq_iff_dual.mp hr_dec) hr_len
  refine ⟨C, hCr, ⟨hCrc.1, ?_⟩, ?_, hClen, hCdisj⟩
  · exact isKRollercoaster_map_toDual_iff.mp (by rw [List.map_map]; exact hCrc.2)
  · exact endsInc_map_toDual_iff.mp (by rw [List.map_map]; exact hCinc)

/-- Decomposition of any `k`-rollercoaster subsequence ending in an increasing run into its last
increasing run `r = A.drop a` and (when `a > 0`) a prefix `k`-rollercoaster `A.take (a + 1)`
ending in a decreasing run. -/
theorem split_last_incRun {k : ℕ} {S : Fin n → α} {A : List (Fin n)}
    (hS : Function.Injective S) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_inc : EndsInc (A.map S)) :
    ∃ a : ℕ, a < A.length ∧
      IsIncRun (A.map S) a (A.length - 1) ∧
      k ≤ (A.drop a).length ∧
      IsIncSubseq S (A.drop a) ∧
      (0 < a → IsKRollercoasterSubseq k S (A.take (a + 1)) ∧ EndsDec ((A.take (a + 1)).map S)) := by
  obtain ⟨hlen, hlt⟩ := endsInc_iff.mp hA_inc
  simp only [List.length_map] at hlen
  have hadj := hA_rc.1.adjDistinct_map hS
  obtain ⟨p, q, hp, hq, hcr⟩ :=
    exists_isConstRun_containing (bs := dirs (A.map S)) (t := A.length - 2) (by simp; omega)
  have hq_eq : q = A.length - 2 := by
    have := hcr.isConstSlice.lt_length; simp at this; omega
  subst hq_eq
  have hsub2 : A.length - 1 - 1 = A.length - 2 := by omega
  have hrun : IsRun (A.map S) p (A.length - 1) :=
    (isRun_iff_isConstRun_dirs hadj (by simpa using hlen)).mpr ⟨by omega, hsub2.symm ▸ hcr⟩
  have hdir_last : (dirs (A.map S))[A.length - 2]'(by simp; omega) = true := by
    rw [getElem_dirs, decide_eq_true_eq]
    rw [getElem_congr' (by simp; omega) (by simp; omega) (show A.length - 2 = (A.map S).length - 2
          by simp),
      getElem_congr' (by simp; omega) (by simp; omega)
        (show A.length - 2 + 1 = (A.map S).length - 1 by simp; omega)]
    exact hlt
  have hinc : IsIncSlice (A.map S) p (A.length - 1) := by
    rw [isIncSlice_iff_adj]
    refine ⟨by omega, by simp; omega, fun t ht hpt htb => ?_⟩
    have h1 := hcr.isConstSlice.getElem_eq (t := t) (by simp at ht ⊢; omega) hpt (by omega)
    have h2 := hcr.isConstSlice.getElem_eq (t := A.length - 2) (by simp; omega) hp le_rfl
    have htrue : (dirs (A.map S))[t]'(by simp at ht ⊢; omega) = true :=
      h1.trans (h2.symm.trans hdir_last)
    rw [getElem_dirs, decide_eq_true_eq] at htrue
    exact htrue
  have hincRun : IsIncRun (A.map S) p (A.length - 1) := isIncRun_mk hrun hinc
  have hp_lt : p < A.length := by omega
  have hk_le : k ≤ (A.drop p).length := by
    have := hA_rc.2.run_len_ge hrun
    simp; omega
  have hdrop_inc : IsIncSubseq S (A.drop p) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    rw [List.getElem_drop, List.getElem_drop]
    have h1 := (List.pairwise_iff_getElem.mp hA_rc.1) (p + i) (p + j)
      (by simp at hi; omega) (by simp at hj; omega) (by omega)
    have h2 := hinc.lt_of_lt (i := p + i) (j := p + j)
      (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega) (by omega) (by simp at hj; omega)
    rw [List.getElem_map, List.getElem_map] at h2
    exact ⟨h1, h2⟩
  refine ⟨p, hp_lt, hincRun, hk_le, hdrop_inc, fun hp0 => ?_⟩
  have htake := take_isKRollercoaster_of_isIncRun hadj (by simpa using hlen) hA_rc.2 hincRun hp0
  rw [← List.map_take] at htake
  exact ⟨⟨hA_rc.1.take, htake.1⟩, htake.2⟩

/-- **Lemma 7** (`\label{lem:rollercoaster2}`, `main.tex:656-660`):
In a longest `k`-rollercoaster `A` of `S[0..x)` ending with an increasing run, if the last run
starts at `A[a]`, then `A.drop a` is a longest increasing subsequence of `S[(A[a])..x)`. -/
theorem longest_rollercoaster_last_run_is_lis {k x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) {A : List (Fin n)}
    (hA_range : InRange 0 x A) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_inc : EndsInc (A.map S)) (hA_opt : A.length = incLen k S x)
    {a : ℕ} (ha : a < A.length) (hrun : IsIncRun (A.map S) a (A.length - 1)) :
    (A.drop a).length = lisRange S (A[a]'ha).val x := by
  have hdrop_range : InRange (A[a]'ha).val x (A.drop a) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [List.getElem_drop]
    have hle : A[a]'ha ≤ A[a + t]'(by simp at ht; omega) := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hA_rc.1) a (a + t) ha
          (by simp at ht; omega) (by omega))
    exact ⟨Fin.le_iff_val_le_val.mp hle, (hA_range _ (List.getElem_mem _)).2⟩
  have hdrop_inc : IsIncSubseq S (A.drop a) := by
    refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
    rw [List.getElem_drop, List.getElem_drop]
    have h1 := (List.pairwise_iff_getElem.mp hA_rc.1) (a + p) (a + q)
      (by simp at hp; omega) (by simp at hq; omega) (by omega)
    have h2 := hrun.isIncSlice.lt_of_lt (i := a + p) (j := a + q)
      (by simp at hp ⊢; omega) (by simp at hq ⊢; omega) (by omega) (by omega) (by simp at hq; omega)
    rw [List.getElem_map, List.getElem_map] at h2
    exact ⟨h1, h2⟩
  apply le_antisymm (length_le_lisRange hdrop_range hdrop_inc)
  by_contra hlt
  push Not at hlt
  obtain ⟨r', hr'_range, hr'_inc, hr'_len⟩ := exists_lisRange (S := S) (A[a]'ha).val x
  have hrun_len : k ≤ (A.drop a).length := by
    have := hA_rc.2.run_len_ge hrun.isRun
    simp; omega
  have hr'_ge_k : k ≤ r'.length := by omega
  by_cases ha0 : a = 0
  · subst ha0
    have hr'_rc : IsKRollercoasterSubseq k S r' :=
      ⟨hr'_inc.isSubseqIdx, isKRollercoaster_of_strictInc hr'_inc.pairwise_lt_map (by simpa)⟩
    have hr'_ends : EndsInc (r'.map S) := endsInc_iff.mpr <| by
      refine ⟨by simp; omega, ?_⟩
      rw [List.getElem_map, List.getElem_map]
      simp only [List.length_map]
      exact ((List.pairwise_iff_getElem.mp hr'_inc) (r'.length - 2) (r'.length - 1)
        (by omega) (by omega) (by omega)).2
    have hle := length_le_incLen (fun u hu => ⟨Nat.zero_le _, (hr'_range u hu).2⟩) hr'_rc hr'_ends
    simp only [List.drop_zero] at hlt
    omega
  · obtain ⟨hlen, _⟩ := endsInc_iff.mp hA_inc
    simp only [List.length_map] at hlen
    have htake := take_isKRollercoaster_of_isIncRun (hA_rc.1.adjDistinct_map hS)
      (by simpa using hlen) hA_rc.2 hrun (by omega)
    rw [← List.map_take] at htake
    have htake_range : InRange 0 ((A[a]'ha).val + 1) (A.take (a + 1)) := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.getElem_take]
      have hle : A[t]'(by simp at ht; omega) ≤ A[a]'ha := by
        simp only [List.length_take] at ht
        rcases eq_or_lt_of_le (show t ≤ a by omega) with rfl | hlt'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hA_rc.1) t a (by omega) ha hlt')
      exact ⟨Nat.zero_le _, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hle)⟩
    have hax : (A[a]'ha).val < x := (hA_range _ (List.getElem_mem ha)).2
    obtain ⟨C, hCr, hCrc, hCinc, hClen, _⟩ :=
      rollercoaster_glue_inc hk hS hax htake_range ⟨hA_rc.1.take, htake.1⟩ htake.2
        hr'_range hr'_inc hr'_ge_k
    have hle := length_le_incLen hCr hCrc hCinc
    have htl : (A.take (a + 1)).length = a + 1 := by simp; omega
    have hdl : (A.drop a).length = A.length - a := List.length_drop
    omega

/-- Order-dual of Lemma 7: the last run of a longest
`k`-rollercoaster ending in a decreasing run is an LDS of the corresponding suffix. -/
theorem longest_rollercoaster_last_run_is_lds {k x : ℕ} {S : Fin n → α} (hk : 2 ≤ k)
    (hS : Function.Injective S) {A : List (Fin n)}
    (hA_range : InRange 0 x A) (hA_rc : IsKRollercoasterSubseq k S A)
    (hA_dec : EndsDec (A.map S)) (hA_opt : A.length = decLen k S x)
    {a : ℕ} (ha : a < A.length) (hrun : IsDecRun (A.map S) a (A.length - 1)) :
    (A.drop a).length = ldsRange S (A[a]'ha).val x := by
  have hS' : Function.Injective (OrderDual.toDual ∘ S) := OrderDual.toDual.injective.comp hS
  have hA_rc' : IsKRollercoasterSubseq k (OrderDual.toDual ∘ S) A :=
    ⟨hA_rc.1, by rw [← List.map_map]; exact isKRollercoaster_map_toDual_iff.mpr hA_rc.2⟩
  have hA_inc' : EndsInc (A.map (OrderDual.toDual ∘ S)) := by
    rw [← List.map_map]; exact endsInc_map_toDual_iff.mpr hA_dec
  have hrun' : IsIncRun (A.map (OrderDual.toDual ∘ S)) a (A.length - 1) := by
    rw [← List.map_map]
    exact isIncRun_map_toDual_iff.mpr hrun
  rw [ldsRange_eq_lisRange_dual]
  exact longest_rollercoaster_last_run_is_lis hk hS' hA_range hA_rc' hA_inc'
    (by rwa [← decLen_eq_incLen_dual]) ha hrun'

end Subsequences

end Papers.arxiv_1810_07422
