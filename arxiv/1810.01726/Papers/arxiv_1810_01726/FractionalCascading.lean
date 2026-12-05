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

public import Papers.arxiv_1810_01726.BinarySearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Fractional Cascading on Sorted Arrays (Lemma `lem:FC`)

This module formalizes the linear-space, linear-time fractional cascading data structure of
Chazelle–Guibas as adapted in Section 2.3 (Lemma `lem:FC`, `main.tex:105-118`) of
`arXiv:1810.01726`.

Given `n` sorted arrays `A : Fin n → Array α` of cumulative size `m = ∑ i, (A i).size`, we build
cascaded sorted arrays `F : Fin n → Array (FCEntry α)` by setting `F_0 = A_0` and merging `A_i`
with the sampled even-position (1-indexed even, i.e., 0-indexed odd) subarray `F_{i-1}^{even}` of
size `⌊|F_{i-1}| / 2⌋`, storing two lower-bound pointers `ptrA` and `ptrPrev` at every entry.

## Main definitions

- `Papers.arxiv_1810_01726.FCEntry`: entry storing `(val, ptrA, ptrPrev)` (3 words).
- `Papers.arxiv_1810_01726.FractionalCascading`: the cascaded arrays and total-size metadata.
- `Papers.arxiv_1810_01726.buildFC`: linear-time builder returning `(fc, buildSteps)`.
- `Papers.arxiv_1810_01726.queryFC`: general split-point query across `A[i], ..., A[i + k]`.
- `Papers.arxiv_1810_01726.queryFCLower`, `Papers.arxiv_1810_01726.queryFCUpper`,
  `Papers.arxiv_1810_01726.queryFCSuccessor`, `Papers.arxiv_1810_01726.queryFCPredecessor`:
  exact lower-bound, upper-bound, successor (`≥ x`), and predecessor (`≤ x`) queries.

## Main results

- `Papers.arxiv_1810_01726.buildFC_totalEntries_le`: total cascaded entries `≤ 2 * m`.
- `Papers.arxiv_1810_01726.buildFC_wordSize_le`: total word storage `≤ 6 * m + n`.
- `Papers.arxiv_1810_01726.buildFC_steps_le`: build time `≤ 14 * m + n`.
- `Papers.arxiv_1810_01726.fractional_cascading_lemma`: complete statement of Lemma `lem:FC`
  (`main.tex:105-108`) with exact predecessor/successor answers and `O(k + log m)` query time.
-/

public section

namespace Papers.arxiv_1810_01726

/-! ### Even Sampling, Sorted Merge, and Linear Two-Pointer Scan -/

section BuildPrimitives

variable {α : Type*}

/-- Subarray of elements at 0-indexed odd positions (`2 * j + 1`), corresponding to 1-indexed even
positions `F[2], F[4], ...`, with size `F.size / 2`. -/
@[expose] def sampleEven (F : Array α) : Array α :=
  Array.ofFn (fun j : Fin (F.size / 2) ↦ F[2 * j.val + 1]'(by omega))

@[simp]
theorem sampleEven_size (F : Array α) : (sampleEven F).size = F.size / 2 := by
  simp [sampleEven]

theorem sampleEven_getElem (F : Array α) (j : ℕ) (hj : j < (sampleEven F).size) :
    (sampleEven F)[j] = F[2 * j + 1]'(by rw [sampleEven_size] at hj; omega) := by
  simp [sampleEven]

/-- Sampling preserves sortedness. -/
theorem IsSortedArray.sampleEven [LE α] {F : Array α} (hF : IsSortedArray F) :
    IsSortedArray (sampleEven F) := by
  intro i j hi hj hij
  rw [sampleEven_getElem, sampleEven_getElem]
  exact hF (2 * i + 1) (2 * j + 1) _ _ (by omega)

/-- Auxiliary linear-time two-pointer merge of two sorted arrays, returning `(merged, steps)`. -/
def mergeSortedAux [LinearOrder α] (A B : Array α) (i j steps : ℕ) (acc : Array α) :
    Array α × ℕ :=
  if hi : i < A.size then
    if hj : j < B.size then
      if A[i] ≤ B[j] then
        mergeSortedAux A B (i + 1) j (steps + 1) (acc.push A[i])
      else
        mergeSortedAux A B i (j + 1) (steps + 1) (acc.push B[j])
    else
      mergeSortedAux A B (i + 1) j (steps + 1) (acc.push A[i])
  else
    if hj : j < B.size then
      mergeSortedAux A B i (j + 1) (steps + 1) (acc.push B[j])
    else
      (acc, steps)
termination_by (A.size - i) + (B.size - j)
decreasing_by all_goals omega

/-- Linear-time merge of two sorted arrays `A` and `B`, returning `(merged, steps)`. -/
@[expose] def mergeSorted [LinearOrder α] (A B : Array α) : Array α × ℕ :=
  mergeSortedAux A B 0 0 0 #[]

private lemma mergeSortedAux_size_steps [LinearOrder α] (A B : Array α) :
    ∀ fuel i j steps (acc : Array α),
      (A.size - i) + (B.size - j) = fuel →
      i ≤ A.size → j ≤ B.size →
      (mergeSortedAux A B i j steps acc).1.size = acc.size + fuel ∧
      (mergeSortedAux A B i j steps acc).2 = steps + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j steps acc hfuel hi hj
    rw [mergeSortedAux]
    have hni : ¬ i < A.size := by omega
    have hnj : ¬ j < B.size := by omega
    simp only [hni, ↓reduceDIte, hnj, add_zero, and_self]
  | succ f ih =>
    intro i j steps acc hfuel hi hj
    rw [mergeSortedAux]
    by_cases hlti : i < A.size
    · by_cases hltj : j < B.size
      · simp only [hlti, ↓reduceDIte, hltj]
        by_cases hle : A[i] ≤ B[j]
        · simp only [hle, ↓reduceIte]
          have hrec := ih (i + 1) j (steps + 1) (acc.push A[i]) (by omega) (by omega) hj
          rw [Array.size_push] at hrec
          omega
        · simp only [hle, ↓reduceIte]
          have hrec := ih i (j + 1) (steps + 1) (acc.push B[j]) (by omega) hi (by omega)
          rw [Array.size_push] at hrec
          omega
      · simp only [hlti, ↓reduceDIte, hltj]
        have hrec := ih (i + 1) j (steps + 1) (acc.push A[i]) (by omega) (by omega) hj
        rw [Array.size_push] at hrec
        omega
    · by_cases hltj : j < B.size
      · simp only [hlti, ↓reduceDIte, hltj]
        have hrec := ih i (j + 1) (steps + 1) (acc.push B[j]) (by omega) hi (by omega)
        rw [Array.size_push] at hrec
        omega
      · omega

private lemma mergeSortedAux_sorted [LinearOrder α] (A B : Array α)
    (hA : IsSortedArray A) (hB : IsSortedArray B) :
    ∀ fuel i j steps (acc : Array α),
      (A.size - i) + (B.size - j) = fuel →
      i ≤ A.size → j ≤ B.size →
      IsSortedArray acc →
      (∀ k (hk : k < acc.size) (hi' : i < A.size), acc[k] ≤ A[i]) →
      (∀ k (hk : k < acc.size) (hj' : j < B.size), acc[k] ≤ B[j]) →
      IsSortedArray (mergeSortedAux A B i j steps acc).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j steps acc hfuel hi hj hacc _ _
    rw [mergeSortedAux]
    have hni : ¬ i < A.size := by omega
    have hnj : ¬ j < B.size := by omega
    simp only [hni, ↓reduceDIte, hnj]
    exact hacc
  | succ f ih =>
    intro i j steps acc hfuel hi hj hacc haccA haccB
    have push_sorted : ∀ x, (∀ k (hk : k < acc.size), acc[k] ≤ x) →
        IsSortedArray (acc.push x) := by
      intro x hx a b ha hb hab
      rw [Array.size_push] at ha hb
      by_cases hb' : b < acc.size
      · have ha' : a < acc.size := by omega
        rw [Array.getElem_push_lt ha', Array.getElem_push_lt hb']
        exact hacc a b ha' hb' hab
      · have hbEq : b = acc.size := by omega
        subst hbEq
        rw [Array.getElem_push_eq]
        by_cases ha' : a < acc.size
        · rw [Array.getElem_push_lt ha']
          exact hx a ha'
        · have haEq : a = acc.size := by omega
          subst haEq
          rw [Array.getElem_push_eq]
    rw [mergeSortedAux]
    by_cases hlti : i < A.size
    · by_cases hltj : j < B.size
      · simp only [hlti, ↓reduceDIte, hltj]
        by_cases hle : A[i] ≤ B[j]
        · simp only [hle, ↓reduceIte]
          apply ih (i + 1) j (steps + 1) (acc.push A[i]) (by omega) (by omega) hj
            (push_sorted A[i] (fun k hk ↦ haccA k hk hlti))
          · intro k hk hi'
            rw [Array.size_push] at hk
            by_cases hk' : k < acc.size
            · rw [Array.getElem_push_lt hk']
              exact le_trans (haccA k hk' hlti) (hA i (i + 1) hlti hi' (by omega))
            · have hkEq : k = acc.size := by omega
              subst hkEq
              rw [Array.getElem_push_eq]
              exact hA i (i + 1) hlti hi' (by omega)
          · intro k hk hj'
            rw [Array.size_push] at hk
            by_cases hk' : k < acc.size
            · rw [Array.getElem_push_lt hk']
              exact haccB k hk' hj'
            · have hkEq : k = acc.size := by omega
              subst hkEq
              rw [Array.getElem_push_eq]
              exact hle
        · simp only [hle, ↓reduceIte]
          have hlt : B[j] ≤ A[i] := le_of_not_ge hle
          apply ih i (j + 1) (steps + 1) (acc.push B[j]) (by omega) hi (by omega)
            (push_sorted B[j] (fun k hk ↦ haccB k hk hltj))
          · intro k hk hi'
            rw [Array.size_push] at hk
            by_cases hk' : k < acc.size
            · rw [Array.getElem_push_lt hk']
              exact haccA k hk' hi'
            · have hkEq : k = acc.size := by omega
              subst hkEq
              rw [Array.getElem_push_eq]
              exact hlt
          · intro k hk hj'
            rw [Array.size_push] at hk
            by_cases hk' : k < acc.size
            · rw [Array.getElem_push_lt hk']
              exact le_trans (haccB k hk' hltj) (hB j (j + 1) hltj hj' (by omega))
            · have hkEq : k = acc.size := by omega
              subst hkEq
              rw [Array.getElem_push_eq]
              exact hB j (j + 1) hltj hj' (by omega)
      · simp only [hlti, ↓reduceDIte, hltj]
        apply ih (i + 1) j (steps + 1) (acc.push A[i]) (by omega) (by omega) hj
          (push_sorted A[i] (fun k hk ↦ haccA k hk hlti))
        · intro k hk hi'
          rw [Array.size_push] at hk
          by_cases hk' : k < acc.size
          · rw [Array.getElem_push_lt hk']
            exact le_trans (haccA k hk' hlti) (hA i (i + 1) hlti hi' (by omega))
          · have hkEq : k = acc.size := by omega
            subst hkEq
            rw [Array.getElem_push_eq]
            exact hA i (i + 1) hlti hi' (by omega)
        · intro _ _ hj'; exact (hltj hj').elim
    · by_cases hltj : j < B.size
      · simp only [hlti, ↓reduceDIte, hltj]
        apply ih i (j + 1) (steps + 1) (acc.push B[j]) (by omega) hi (by omega)
          (push_sorted B[j] (fun k hk ↦ haccB k hk hltj))
        · intro _ _ hi'; exact (hlti hi').elim
        · intro k hk hj'
          rw [Array.size_push] at hk
          by_cases hk' : k < acc.size
          · rw [Array.getElem_push_lt hk']
            exact le_trans (haccB k hk' hltj) (hB j (j + 1) hltj hj' (by omega))
          · have hkEq : k = acc.size := by omega
            subst hkEq
            rw [Array.getElem_push_eq]
            exact hB j (j + 1) hltj hj' (by omega)
      · omega

private lemma mergeSortedAux_mem [LinearOrder α] (A B : Array α) :
    ∀ fuel i j steps (acc : Array α),
      (A.size - i) + (B.size - j) = fuel →
      i ≤ A.size → j ≤ B.size →
      (∀ x, (∃ k, ∃ hk : k < acc.size, acc[k] = x) →
        ∃ k, ∃ hk : k < (mergeSortedAux A B i j steps acc).1.size,
          (mergeSortedAux A B i j steps acc).1[k] = x) ∧
      (∀ q, i ≤ q → ∀ hq : q < A.size,
        ∃ k, ∃ hk : k < (mergeSortedAux A B i j steps acc).1.size,
          (mergeSortedAux A B i j steps acc).1[k] = A[q]) ∧
      (∀ r, j ≤ r → ∀ hr : r < B.size,
        ∃ k, ∃ hk : k < (mergeSortedAux A B i j steps acc).1.size,
          (mergeSortedAux A B i j steps acc).1[k] = B[r]) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j steps acc hfuel hi hj
    rw [mergeSortedAux]
    have hni : ¬ i < A.size := by omega
    have hnj : ¬ j < B.size := by omega
    simp only [hni, ↓reduceDIte, hnj]
    exact ⟨fun _ h ↦ h, fun q hq hlt ↦ by omega, fun r hr hlt ↦ by omega⟩
  | succ f ih =>
    intro i j steps acc hfuel hi hj
    have lift_acc : ∀ (acc' : Array α) (x : α), acc' = acc.push x →
        (∀ y, (∃ k, ∃ hk : k < acc.size, acc[k] = y) →
          ∃ k, ∃ hk : k < acc'.size, acc'[k] = y) ∧
        (∃ k, ∃ hk : k < acc'.size, acc'[k] = x) := by
      intro acc' x hEq
      subst hEq
      constructor
      · rintro y ⟨k, hk, rfl⟩
        exact ⟨k, by rw [Array.size_push]; omega, Array.getElem_push_lt hk⟩
      · exact ⟨acc.size, by rw [Array.size_push]; omega, Array.getElem_push_eq⟩
    rw [mergeSortedAux]
    by_cases hlti : i < A.size
    · by_cases hltj : j < B.size
      · simp only [hlti, ↓reduceDIte, hltj]
        by_cases hle : A[i] ≤ B[j]
        · simp only [hle, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih (i + 1) j (steps + 1) (acc.push A[i]) (by omega) (by omega) hj
          obtain ⟨hl, hx⟩ := lift_acc (acc.push A[i]) A[i] rfl
          refine ⟨fun y hy ↦ h1 y (hl y hy), fun q hq hlt ↦ ?_, h3⟩
          by_cases hqEq : q = i
          · subst hqEq; exact h1 A[q] hx
          · exact h2 q (by omega) hlt
        · simp only [hle, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih i (j + 1) (steps + 1) (acc.push B[j]) (by omega) hi (by omega)
          obtain ⟨hl, hx⟩ := lift_acc (acc.push B[j]) B[j] rfl
          refine ⟨fun y hy ↦ h1 y (hl y hy), h2, fun r hr hlt ↦ ?_⟩
          by_cases hrEq : r = j
          · subst hrEq; exact h1 B[r] hx
          · exact h3 r (by omega) hlt
      · simp only [hlti, ↓reduceDIte, hltj]
        obtain ⟨h1, h2, h3⟩ := ih (i + 1) j (steps + 1) (acc.push A[i]) (by omega) (by omega) hj
        obtain ⟨hl, hx⟩ := lift_acc (acc.push A[i]) A[i] rfl
        refine ⟨fun y hy ↦ h1 y (hl y hy), fun q hq hlt ↦ ?_, h3⟩
        by_cases hqEq : q = i
        · subst hqEq; exact h1 A[q] hx
        · exact h2 q (by omega) hlt
    · by_cases hltj : j < B.size
      · simp only [hlti, ↓reduceDIte, hltj]
        obtain ⟨h1, h2, h3⟩ := ih i (j + 1) (steps + 1) (acc.push B[j]) (by omega) hi (by omega)
        obtain ⟨hl, hx⟩ := lift_acc (acc.push B[j]) B[j] rfl
        refine ⟨fun y hy ↦ h1 y (hl y hy), h2, fun r hr hlt ↦ ?_⟩
        by_cases hrEq : r = j
        · subst hrEq; exact h1 B[r] hx
        · exact h3 r (by omega) hlt
      · omega

theorem mergeSorted_size [LinearOrder α] (A B : Array α) :
    (mergeSorted A B).1.size = A.size + B.size := by
  have h := (mergeSortedAux_size_steps A B (A.size + B.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _)).1
  simpa [mergeSorted] using h

theorem mergeSorted_steps [LinearOrder α] (A B : Array α) :
    (mergeSorted A B).2 = A.size + B.size := by
  have h := (mergeSortedAux_size_steps A B (A.size + B.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _)).2
  simpa [mergeSorted] using h

theorem mergeSorted_sorted [LinearOrder α] {A B : Array α}
    (hA : IsSortedArray A) (hB : IsSortedArray B) :
    IsSortedArray (mergeSorted A B).1 :=
  mergeSortedAux_sorted A B hA hB (A.size + B.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim)
    (fun _ hk _ ↦ (Nat.not_lt_zero _ hk).elim)
    (fun _ hk _ ↦ (Nat.not_lt_zero _ hk).elim)

theorem mergeSorted_mem_left [LinearOrder α] (A B : Array α) {q : ℕ} (hq : q < A.size) :
    ∃ (k : ℕ) (hk : k < (mergeSorted A B).1.size), (mergeSorted A B).1[k] = A[q] :=
  (mergeSortedAux_mem A B (A.size + B.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _)).2.1 q (Nat.zero_le _) hq

theorem mergeSorted_mem_right [LinearOrder α] (A B : Array α) {r : ℕ} (hr : r < B.size) :
    ∃ (k : ℕ) (hk : k < (mergeSorted A B).1.size), (mergeSorted A B).1[k] = B[r] :=
  (mergeSortedAux_mem A B (A.size + B.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _)).2.2 r (Nat.zero_le _) hr

/-- Linear two-pointer scan computing the lower bound of every element of sorted array `M` inside
sorted array `X`, returning `(ptrs, steps)` where `ptrs.size = M.size` and
`steps ≤ M.size + X.size`. -/
def scanLowerBoundsAux [LinearOrder α] (M X : Array α) (k j steps : ℕ) (acc : Array ℕ) :
    Array ℕ × ℕ :=
  if hk : k < M.size then
    if hj : j < X.size then
      if X[j] < M[k] then
        scanLowerBoundsAux M X k (j + 1) (steps + 1) acc
      else
        scanLowerBoundsAux M X (k + 1) j (steps + 1) (acc.push j)
    else
      scanLowerBoundsAux M X (k + 1) j (steps + 1) (acc.push j)
  else
    (acc, steps)
termination_by (M.size - k) + (X.size - j)
decreasing_by all_goals omega

/-- Compute lower-bound pointers from every element of `M` into `X` in linear time. -/
@[expose] def scanLowerBounds [LinearOrder α] (M X : Array α) : Array ℕ × ℕ :=
  scanLowerBoundsAux M X 0 0 0 #[]

private lemma scanLowerBoundsAux_spec [LinearOrder α] (M X : Array α)
    (hM : IsSortedArray M) (hX : IsSortedArray X) :
    ∀ fuel k j steps (acc : Array ℕ),
      (M.size - k) + (X.size - j) = fuel →
      k ≤ M.size → j ≤ X.size → acc.size = k →
      (∀ t (ht : t < acc.size) (htM : t < M.size), IsLowerBound X M[t] acc[t]) →
      (∀ r, r < j → ∀ (hsz : r < X.size) (hk' : k < M.size), X[r] < M[k]) →
      (scanLowerBoundsAux M X k j steps acc).1.size = M.size ∧
      (scanLowerBoundsAux M X k j steps acc).2 ≤ steps + fuel ∧
      (∀ t (htM : t < M.size) (htR : t < (scanLowerBoundsAux M X k j steps acc).1.size),
        IsLowerBound X M[t] (scanLowerBoundsAux M X k j steps acc).1[t]) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k j steps acc hfuel hk hj hacc hinv _
    rw [scanLowerBoundsAux]
    have hnk : ¬ k < M.size := by omega
    simp only [hnk, ↓reduceDIte, add_zero]
    exact ⟨by omega, le_rfl, fun t htM htR ↦ hinv t htR htM⟩
  | succ f ih =>
    intro k j steps acc hfuel hk hj hacc hinv hlt
    rw [scanLowerBoundsAux]
    by_cases hltK : k < M.size
    · by_cases hltJ : j < X.size
      · simp only [hltK, ↓reduceDIte, hltJ]
        by_cases hcmp : X[j] < M[k]
        · simp only [hcmp, ↓reduceIte]
          have hrec := ih k (j + 1) (steps + 1) acc (by omega) hk (by omega) hacc hinv
            (fun r hr hsz hk' ↦ by
              by_cases hrj : r = j
              · subst hrj; exact hcmp
              · exact hlt r (by omega) hsz hk')
          exact ⟨hrec.1, by omega, hrec.2.2⟩
        · simp only [hcmp, ↓reduceIte]
          have hge : M[k] ≤ X[j] := le_of_not_gt hcmp
          have hlbk : IsLowerBound X M[k] j :=
            ⟨hj, fun r hr hsz ↦ hlt r hr hsz hltK,
              fun r hr hsz ↦ le_trans hge (hX j r hltJ hsz hr)⟩
          have hrec := ih (k + 1) j (steps + 1) (acc.push j) (by omega) (by omega) hj
            (by rw [Array.size_push]; omega)
            (fun t ht htM ↦ by
              rw [Array.size_push] at ht
              by_cases ht' : t < acc.size
              · rw [Array.getElem_push_lt ht']
                exact hinv t ht' htM
              · have htk : t = k := by omega
                have htacc : t = acc.size := by omega
                subst htk
                have hget : (acc.push j)[t]'(by rw [Array.size_push]; omega) = j := by
                  simp [htacc]
                rw [hget]
                exact hlbk)
            (fun r hr hsz hk' ↦
              lt_of_lt_of_le (hlt r hr hsz hltK) (hM k (k + 1) hltK hk' (by omega)))
          exact ⟨hrec.1, by omega, hrec.2.2⟩
      · simp only [hltK, ↓reduceDIte, hltJ]
        have hjEq : j = X.size := by omega
        have hlbk : IsLowerBound X M[k] j :=
          ⟨hj, fun r hr hsz ↦ hlt r hr hsz hltK, fun r hr hsz ↦ by omega⟩
        have hrec := ih (k + 1) j (steps + 1) (acc.push j) (by omega) (by omega) hj
          (by rw [Array.size_push]; omega)
          (fun t ht htM ↦ by
            rw [Array.size_push] at ht
            by_cases ht' : t < acc.size
            · rw [Array.getElem_push_lt ht']
              exact hinv t ht' htM
            · have htk : t = k := by omega
              have htacc : t = acc.size := by omega
              subst htk
              have hget : (acc.push j)[t]'(by rw [Array.size_push]; omega) = j := by
                simp [htacc]
              rw [hget]
              exact hlbk)
          (fun r hr hsz hk' ↦
            lt_of_lt_of_le (hlt r hr hsz hltK) (hM k (k + 1) hltK hk' (by omega)))
        exact ⟨hrec.1, by omega, hrec.2.2⟩
    · simp only [hltK, ↓reduceDIte]
      exact ⟨by omega, by omega, fun t htM htR ↦ hinv t htR htM⟩

theorem scanLowerBounds_size [LinearOrder α] {M X : Array α}
    (hM : IsSortedArray M) (hX : IsSortedArray X) :
    (scanLowerBounds M X).1.size = M.size :=
  (scanLowerBoundsAux_spec M X hM hX (M.size + X.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl
    (fun _ ht _ ↦ (Nat.not_lt_zero _ ht).elim)
    (fun _ hr _ _ ↦ (Nat.not_lt_zero _ hr).elim)).1

theorem scanLowerBounds_steps_le [LinearOrder α] {M X : Array α}
    (hM : IsSortedArray M) (hX : IsSortedArray X) :
    (scanLowerBounds M X).2 ≤ M.size + X.size := by
  have h := (scanLowerBoundsAux_spec M X hM hX (M.size + X.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl
    (fun _ ht _ ↦ (Nat.not_lt_zero _ ht).elim)
    (fun _ hr _ _ ↦ (Nat.not_lt_zero _ hr).elim)).2.1
  simpa [scanLowerBounds] using h

theorem scanLowerBounds_spec [LinearOrder α] {M X : Array α}
    (hM : IsSortedArray M) (hX : IsSortedArray X)
    {t : ℕ} (htM : t < M.size) (htR : t < (scanLowerBounds M X).1.size) :
    IsLowerBound X M[t] (scanLowerBounds M X).1[t] :=
  (scanLowerBoundsAux_spec M X hM hX (M.size + X.size) 0 0 0 #[]
    (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl
    (fun _ ht _ ↦ (Nat.not_lt_zero _ ht).elim)
    (fun _ hr _ _ ↦ (Nat.not_lt_zero _ hr).elim)).2.2 t htM htR

end BuildPrimitives

/-! ### Fractional Cascading Structure and Construction -/

section FCDataStructure

variable {α : Type*}

/-- A single entry of the cascaded array `F_i` (`main.tex:115`), storing the value `val`,
lower-bound pointer `ptrA` into `A_i`, and lower-bound pointer `ptrPrev` into `F_{i-1}^{even}`
(3 words total). -/
@[ext]
structure FCEntry (α : Type*) where
  /-- Key stored in the cascaded array. -/
  val : α
  /-- First index in `A_i` with value `≥ val` (or `|A_i|` if none). -/
  ptrA : ℕ
  /-- First index in `F_{i-1}^{even}` with value `≥ val` (or `|F_{i-1}^{even}|` if none). -/
  ptrPrev : ℕ

/-- Fractional cascading data structure over `n` sorted arrays (`main.tex:105-118`). -/
structure FractionalCascading (α : Type*) (n : ℕ) where
  /-- Cascaded arrays `F_0, ..., F_{n-1}`. -/
  levels : Fin n → Array (FCEntry α)
  /-- Sizes of the original input arrays `A_0, ..., A_{n-1}`. -/
  origSize : Fin n → ℕ

/-- Extract the sorted array of keys from a level `F_i`. -/
@[expose] def levelVals (F : Array (FCEntry α)) : Array α :=
  F.map FCEntry.val

@[simp]
theorem levelVals_size (F : Array (FCEntry α)) : (levelVals F).size = F.size := by
  simp [levelVals]

theorem levelVals_getElem (F : Array (FCEntry α)) (i : ℕ) (hi : i < (levelVals F).size) :
    (levelVals F)[i] = (F[i]'(by simpa using hi)).val := by
  simp [levelVals]

/-- Total number of stored entries `∑ i, |F_i|` across all cascaded arrays. -/
@[expose] def FractionalCascading.totalEntries {n : ℕ} (fc : FractionalCascading α n) : ℕ :=
  ∑ i : Fin n, (fc.levels i).size

/-- Total word storage of the fractional cascading data structure: 3 words per `FCEntry` plus
1 header word per level. -/
@[expose] def FractionalCascading.wordSize {n : ℕ} (fc : FractionalCascading α n) : ℕ :=
  ∑ i : Fin n, (3 * (fc.levels i).size + 1)

/-- Cumulative size `m = ∑ i, |A_i|` of a family of `n` arrays. -/
@[expose] def cumulativeSize {n : ℕ} (A : Fin n → Array α) : ℕ :=
  ∑ i : Fin n, (A i).size

theorem cumulativeSize_eq_sum {n : ℕ} (A : Fin n → Array α) :
    cumulativeSize A = ∑ i : Fin n, (A i).size := rfl

/-- Build one cascaded level from `A_i` and the previous level's values `prevVals`, returning
`(entries, steps)`. -/
def buildLevel [LinearOrder α] (Ai prevVals : Array α) : Array (FCEntry α) × ℕ :=
  let sampled := sampleEven prevVals
  let sampleSteps := prevVals.size / 2
  let (merged, mergeSteps) := mergeSorted Ai sampled
  let (ptrsA, scanASteps) := scanLowerBounds merged Ai
  let (ptrsP, scanPSteps) := scanLowerBounds merged sampled
  let entries : Array (FCEntry α) :=
    Array.ofFn (fun k : Fin merged.size ↦
      { val := merged[k.val]
        ptrA := if h : k.val < ptrsA.size then ptrsA[k.val] else Ai.size
        ptrPrev := if h : k.val < ptrsP.size then ptrsP[k.val] else sampled.size })
  (entries, sampleSteps + mergeSteps + scanASteps + scanPSteps + merged.size + 1)

/-- Build the full fractional cascading array list inductively for levels `0, ..., k - 1`,
returning `(levelsArray, totalSteps)`. -/
def buildFCList [LinearOrder α] {n : ℕ} (A : Fin n → Array α) :
    (k : ℕ) → k ≤ n → Array (Array (FCEntry α)) × ℕ
  | 0, _ => (#[], 0)
  | k + 1, hk =>
    let (prevLevels, prevSteps) := buildFCList A k (Nat.le_of_succ_le hk)
    let prevVals :=
      if h : 0 < prevLevels.size then levelVals prevLevels[prevLevels.size - 1] else #[]
    let (lvl, lvlSteps) := buildLevel (A ⟨k, hk⟩) prevVals
    (prevLevels.push lvl, prevSteps + lvlSteps)

/-- Build the fractional cascading data structure over `A : Fin n → Array α`, returning
`(fc, buildSteps)`. -/
@[expose] def buildFC [LinearOrder α] {n : ℕ} (A : Fin n → Array α) :
    FractionalCascading α n × ℕ :=
  let (arr, steps) := buildFCList A n le_rfl
  let fc : FractionalCascading α n :=
    { levels := fun i ↦ if h : i.val < arr.size then arr[i.val] else #[]
      origSize := fun i ↦ (A i).size }
  (fc, steps)

private lemma buildLevel_spec [LinearOrder α] {Ai prevVals : Array α}
    (hAi : IsSortedArray Ai) (hPrev : IsSortedArray prevVals) :
    let res := buildLevel Ai prevVals
    let sampled := sampleEven prevVals
    res.1.size = Ai.size + prevVals.size / 2 ∧
    res.2 ≤ 4 * res.1.size + Ai.size + 2 * (prevVals.size / 2) + 1 ∧
    IsSortedArray (levelVals res.1) ∧
    (∀ q (hq : q < Ai.size),
      ∃ (k : ℕ) (hk : k < res.1.size), res.1[k].val = Ai[q]) ∧
    (∀ r (hr : r < sampled.size),
      ∃ (k : ℕ) (hk : k < res.1.size), res.1[k].val = sampled[r]) ∧
    (∀ k (hk : k < res.1.size),
      IsLowerBound Ai res.1[k].val res.1[k].ptrA ∧
      IsLowerBound sampled res.1[k].val res.1[k].ptrPrev) := by
  intro res sampled
  have hS : IsSortedArray sampled := hPrev.sampleEven
  set merged := (mergeSorted Ai sampled).1
  have hM : IsSortedArray merged := mergeSorted_sorted hAi hS
  have hMsz : merged.size = Ai.size + prevVals.size / 2 := by
    rw [mergeSorted_size, sampleEven_size]
  have hRsz : res.1.size = merged.size := by
    simp [res, buildLevel, merged, sampled]
  have hPA : (scanLowerBounds merged Ai).1.size = merged.size :=
    scanLowerBounds_size hM hAi
  have hPP : (scanLowerBounds merged sampled).1.size = merged.size :=
    scanLowerBounds_size hM hS
  have hval : ∀ k (hk : k < res.1.size), res.1[k].val = merged[k]'(by omega) := by
    intro k hk
    simp [res, buildLevel, merged, sampled]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := mergeSorted_steps Ai sampled
    have h2 := scanLowerBounds_steps_le hM hAi
    have h3 := scanLowerBounds_steps_le hM hS
    have h4 : sampled.size = prevVals.size / 2 := sampleEven_size prevVals
    change (prevVals.size / 2 + (mergeSorted Ai sampled).2 +
      (scanLowerBounds merged Ai).2 + (scanLowerBounds merged sampled).2 +
      merged.size + 1) ≤ _
    omega
  · intro i j hi hj hij
    rw [levelVals_getElem, levelVals_getElem]
    rw [levelVals_size] at hi hj
    rw [hval i hi, hval j hj]
    exact hM i j (by omega) (by omega) hij
  · intro q hq
    obtain ⟨k, hk, heq⟩ := mergeSorted_mem_left Ai sampled hq
    refine ⟨k, by rw [hRsz]; exact hk, ?_⟩
    rw [hval k (by rw [hRsz]; exact hk)]
    exact heq
  · intro r hr
    obtain ⟨k, hk, heq⟩ := mergeSorted_mem_right Ai sampled hr
    refine ⟨k, by rw [hRsz]; exact hk, ?_⟩
    rw [hval k (by rw [hRsz]; exact hk)]
    exact heq
  · intro k hk
    have hkM : k < merged.size := by rw [← hRsz]; exact hk
    have hptrA : res.1[k].ptrA = (scanLowerBounds merged Ai).1[k]'(by omega) := by
      simp [res, buildLevel, merged, sampled, hPA]
    have hptrP : res.1[k].ptrPrev = (scanLowerBounds merged sampled).1[k]'(by omega) := by
      simp [res, buildLevel, merged, sampled, hPP]
    rw [hval k hk, hptrA, hptrP]
    exact ⟨scanLowerBounds_spec hM hAi hkM (by omega),
      scanLowerBounds_spec hM hS hkM (by omega)⟩

/-- Validity invariant of a `FractionalCascading` structure with respect to `A`. -/
structure FCValid [LinearOrder α] {n : ℕ} (A : Fin n → Array α)
    (fc : FractionalCascading α n) : Prop where
  /-- Stored original sizes match `A`. -/
  origSize_eq : ∀ i : Fin n, fc.origSize i = (A i).size
  /-- Every cascaded level is sorted. -/
  level_sorted : ∀ i : Fin n, IsSortedArray (levelVals (fc.levels i))
  /-- Every element of `A i` appears in `fc.levels i`. -/
  mem_A : ∀ (i : Fin n) (q : ℕ) (hq : q < (A i).size),
    ∃ (k : ℕ) (hk : k < (fc.levels i).size), (fc.levels i)[k].val = (A i)[q]
  /-- Every element of `sampleEven (levelVals (fc.levels (i - 1)))` appears in `fc.levels i`. -/
  mem_prev : ∀ (i : Fin n) (hi : 0 < i.val) (r : ℕ)
      (hr : r < (sampleEven (levelVals (fc.levels ⟨i.val - 1, by omega⟩))).size),
    ∃ (k : ℕ) (hk : k < (fc.levels i).size),
      (fc.levels i)[k].val = (sampleEven (levelVals (fc.levels ⟨i.val - 1, by omega⟩)))[r]
  /-- `ptrA` is the exact lower bound into `A i`. -/
  ptrA_spec : ∀ (i : Fin n) (k : ℕ) (hk : k < (fc.levels i).size),
    IsLowerBound (A i) (fc.levels i)[k].val (fc.levels i)[k].ptrA
  /-- `ptrPrev` is the exact lower bound into `sampleEven (levelVals (fc.levels (i - 1)))`. -/
  ptrPrev_spec : ∀ (i : Fin n) (hi : 0 < i.val) (k : ℕ) (hk : k < (fc.levels i).size),
    IsLowerBound (sampleEven (levelVals (fc.levels ⟨i.val - 1, by omega⟩)))
      (fc.levels i)[k].val (fc.levels i)[k].ptrPrev

private lemma buildFCList_size [LinearOrder α] {n : ℕ} (A : Fin n → Array α) :
    ∀ k (hk : k ≤ n), (buildFCList A k hk).1.size = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp [buildFCList, Array.size_push, ih (Nat.le_of_succ_le hk)]

private lemma buildFCList_spec [LinearOrder α] {n : ℕ} (A : Fin n → Array α)
    (hA : ∀ i : Fin n, IsSortedArray (A i)) :
    ∀ k (hk : k ≤ n),
      let res := buildFCList A k hk
      (∑ i : Fin k, (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)).size) +
        (if h0 : 0 < k then (res.1[k - 1]'(by rw [buildFCList_size]; omega)).size else 0) ≤
        2 * (∑ i : Fin k, (A ⟨i.val, by omega⟩).size) ∧
      res.2 ≤ 6 * (∑ i : Fin k, (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)).size) +
        (∑ i : Fin k, (A ⟨i.val, by omega⟩).size) + k ∧
      (∀ i : Fin k,
        IsSortedArray (levelVals (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)))) ∧
      (∀ (i : Fin k) (q : ℕ) (hq : q < (A ⟨i.val, by omega⟩).size),
        ∃ (t : ℕ) (ht : t < (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)).size),
          (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt))[t].val =
            (A ⟨i.val, by omega⟩)[q]) ∧
      (∀ (i : Fin k) (hi : 0 < i.val) (r : ℕ)
          (hr : r < (sampleEven (levelVals (res.1[i.val - 1]'(by
            rw [buildFCList_size]; omega)))).size),
        ∃ (t : ℕ) (ht : t < (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)).size),
          (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt))[t].val =
            (sampleEven (levelVals (res.1[i.val - 1]'(by rw [buildFCList_size]; omega))))[r]) ∧
      (∀ (i : Fin k) (t : ℕ)
          (ht : t < (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)).size),
        IsLowerBound (A ⟨i.val, by omega⟩)
          (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt))[t].val
          (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt))[t].ptrA) ∧
      (∀ (i : Fin k) (hi : 0 < i.val) (t : ℕ)
          (ht : t < (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt)).size),
        IsLowerBound (sampleEven (levelVals (res.1[i.val - 1]'(by rw [buildFCList_size]; omega))))
          (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt))[t].val
          (res.1[i.val]'(by rw [buildFCList_size]; exact i.isLt))[t].ptrPrev) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [buildFCList]
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hsz : (buildFCList A k hk').1.size = k := buildFCList_size A k hk'
    obtain ⟨hsum, hsteps, hsort, hmemA, hmemP, hptrA, hptrP⟩ := ih hk'
    set prev := (buildFCList A k hk').1
    set prevSteps := (buildFCList A k hk').2
    set prevVals := if h : 0 < prev.size then levelVals prev[prev.size - 1] else #[]
    have hprevSort : IsSortedArray prevVals := by
      dsimp only [prevVals]
      split_ifs with h0
      · have hidx : prev.size - 1 = k - 1 := by omega
        simpa only [hidx] using hsort ⟨k - 1, by omega⟩
      · intro _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    have hprevSize : prevVals.size =
        if h0 : 0 < k then (prev[k - 1]'(by omega)).size else 0 := by
      dsimp only [prevVals]
      split_ifs with h0 h1
      · simp [hsz]
      · omega
      · omega
      · rfl
    obtain ⟨hlSz, hlSteps, hlSort, hlMemA, hlMemP, hlPtrs⟩ :=
      buildLevel_spec (hA ⟨k, hk⟩) hprevSort
    set lvl := (buildLevel (A ⟨k, hk⟩) prevVals).1
    set lvlSteps := (buildLevel (A ⟨k, hk⟩) prevVals).2
    have hres1 : (buildFCList A (k + 1) hk).1 = prev.push lvl := rfl
    have hres2 : (buildFCList A (k + 1) hk).2 = prevSteps + lvlSteps := rfl
    have hgetLt : ∀ (i : ℕ) (hi : i < k),
        (prev.push lvl)[i]'(by rw [Array.size_push, hsz]; omega) = prev[i]'(by omega) :=
      fun i hi ↦ Array.getElem_push_lt (by omega)
    have hgetLast : (prev.push lvl)[k]'(by rw [Array.size_push, hsz]; omega) = lvl := by
      have : k = prev.size := hsz.symm
      simp [this]
    have hsumEq :
        (∑ i : Fin (k + 1), ((prev.push lvl)[i.val]'(by rw [Array.size_push, hsz]; omega)).size) =
          (∑ i : Fin k, (prev[i.val]'(by omega)).size) + lvl.size := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simp [hgetLt i.val i.isLt]
      · simp [hgetLast]
    have hsumAEq :
        (∑ i : Fin (k + 1), (A ⟨i.val, by omega⟩).size) =
          (∑ i : Fin k, (A ⟨i.val, by omega⟩).size) + (A ⟨k, hk⟩).size := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hsumPrev :
        (∑ i : Fin k, (prev[i.val]'(by omega)).size) + prevVals.size ≤
          2 * (∑ i : Fin k, (A ⟨i.val, by omega⟩).size) := by
      rw [hprevSize]
      exact hsum
    have hstepsPrev :
        prevSteps ≤ 6 * (∑ i : Fin k, (prev[i.val]'(by omega)).size) +
          (∑ i : Fin k, (A ⟨i.val, by omega⟩).size) + k := hsteps
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hres1, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, hgetLast, hsumEq, hsumAEq]
      have h2lvl : 2 * lvl.size ≤ 2 * (A ⟨k, hk⟩).size + prevVals.size := by omega
      omega
    · simp only [hres1, hres2, hsumEq, hsumAEq]
      have hpv : 2 * (prevVals.size / 2) ≤ prevVals.size := Nat.mul_div_le _ 2
      have hlvlLe : prevVals.size / 2 ≤ lvl.size := by omega
      have hstep'' : lvlSteps ≤ 6 * lvl.size + (A ⟨k, hk⟩).size + 1 := by omega
      omega
    · intro i
      simp only [hres1]
      by_cases hi : i.val < k
      · simp only [hgetLt i.val hi]
        exact hsort ⟨i.val, hi⟩
      · have hiEq : i.val = k := by omega
        simp only [hiEq, hgetLast]
        exact hlSort
    · intro i q hq
      simp only [hres1]
      by_cases hi : i.val < k
      · simp only [hgetLt i.val hi]
        exact hmemA ⟨i.val, hi⟩ q hq
      · have hiEq : i.val = k := by omega
        have hq' : q < (A ⟨k, hk⟩).size := by simpa [hiEq] using hq
        simp only [hiEq, hgetLast]
        exact hlMemA q hq'
    · intro i hi0 r hr
      simp only [hres1] at hr ⊢
      by_cases hi : i.val < k
      · simp only [hgetLt i.val hi, hgetLt (i.val - 1) (by omega)] at hr ⊢
        exact hmemP ⟨i.val, hi⟩ hi0 r hr
      · have hiEq : i.val = k := by omega
        have hk0 : 0 < k := by omega
        have hprevEq : prevVals = levelVals (prev[k - 1]'(by omega)) := by
          dsimp only [prevVals]
          simp only [hsz, hk0, ↓reduceDIte]
        simp only [hiEq, hgetLast, hgetLt (k - 1) (by omega), ← hprevEq] at hr ⊢
        exact hlMemP r hr
    · intro i t ht
      simp only [hres1] at ht ⊢
      by_cases hi : i.val < k
      · simp only [hgetLt i.val hi] at ht ⊢
        exact hptrA ⟨i.val, hi⟩ t ht
      · have hiEq : i.val = k := by omega
        simp only [hiEq, hgetLast] at ht ⊢
        exact (hlPtrs t ht).1
    · intro i hi0 t ht
      simp only [hres1] at ht ⊢
      by_cases hi : i.val < k
      · simp only [hgetLt i.val hi, hgetLt (i.val - 1) (by omega)] at ht ⊢
        exact hptrP ⟨i.val, hi⟩ hi0 t ht
      · have hiEq : i.val = k := by omega
        have hk0 : 0 < k := by omega
        have hprevEq : prevVals = levelVals (prev[k - 1]'(by omega)) := by
          dsimp only [prevVals]
          simp only [hsz, hk0, ↓reduceDIte]
        simp only [hiEq, hgetLast, hgetLt (k - 1) (by omega)] at ht ⊢
        rw [← hprevEq]
        exact (hlPtrs t ht).2

/-- `buildFC` produces a valid fractional cascading structure. -/
theorem buildFC_valid [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    (hA : ∀ i : Fin n, IsSortedArray (A i)) :
    FCValid A (buildFC A).1 := by
  have hsz := buildFCList_size A n le_rfl
  obtain ⟨_, _, hsort, hmemA, hmemP, hptrA, hptrP⟩ := buildFCList_spec A hA n le_rfl
  have hlvl : ∀ i : Fin n,
      (buildFC A).1.levels i = (buildFCList A n le_rfl).1[i.val]'(by omega) := fun i ↦ by
    simp [buildFC, hsz]
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hlvl i]; exact hsort i
  · intro i q hq; simp only [hlvl i]; exact hmemA i q hq
  · intro i hi r hr
    simp only [hlvl i, hlvl ⟨i.val - 1, by omega⟩] at hr ⊢
    exact hmemP i hi r hr
  · intro i t ht; simp only [hlvl i] at ht ⊢; exact hptrA i t ht
  · intro i hi t ht
    simp only [hlvl i, hlvl ⟨i.val - 1, by omega⟩] at ht ⊢
    exact hptrP i hi t ht

/-- Total number of cascaded entries is at most `2 * m` (`main.tex:113`). -/
theorem buildFC_totalEntries_le [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    (hA : ∀ i : Fin n, IsSortedArray (A i)) :
    (buildFC A).1.totalEntries ≤ 2 * cumulativeSize A := by
  have hsz := buildFCList_size A n le_rfl
  obtain ⟨hsum, _⟩ := buildFCList_spec A hA n le_rfl
  have hlvl : ∀ i : Fin n,
      ((buildFC A).1.levels i).size = ((buildFCList A n le_rfl).1[i.val]'(by omega)).size :=
    fun i ↦ by simp [buildFC, hsz]
  have hsumA : (∑ i : Fin n, (A ⟨i.val, by omega⟩).size) = ∑ i : Fin n, (A i).size := rfl
  rw [hsumA] at hsum
  unfold FractionalCascading.totalEntries cumulativeSize
  simp only [hlvl]
  omega

/-- Total word storage of the fractional cascading data structure is at most `6 * m + n`. -/
theorem buildFC_wordSize_le [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    (hA : ∀ i : Fin n, IsSortedArray (A i)) :
    (buildFC A).1.wordSize ≤ 6 * cumulativeSize A + n := by
  have hent := buildFC_totalEntries_le hA
  unfold FractionalCascading.totalEntries at hent
  unfold FractionalCascading.wordSize
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Every single level `F_i` has size at most `2 * m`. -/
theorem buildFC_level_size_le [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    (hA : ∀ i : Fin n, IsSortedArray (A i)) (i : Fin n) :
    ((buildFC A).1.levels i).size ≤ 2 * cumulativeSize A := by
  calc ((buildFC A).1.levels i).size
      ≤ (buildFC A).1.totalEntries :=
        Finset.single_le_sum (f := fun j : Fin n ↦ ((buildFC A).1.levels j).size)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ 2 * cumulativeSize A := buildFC_totalEntries_le hA

/-- Build time of `buildFC` is at most `13 * m + n` (`O(m + n)`, and `O(m)` whenever `n ≤ m`). -/
theorem buildFC_steps_le [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    (hA : ∀ i : Fin n, IsSortedArray (A i)) :
    (buildFC A).2 ≤ 13 * cumulativeSize A + n := by
  obtain ⟨hsum, hsteps, _⟩ := buildFCList_spec A hA n le_rfl
  have hsumA : (∑ i : Fin n, (A ⟨i.val, by omega⟩).size) = ∑ i : Fin n, (A i).size := rfl
  rw [hsumA] at hsum hsteps
  unfold buildFC cumulativeSize
  dsimp only
  omega

end FCDataStructure

/-! ### Cascading Query Algorithm and Lemma `lem:FC` -/

section FCQuery

variable {α : Type*}

/-- Cascade step from level `t` to level `t - 1`: given `idx` in `F_t`, reads `ptrA` for `A_t`,
reads `ptrPrev` into `F_{t-1}^{even}`, and refines to the exact index in `F_{t-1}` using at most
one comparison (`main.tex:117`). Returns `(ansA_t, nextIdx, stepCost)`. -/
def cascadeDown {n : ℕ} (fc : FractionalCascading α n) (p : α → Bool)
    (t : Fin n) (idx : ℕ) : ℕ × ℕ × ℕ :=
  let F := fc.levels t
  let ansA := if h : idx < F.size then F[idx].ptrA else fc.origSize t
  if ht : 0 < t.val then
    let r := if h : idx < F.size then F[idx].ptrPrev else (fc.levels ⟨t.val - 1, by omega⟩).size / 2
    let Fprev := fc.levels ⟨t.val - 1, by omega⟩
    let nextIdx :=
      if h2r : 2 * r < Fprev.size then
        if p Fprev[2 * r].val then min (2 * r + 1) Fprev.size else 2 * r
      else
        Fprev.size
    (ansA, nextIdx, 3)
  else
    (ansA, 0, 1)

/-- Loop cascading down `rem` steps from level `cur` down to `cur - rem`, accumulating answers
in reverse order (prepended so the final list has length `rem + 1` corresponding to
`cur - rem, ..., cur`), returning `(answers, steps)`. -/
def queryFCAux {n : ℕ} (fc : FractionalCascading α n) (p : α → Bool) :
    (rem cur : ℕ) → rem ≤ cur → cur < n → ℕ → List ℕ → ℕ → List ℕ × ℕ
  | 0, cur, _, hcur, idx, acc, steps =>
    let F := fc.levels ⟨cur, hcur⟩
    let ansA := if h : idx < F.size then F[idx].ptrA else fc.origSize ⟨cur, hcur⟩
    (ansA :: acc, steps + 1)
  | rem + 1, cur, hle, hcur, idx, acc, steps =>
    let (ansA, nextIdx, c) := cascadeDown fc p ⟨cur, hcur⟩ idx
    queryFCAux fc p rem (cur - 1) (by omega) (by omega) nextIdx (ansA :: acc) (steps + c)

/-- Query a downward-closed predicate `p` across the contiguous range of arrays
`A[i], A[i + 1], ..., A[i + k]` (requiring `i + k < n`), returning `(splitIndices, steps)`. -/
@[expose] def queryFC {n : ℕ} (fc : FractionalCascading α n) (p : α → Bool)
    (i k : ℕ) (hik : i + k < n) : List ℕ × ℕ :=
  let (idx0, bsSteps) := bisect (levelVals (fc.levels ⟨i + k, hik⟩)) p
  let (res, cascSteps) := queryFCAux fc p k (i + k) (by omega) hik idx0 [] 0
  (res, bsSteps + cascSteps)

/-- Core pointer-transfer lemma: if every element of sorted array `X` appears in sorted array `M`,
`p` is downward-closed on `α`, and `idx` is the split point of `p` in `M`, then the lower bound
of `M[idx]` in `X` (or `X.size` if `idx = M.size`) is the exact split point of `p` in `X`. -/
private lemma splitPoint_transfer [LinearOrder α] {M X : Array α} {p : α → Bool}
    (hp : ∀ a b : α, a ≤ b → p b = true → p a = true)
    (hM : IsSortedArray M)
    (hmem : ∀ q (hq : q < X.size), ∃ (k : ℕ) (hk : k < M.size), M[k] = X[q])
    {idx ptr : ℕ} (hidx : IsSplitPoint M p idx)
    (hptr : ∀ (h : idx < M.size), IsLowerBound X M[idx] ptr)
    (hptrEnd : ¬ idx < M.size → ptr = X.size) :
    IsSplitPoint X p ptr := by
  by_cases hlt : idx < M.size
  · have hlb := hptr hlt
    have hpFalse : p M[idx] = false := hidx.2.2 idx le_rfl hlt
    refine ⟨hlb.1, fun q hq hqX ↦ ?_, fun q hq hqX ↦ ?_⟩
    · have hltVal : X[q] < M[idx] := hlb.2.1 q hq hqX
      obtain ⟨k, hk, heq⟩ := hmem q hqX
      have hkLt : k < idx := by
        by_contra hge
        have hle : M[idx] ≤ M[k] := hM idx k hlt hk (Nat.le_of_not_lt hge)
        rw [heq] at hle
        exact not_lt_of_ge hle hltVal
      rw [← heq]
      exact hidx.2.1 k hkLt hk
    · have hgeVal : M[idx] ≤ X[q] := hlb.2.2 q hq hqX
      cases hval : p X[q]
      · rfl
      · exfalso
        have ht := hp M[idx] X[q] hgeVal hval
        rw [hpFalse] at ht
        exact Bool.noConfusion ht
  · have hEq : idx = M.size := Nat.le_antisymm hidx.1 (Nat.le_of_not_lt hlt)
    rw [hptrEnd hlt]
    refine ⟨le_rfl, fun q hq _ ↦ ?_, fun q hq hqX ↦ (Nat.not_lt_of_ge hq hqX).elim⟩
    obtain ⟨k, hk, heq⟩ := hmem q hq
    rw [← heq]
    exact hidx.2.1 k (hEq ▸ hk) hk

/-- One-comparison refinement from `sampleEven M` back to `M` (`main.tex:117`). -/
private lemma splitPoint_refine_even [LinearOrder α] {M : Array α} {p : α → Bool}
    (hp : ∀ a b : α, a ≤ b → p b = true → p a = true)
    (hM : IsSortedArray M) {r : ℕ}
    (hr : IsSplitPoint (sampleEven M) p r) :
    IsSplitPoint M p
      (if h2r : 2 * r < M.size then
        if p M[2 * r] then min (2 * r + 1) M.size else 2 * r
      else M.size) := by
  have hrLe : r ≤ M.size / 2 := by simpa [sampleEven_size] using hr.1
  have hleft : ∀ j, j < 2 * r → ∀ (hj : j < M.size), p M[j] = true := by
    intro j hj hjM
    have hj2 : j / 2 < r := by omega
    have hj2sz : j / 2 < (sampleEven M).size := by rw [sampleEven_size]; omega
    have hpt := hr.2.1 (j / 2) hj2 hj2sz
    rw [sampleEven_getElem] at hpt
    exact hp M[j] M[2 * (j / 2) + 1] (hM j (2 * (j / 2) + 1) hjM _ (by omega)) hpt
  by_cases h2r : 2 * r < M.size
  · simp only [h2r, ↓reduceDIte]
    cases hp2r : p M[2 * r]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, hleft, fun j hj hjM ↦ ?_⟩
      cases hv : p M[j]
      · rfl
      · exfalso
        have := hp M[2 * r] M[j] (hM (2 * r) j h2r hjM hj) hv
        rw [hp2r] at this
        exact Bool.noConfusion this
    · simp only [↓reduceIte]
      by_cases h2r1 : 2 * r + 1 < M.size
      · have hmin : min (2 * r + 1) M.size = 2 * r + 1 := Nat.min_eq_left (by omega)
        rw [hmin]
        have hrSz : r < (sampleEven M).size := by rw [sampleEven_size]; omega
        have hpFalse : p M[2 * r + 1] = false := by
          have := hr.2.2 r le_rfl hrSz
          rwa [sampleEven_getElem] at this
        refine ⟨by omega, fun j hj hjM ↦ ?_, fun j hj hjM ↦ ?_⟩
        · by_cases hjEq : j = 2 * r
          · subst hjEq; exact hp2r
          · exact hleft j (by omega) hjM
        · cases hv : p M[j]
          · rfl
          · exfalso
            have := hp M[2 * r + 1] M[j] (hM (2 * r + 1) j h2r1 hjM hj) hv
            rw [hpFalse] at this
            exact Bool.noConfusion this
      · have hEq : 2 * r + 1 = M.size := by omega
        have hmin : min (2 * r + 1) M.size = M.size := by omega
        rw [hmin]
        refine ⟨le_rfl, fun j hj hjM ↦ ?_, fun j hj hjM ↦ (Nat.not_lt_of_ge hj hjM).elim⟩
        by_cases hjEq : j = 2 * r
        · subst hjEq; exact hp2r
        · exact hleft j (by omega) hjM
  · simp only [h2r, ↓reduceDIte]
    have hEq : 2 * r = M.size := by omega
    exact ⟨le_rfl, fun j hj hjM ↦ hleft j (by omega) hjM,
      fun j hj hjM ↦ (Nat.not_lt_of_ge hj hjM).elim⟩

private lemma queryFCAux_spec [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    {fc : FractionalCascading α n} (hfc : FCValid A fc)
    {p : α → Bool} (hp : ∀ a b : α, a ≤ b → p b = true → p a = true) :
    ∀ rem cur (hle : rem ≤ cur) (hcur : cur < n) (idx : ℕ) (acc : List ℕ) (steps : ℕ),
      IsSplitPoint (levelVals (fc.levels ⟨cur, hcur⟩)) p idx →
      let res := queryFCAux fc p rem cur hle hcur idx acc steps
      res.1.length = rem + 1 + acc.length ∧
      res.2 ≤ steps + 3 * rem + 1 ∧
      (∀ j (hj : j ≤ rem) (hjl : j < res.1.length),
        IsSplitPoint (A ⟨cur - rem + j, by omega⟩) p res.1[j]) := by
  intro rem
  induction rem with
  | zero =>
    intro cur hle hcur idx acc steps hidx
    simp only [queryFCAux, List.length_cons]
    have hA : IsSplitPoint (A ⟨cur, hcur⟩) p
        (if h : idx < (fc.levels ⟨cur, hcur⟩).size then (fc.levels ⟨cur, hcur⟩)[idx].ptrA
         else fc.origSize ⟨cur, hcur⟩) := by
      apply splitPoint_transfer hp (hfc.level_sorted ⟨cur, hcur⟩)
      · intro q hq
        obtain ⟨k, hk, heq⟩ := hfc.mem_A ⟨cur, hcur⟩ q hq
        exact ⟨k, by simpa using hk, by rw [levelVals_getElem]; exact heq⟩
      · exact hidx
      · intro hlt
        have hlt' : idx < (fc.levels ⟨cur, hcur⟩).size := by simpa using hlt
        simp only [hlt', ↓reduceDIte, levelVals_getElem]
        exact hfc.ptrA_spec ⟨cur, hcur⟩ idx hlt'
      · intro hnlt
        have hnlt' : ¬ idx < (fc.levels ⟨cur, hcur⟩).size := by simpa using hnlt
        simp only [hnlt', ↓reduceDIte]
        exact hfc.origSize_eq ⟨cur, hcur⟩
    refine ⟨by omega, by omega, fun j hj hjl ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hA
  | succ rem ih =>
    intro cur hle hcur idx acc steps hidx
    have hcurPos : 0 < cur := by omega
    set F := fc.levels ⟨cur, hcur⟩
    set Fprev := fc.levels ⟨cur - 1, by omega⟩
    set ansA := if h : idx < F.size then F[idx].ptrA else fc.origSize ⟨cur, hcur⟩
    set r := if h : idx < F.size then F[idx].ptrPrev else Fprev.size / 2
    set nextIdx :=
      if h2r : 2 * r < Fprev.size then
        if p Fprev[2 * r].val then min (2 * r + 1) Fprev.size else 2 * r
      else
        Fprev.size
    have hcd : cascadeDown fc p ⟨cur, hcur⟩ idx = (ansA, nextIdx, 3) := by
      simp [cascadeDown, hcurPos, F, Fprev, ansA, r, nextIdx]
    have hAcur : IsSplitPoint (A ⟨cur, hcur⟩) p ansA := by
      apply splitPoint_transfer hp (hfc.level_sorted ⟨cur, hcur⟩)
      · intro q hq
        obtain ⟨k, hk, heq⟩ := hfc.mem_A ⟨cur, hcur⟩ q hq
        exact ⟨k, by simpa using hk, by rw [levelVals_getElem]; exact heq⟩
      · exact hidx
      · intro hlt
        have hlt' : idx < F.size := by simpa using hlt
        simp only [ansA, hlt', ↓reduceDIte, levelVals_getElem]
        exact hfc.ptrA_spec ⟨cur, hcur⟩ idx hlt'
      · intro hnlt
        have hnlt' : ¬ idx < F.size := by simpa using hnlt
        simp only [ansA, hnlt', ↓reduceDIte]
        exact hfc.origSize_eq ⟨cur, hcur⟩
    have hrSplit : IsSplitPoint (sampleEven (levelVals Fprev)) p r := by
      apply splitPoint_transfer hp (hfc.level_sorted ⟨cur, hcur⟩)
      · intro q hq
        obtain ⟨k, hk, heq⟩ := hfc.mem_prev ⟨cur, hcur⟩ hcurPos q hq
        exact ⟨k, by simpa using hk, by rw [levelVals_getElem]; exact heq⟩
      · exact hidx
      · intro hlt
        have hlt' : idx < F.size := by simpa using hlt
        simp only [r, hlt', ↓reduceDIte, levelVals_getElem]
        exact hfc.ptrPrev_spec ⟨cur, hcur⟩ hcurPos idx hlt'
      · intro hnlt
        have hnlt' : ¬ idx < F.size := by simpa using hnlt
        simp only [r, hnlt', ↓reduceDIte, sampleEven_size, levelVals_size]
    have hnextSplit : IsSplitPoint (levelVals Fprev) p nextIdx := by
      have h := splitPoint_refine_even hp (hfc.level_sorted ⟨cur - 1, by omega⟩) hrSplit
      simpa only [nextIdx, levelVals_size, levelVals_getElem] using h
    have hrec := ih (cur - 1) (by omega) (by omega) nextIdx (ansA :: acc) (steps + 3) hnextSplit
    have hTail : ∀ rem' cur' (hle' : rem' ≤ cur') (hcur' : cur' < n) idx' acc' steps',
        (queryFCAux fc p rem' cur' hle' hcur' idx' acc' steps').1.drop (rem' + 1) = acc' := by
      intro rem'
      induction rem' with
      | zero =>
        intro _ _ _ _ _ _
        simp [queryFCAux]
      | succ r' ihr' =>
        intro c' hle' hcur' idx' acc' steps'
        rw [queryFCAux]
        have h1 := ihr' (c' - 1) (by omega) (by omega)
          (cascadeDown fc p ⟨c', hcur'⟩ idx').2.1
          ((cascadeDown fc p ⟨c', hcur'⟩ idx').1 :: acc')
          (steps' + (cascadeDown fc p ⟨c', hcur'⟩ idx').2.2)
        have h2 : (r' + 1 + 1) = (r' + 1) + 1 := rfl
        rw [h2, ← List.drop_drop, h1]
        rfl
    rw [queryFCAux, hcd]
    dsimp only
    refine ⟨by have := hrec.1; simp only [List.length_cons] at this; omega,
      by have := hrec.2.1; omega, fun j hj hjl ↦ ?_⟩
    by_cases hjlt : j ≤ rem
    · have hstep := hrec.2.2 j hjlt hjl
      have hIdxEq : cur - 1 - rem + j = cur - (rem + 1) + j := by omega
      have hFinEq : (⟨cur - 1 - rem + j, by omega⟩ : Fin n) = ⟨cur - (rem + 1) + j, by omega⟩ :=
        Fin.ext hIdxEq
      simpa only [hFinEq] using hstep
    · have hjEq : j = rem + 1 := by omega
      subst hjEq
      have hIdxEq : cur - (rem + 1) + (rem + 1) = cur := by omega
      have hFinEq : (⟨cur - (rem + 1) + (rem + 1), by omega⟩ : Fin n) = ⟨cur, hcur⟩ :=
        Fin.ext hIdxEq
      rw [hFinEq]
      have hdrop := hTail rem (cur - 1) (by omega) (by omega) nextIdx (ansA :: acc) (steps + 3)
      have hget : (queryFCAux fc p rem (cur - 1) (by omega) (by omega) nextIdx
          (ansA :: acc) (steps + 3)).1[rem + 1]'hjl = ansA := by
        have h0 : ((queryFCAux fc p rem (cur - 1) (by omega) (by omega) nextIdx
            (ansA :: acc) (steps + 3)).1.drop (rem + 1))[0]'(by rw [hdrop]; simp) = ansA := by
          simp [hdrop]
        simpa using h0
      rw [hget]
      exact hAcur

/-- Exactness of `queryFC` for any downward-closed predicate `p`. -/
theorem queryFC_spec [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    {fc : FractionalCascading α n} (hfc : FCValid A fc)
    {p : α → Bool} (hp : ∀ a b : α, a ≤ b → p b = true → p a = true)
    (i k : ℕ) (hik : i + k < n) :
    (queryFC fc p i k hik).1.length = k + 1 ∧
    ∀ j (hj : j ≤ k) (hjl : j < (queryFC fc p i k hik).1.length),
      IsSplitPoint (A ⟨i + j, by omega⟩) p (queryFC fc p i k hik).1[j] := by
  have hdc : IsDownwardClosed (levelVals (fc.levels ⟨i + k, hik⟩)) p :=
    fun a b ha hb hab ht ↦ hp _ _ (hfc.level_sorted ⟨i + k, hik⟩ a b ha hb hab) ht
  have hbs := bisect_spec hdc
  have haux := queryFCAux_spec hfc hp k (i + k) (by omega) hik
    (bisect (levelVals (fc.levels ⟨i + k, hik⟩)) p).1 [] 0 hbs
  refine ⟨by simpa [queryFC] using haux.1, fun j hj hjl ↦ ?_⟩
  have hstep := haux.2.2 j hj hjl
  have hEq : (⟨i + k - k + j, by omega⟩ : Fin n) = ⟨i + j, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [← hEq]
  exact hstep

/-- Step-count bound for `queryFC`: at most `Nat.log 2 (2 * m) + 3 * k + 2` steps
(`O(k + log m)`). -/
theorem queryFC_steps_le [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    (hA : ∀ i : Fin n, IsSortedArray (A i))
    (p : α → Bool) (hp : ∀ a b : α, a ≤ b → p b = true → p a = true)
    (i k : ℕ) (hik : i + k < n) :
    (queryFC (buildFC A).1 p i k hik).2 ≤
      Nat.log 2 (2 * cumulativeSize A) + 3 * k + 2 := by
  have hfc := buildFC_valid hA
  have hdc : IsDownwardClosed (levelVals ((buildFC A).1.levels ⟨i + k, hik⟩)) p :=
    fun a b ha hb hab ht ↦ hp _ _ (hfc.level_sorted ⟨i + k, hik⟩ a b ha hb hab) ht
  have haux := (queryFCAux_spec hfc hp k (i + k) (by omega) hik
    (bisect (levelVals ((buildFC A).1.levels ⟨i + k, hik⟩)) p).1 [] 0 (bisect_spec hdc)).2.1
  have hbs := bisect_steps_le (levelVals ((buildFC A).1.levels ⟨i + k, hik⟩)) p
  have hsz : (levelVals ((buildFC A).1.levels ⟨i + k, hik⟩)).size ≤ 2 * cumulativeSize A := by
    rw [levelVals_size]
    exact buildFC_level_size_le hA ⟨i + k, hik⟩
  have hlog : Nat.log 2 (levelVals ((buildFC A).1.levels ⟨i + k, hik⟩)).size ≤
      Nat.log 2 (2 * cumulativeSize A) := Nat.log_mono_right hsz
  unfold queryFC
  dsimp only
  omega

/-- Lower-bound query across `A[i], ..., A[i + k]` via fractional cascading. -/
@[expose] def queryFCLower [LinearOrder α] {n : ℕ} (fc : FractionalCascading α n)
    (x : α) (i k : ℕ) (hik : i + k < n) : List ℕ × ℕ :=
  queryFC fc (fun a ↦ decide (a < x)) i k hik

/-- Upper-bound query across `A[i], ..., A[i + k]` via fractional cascading. -/
@[expose] def queryFCUpper [LinearOrder α] {n : ℕ} (fc : FractionalCascading α n)
    (x : α) (i k : ℕ) (hik : i + k < n) : List ℕ × ℕ :=
  queryFC fc (fun a ↦ decide (a ≤ x)) i k hik

/-- Exact lower-bound correctness across `A[i], ..., A[i + k]`. -/
theorem queryFCLower_spec [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    {fc : FractionalCascading α n} (hfc : FCValid A fc)
    (x : α) (i k : ℕ) (hik : i + k < n) :
    (queryFCLower fc x i k hik).1.length = k + 1 ∧
    ∀ j (hj : j ≤ k) (hjl : j < (queryFCLower fc x i k hik).1.length),
      IsLowerBound (A ⟨i + j, by omega⟩) x (queryFCLower fc x i k hik).1[j] := by
  have hp : ∀ a b : α, a ≤ b → decide (b < x) = true → decide (a < x) = true := by
    intro a b hab hbx
    simp only [decide_eq_true_eq] at hbx ⊢
    exact lt_of_le_of_lt hab hbx
  have hq := queryFC_spec hfc hp i k hik
  refine ⟨hq.1, fun j hj hjl ↦ isLowerBound_iff_isSplitPoint.mpr (hq.2 j hj hjl)⟩

/-- Exact upper-bound correctness across `A[i], ..., A[i + k]`. -/
theorem queryFCUpper_spec [LinearOrder α] {n : ℕ} {A : Fin n → Array α}
    {fc : FractionalCascading α n} (hfc : FCValid A fc)
    (x : α) (i k : ℕ) (hik : i + k < n) :
    (queryFCUpper fc x i k hik).1.length = k + 1 ∧
    ∀ j (hj : j ≤ k) (hjl : j < (queryFCUpper fc x i k hik).1.length),
      IsUpperBound (A ⟨i + j, by omega⟩) x (queryFCUpper fc x i k hik).1[j] := by
  have hp : ∀ a b : α, a ≤ b → decide (b ≤ x) = true → decide (a ≤ x) = true := by
    intro a b hab hbx
    simp only [decide_eq_true_eq] at hbx ⊢
    exact le_trans hab hbx
  have hq := queryFC_spec hfc hp i k hik
  refine ⟨hq.1, fun j hj hjl ↦ isUpperBound_iff_isSplitPoint.mpr (hq.2 j hj hjl)⟩

/-- **Lemma `lem:FC`** (`main.tex:105-108`): Given `n` sorted arrays `A : Fin n → Array α` of
cumulative size `m = ∑ i, |A_i|`, `buildFC A` builds a fractional cascading data structure with
at most `2 * m` stored entries (`≤ 6 * m + n` words) in at most `13 * m + n` steps, supporting
simultaneous lower-bound (successor `≥ x`) and upper-bound (predecessor `≤ x`) searches across
`A[i], ..., A[i + k]` in at most `Nat.log 2 (2 * m) + 3 * k + 2` steps (`O(k + log m)`). -/
theorem fractional_cascading_lemma [LinearOrder α] {n : ℕ} (A : Fin n → Array α)
    (hA : ∀ i : Fin n, IsSortedArray (A i)) :
    let (fc, buildSteps) := buildFC A
    fc.totalEntries ≤ 2 * cumulativeSize A ∧
    fc.wordSize ≤ 6 * cumulativeSize A + n ∧
    buildSteps ≤ 13 * cumulativeSize A + n ∧
    (∀ (x : α) (i k : ℕ) (hik : i + k < n),
      let (lbs, lbSteps) := queryFCLower fc x i k hik
      let (ubs, ubSteps) := queryFCUpper fc x i k hik
      lbs.length = k + 1 ∧
      ubs.length = k + 1 ∧
      lbSteps ≤ Nat.log 2 (2 * cumulativeSize A) + 3 * k + 2 ∧
      ubSteps ≤ Nat.log 2 (2 * cumulativeSize A) + 3 * k + 2 ∧
      (∀ j (hj : j ≤ k) (hjl : j < lbs.length),
        IsLowerBound (A ⟨i + j, by omega⟩) x lbs[j]) ∧
      (∀ j (hj : j ≤ k) (hju : j < ubs.length),
        IsUpperBound (A ⟨i + j, by omega⟩) x ubs[j])) := by
  have hfc := buildFC_valid hA
  refine ⟨buildFC_totalEntries_le hA, buildFC_wordSize_le hA, buildFC_steps_le hA, ?_⟩
  intro x i k hik
  have hlb := queryFCLower_spec hfc x i k hik
  have hub := queryFCUpper_spec hfc x i k hik
  have hltp : ∀ a b : α, a ≤ b → decide (b < x) = true → decide (a < x) = true := by
    intro a b hab hbx
    simp only [decide_eq_true_eq] at hbx ⊢
    exact lt_of_le_of_lt hab hbx
  have hlep : ∀ a b : α, a ≤ b → decide (b ≤ x) = true → decide (a ≤ x) = true := by
    intro a b hab hbx
    simp only [decide_eq_true_eq] at hbx ⊢
    exact le_trans hab hbx
  exact ⟨hlb.1, hub.1,
    queryFC_steps_le hA _ hltp i k hik,
    queryFC_steps_le hA _ hlep i k hik,
    hlb.2, hub.2⟩

end FCQuery

end Papers.arxiv_1810_01726
