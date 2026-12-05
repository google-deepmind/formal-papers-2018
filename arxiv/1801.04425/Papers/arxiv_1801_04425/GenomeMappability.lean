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

public import Papers.arxiv_1801_04425.PLCPEditAlgorithm
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Genome Mappability Data Structure (`thm:gmDS`)

This module formalizes Section 4 (`main.tex:441-454`):

- `mappabilityHamming_eq_zero_iff_plcpHamming_lt` and `mappabilityEdit_eq_zero_iff_plcpEdit_lt`:
  exact equivalence characterizing `k`-mappability `0` in terms of `PLCP_k[i] < m`.
- `uniqueSubstringsHamming_eq_card_plcp` and `uniqueSubstringsEdit_eq_card_plcp`:
  exact interval-counting formula for the number of length-`m` substrings with `k`-mappability `0`.
- `GenomeMappabilityDS` and `buildGenomeMappabilityDS`: concrete `O(n)`-time, `O(n)`-space
  three-pass construction (difference arrays, prefix sums, monotone prefix-max answer table)
  answering online genome mappability queries `μ` in `O(1)` time (`buildGenomeMappabilityDS_spec`).
- `theorem_gmDS_hamming` and `theorem_gmDS_edit`: Theorem `thm:gmDS` (`main.tex:449-451`) under
  both Hamming and Levenshtein edit distance.
- `theorem_gmDS_edit_combined`: combined edit-distance corollary (`main.tex:453`) pairing
  `theorem_plcp_new_edit` with `theorem_gmDS_edit`.
- `gmQueryCode` / `gmQueryCode_exec`: verified `Cslib.WordRAM.Code .standard 4` answering online
  genome mappability queries in `≤ 4` WordRAM steps (`≤ 5` steps for `gmQueryCode.program 3`).
-/

public section

namespace Papers.arxiv_1801_04425

section MappabilityBridge

variable {α : Type*} [DecidableEq α]

/-- Exact characterization of Hamming `k`-mappability `0` (`main.tex:445-451`): for `1 ≤ m` and
`i + m ≤ |x|`, `mappabilityHamming k x m i = 0 ↔ plcpHamming k x i < m`. -/
theorem mappabilityHamming_eq_zero_iff_plcpHamming_lt {k m i : ℕ} {x : List α}
    (hm : 1 ≤ m) (him : i + m ≤ x.length) :
    mappabilityHamming k x m i = 0 ↔ plcpHamming k x i < m := by
  rw [mappabilityHamming_eq_zero_iff, plcpHamming_lt_iff hm]
  constructor
  · intro hall j hj hne
    by_contra hgt
    have hm_le : m ≤ lcpHamming k (x.drop i) (x.drop j) := by omega
    have hspec := le_lcpHamming_iff.mp hm_le
    have hj_rng : j < x.length + 1 - m := by
      have : m ≤ x.length - j := by simpa [List.length_drop] using hspec.2.1
      omega
    have := hall j hj_rng hne
    omega
  · intro hlt j hj hne
    by_contra hle
    have hm_lcp : m ≤ lcpHamming k (x.drop i) (x.drop j) := by
      rw [le_lcpHamming_iff]
      exact ⟨by simp; omega, by simp; omega, by omega⟩
    have := hlt j (by omega) hne
    omega

/-- Exact characterization of Edit `k`-mappability `0` (`main.tex:445-451`): for `1 ≤ m` and
`i + m ≤ |x|`, `mappabilityEdit k x m i = 0 ↔ plcpEdit k x i < m`. -/
theorem mappabilityEdit_eq_zero_iff_plcpEdit_lt {k m i : ℕ} {x : List α}
    (hm : 1 ≤ m) (him : i + m ≤ x.length) :
    mappabilityEdit k x m i = 0 ↔ plcpEdit k x i < m := by
  rw [mappabilityEdit_eq_zero_iff, plcpEdit_lt_iff hm]
  constructor
  · intro hall j hj hne
    by_contra hgt
    have hm_le : m ≤ lcpEdit k (x.drop i) (x.drop j) := by omega
    have hspec := le_lcpEdit_iff.mp hm_le
    have hmatch : hasEditPrefixMatch k (x.drop i) (x.drop j) m = true :=
      (hasEditPrefixMatch_eq_true_iff k (x.drop i) (x.drop j) m).mpr hspec.2
    exact hall j hj hne hmatch
  · intro hlt j hj hne hmatch
    have hm_lcp : m ≤ lcpEdit k (x.drop i) (x.drop j) := by
      rw [le_lcpEdit_iff]
      exact ⟨by simp; omega, (hasEditPrefixMatch_eq_true_iff k (x.drop i) (x.drop j) m).mp hmatch⟩
    have := hlt j hj hne
    omega

/-- Interval-counting formula for `uniqueSubstringsHamming` in terms of `plcpHamming`. -/
theorem uniqueSubstringsHamming_eq_card_plcp {k m : ℕ} {x : List α}
    (hm1 : 1 ≤ m) (hmn : m ≤ x.length) :
    uniqueSubstringsHamming k x m =
      ((Finset.range x.length).filter fun i =>
        plcpHamming k x i + 1 ≤ m ∧ m ≤ x.length - i).card := by
  rw [uniqueSubstringsHamming_eq_card_of_bounds hm1 hmn]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hmap⟩
    have him : i + m ≤ x.length := by omega
    have hlt := (mappabilityHamming_eq_zero_iff_plcpHamming_lt hm1 him).mp hmap
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hi, h1, h2⟩
    have him : i + m ≤ x.length := by omega
    exact ⟨by omega, (mappabilityHamming_eq_zero_iff_plcpHamming_lt hm1 him).mpr (by omega)⟩

/-- Interval-counting formula for `uniqueSubstringsEdit` in terms of `plcpEdit`. -/
theorem uniqueSubstringsEdit_eq_card_plcp {k m : ℕ} {x : List α}
    (hm1 : 1 ≤ m) (hmn : m ≤ x.length) :
    uniqueSubstringsEdit k x m =
      ((Finset.range x.length).filter fun i =>
        plcpEdit k x i + 1 ≤ m ∧ m ≤ x.length - i).card := by
  rw [uniqueSubstringsEdit_eq_card_of_bounds hm1 hmn]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hmap⟩
    have him : i + m ≤ x.length := by omega
    have hlt := (mappabilityEdit_eq_zero_iff_plcpEdit_lt hm1 him).mp hmap
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hi, h1, h2⟩
    have him : i + m ≤ x.length := by omega
    exact ⟨by omega, (mappabilityEdit_eq_zero_iff_plcpEdit_lt hm1 him).mpr (by omega)⟩

end MappabilityBridge

section LinearTimeDS

/-- `O(n)`-sized Genome Mappability Data Structure (`main.tex:449-451`) answering online queries
`μ` in `O(1)` time (1 array lookup). -/
structure GenomeMappabilityDS where
  /-- Length of the underlying text `x`. -/
  n : ℕ
  /-- Answer table of length `n + 1`: `ans[μ]` is the minimal `m ∈ {1, ..., n}` with at least `μ`
  length-`m` substrings of `k`-mappability `0` (`0` if none). -/
  ans : Array ℕ
  /-- Exact RAM step count of the `O(n)` build from `PLCP_k`. -/
  buildSteps : ℕ
  /-- Total working & stored word space (`O(n)`). -/
  wordSpace : ℕ

/-- Online `O(1)` query on `GenomeMappabilityDS`: returns `(answer, steps = 1)`. -/
@[expose] def GenomeMappabilityDS.query (ds : GenomeMappabilityDS) (μ : ℕ) : ℕ × ℕ :=
  (if h : μ < ds.ans.size then ds.ans[μ]'h else 0, 1)

/-- Increment entry `idx` of `arr` by `1` if in bounds. -/
private def incAt (arr : Array ℕ) (idx : ℕ) : Array ℕ :=
  if h : idx < arr.size then arr.set idx (arr[idx]'h + 1) h else arr

private theorem incAt_size (arr : Array ℕ) (idx : ℕ) : (incAt arr idx).size = arr.size := by
  unfold incAt; split_ifs <;> simp

private theorem incAt_getElem (arr : Array ℕ) (idx j : ℕ) (hj : j < arr.size) :
    (incAt arr idx)[j]'(by rw [incAt_size]; exact hj) =
      arr[j]'hj + if idx = j then 1 else 0 := by
  unfold incAt
  by_cases hidx : idx < arr.size
  · simp only [hidx, ↓reduceDIte]
    by_cases heq : idx = j
    · subst heq; simp
    · simp only [heq, ↓reduceIte, Nat.add_zero]
      exact Array.getElem_set_ne hidx hj heq
  · have hne : idx ≠ j := by omega
    simp [hidx, hne]

/-- Pass 1: build nonnegative difference arrays `(addArr, subArr)` of size `n + 2` from `plcp`
in one linear scan (`O(n)` steps). -/
def gmDiffArrays (plcp : List ℕ) : Array ℕ × Array ℕ :=
  let n := plcp.length
  (List.range n).foldl
    (fun st i =>
      let L := plcp.getD i 0 + 1
      let R := n - i + 1
      if L < R then (incAt st.1 L, incAt st.2 R) else st)
    (Array.replicate (n + 2) 0, Array.replicate (n + 2) 0)

/-- Pass 2: sweep `m = 1..n` to compute `countArr[m]` from the difference arrays in `O(n)` steps. -/
def gmCountArray (n : ℕ) (addArr subArr : Array ℕ) : Array ℕ :=
  ((List.range n).foldl
    (fun (st : Array ℕ × ℕ) idx =>
      let m := idx + 1
      let cur := st.2 + addArr.getD m 0 - subArr.getD m 0
      let arr := if hm : m < st.1.size then st.1.set m cur hm else st.1
      (arr, cur))
    (Array.replicate (n + 1) 0, 0)).1

/-- Fill `ans[μ] := m` for `μ = pos .. pos + fuel - 1`, returning `(updatedAns, writes)`. -/
def gmFillRange (ans : Array ℕ) (m : ℕ) : ℕ → ℕ → Array ℕ × ℕ
  | _, 0 => (ans, 0)
  | pos, fuel + 1 =>
    let ans' := if h : pos < ans.size then ans.set pos m h else ans
    let res := gmFillRange ans' m (pos + 1) fuel
    (res.1, res.2 + 1)

/-- Pass 3: sweep `m = 1..n` maintaining running maximum `prevMax` to populate `ans[0..n]`
in `O(n)` total writes. -/
def gmAnswerTable (n : ℕ) (countArr : Array ℕ) : Array ℕ × ℕ :=
  let init0 := Array.replicate (n + 1) 0
  let init := if h0 : 1 ≤ n then init0.set 0 1 (by simp [init0]) else init0
  let res := (List.range n).foldl
    (fun (st : Array ℕ × ℕ × ℕ) idx =>
      let m := idx + 1
      let c := min (countArr.getD m 0) n
      if st.2.1 < c then
        let filled := gmFillRange st.1 m (st.2.1 + 1) (c - st.2.1)
        (filled.1, c, st.2.2 + filled.2 + 2)
      else
        (st.1, st.2.1, st.2.2 + 2))
    (init, 0, 1)
  (res.1, res.2.2)

/-- Complete `O(n)`-time, `O(n)`-space builder for `GenomeMappabilityDS` from `PLCP_k`
(`thm:gmDS`, `main.tex:449-451`). -/
def buildGenomeMappabilityDS (plcp : List ℕ) : GenomeMappabilityDS :=
  let n := plcp.length
  let diffs := gmDiffArrays plcp
  let counts := gmCountArray n diffs.1 diffs.2
  let ansRes := gmAnswerTable n counts
  let buildSteps := (4 * n + 2) + (3 * n + 1) + ansRes.2
  let wordSpace := 2 * (n + 2) + (n + 1) + (n + 1)
  ⟨n, ansRes.1, buildSteps, wordSpace⟩

/-- Idealized interval-count function defined directly from a `PLCP_k` list. -/
@[expose] def plcpUniqueCount (plcp : List ℕ) (m : ℕ) : ℕ :=
  let n := plcp.length
  if 1 ≤ m ∧ m ≤ n then
    ((Finset.range n).filter fun i => plcp.getD i 0 + 1 ≤ m ∧ m ≤ n - i).card
  else 0

private theorem gmDiffArrays_spec (plcp : List ℕ) :
    let n := plcp.length
    let d := gmDiffArrays plcp
    ∃ (h1 : d.1.size = n + 2) (h2 : d.2.size = n + 2),
      (∀ t (ht : t < n + 2),
        d.1[t]'(h1 ▸ ht) =
          ((Finset.range n).filter fun i =>
            plcp.getD i 0 + 1 < n - i + 1 ∧ plcp.getD i 0 + 1 = t).card) ∧
      (∀ t (ht : t < n + 2),
        d.2[t]'(h2 ▸ ht) =
          ((Finset.range n).filter fun i =>
            plcp.getD i 0 + 1 < n - i + 1 ∧ n - i + 1 = t).card) := by
  dsimp only [gmDiffArrays]
  set n := plcp.length
  let step : Array ℕ × Array ℕ → ℕ → Array ℕ × Array ℕ := fun st i =>
    let L := plcp.getD i 0 + 1
    let R := n - i + 1
    if L < R then (incAt st.1 L, incAt st.2 R) else st
  have hinv : ∀ k,
      let out := (List.range k).foldl step (Array.replicate (n + 2) 0, Array.replicate (n + 2) 0)
      ∃ (h1 : out.1.size = n + 2) (h2 : out.2.size = n + 2),
        (∀ t (ht : t < n + 2),
          out.1[t]'(h1 ▸ ht) =
            ((Finset.range k).filter fun i =>
              plcp.getD i 0 + 1 < n - i + 1 ∧ plcp.getD i 0 + 1 = t).card) ∧
        (∀ t (ht : t < n + 2),
          out.2[t]'(h2 ▸ ht) =
            ((Finset.range k).filter fun i =>
              plcp.getD i 0 + 1 < n - i + 1 ∧ n - i + 1 = t).card) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, by simp, fun t ht => by simp, fun t ht => by simp⟩
    | succ k ih =>
      obtain ⟨h1, h2, hadd, hsub⟩ := ih
      set prev := (List.range k).foldl step (Array.replicate (n + 2) 0, Array.replicate (n + 2) 0)
      have hfold : (List.range (k + 1)).foldl step
          (Array.replicate (n + 2) 0, Array.replicate (n + 2) 0) = step prev k := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      dsimp only [step]
      split_ifs with hlt
      · refine ⟨by rw [incAt_size, h1], by rw [incAt_size, h2], ?_, ?_⟩
        · intro t ht
          rw [incAt_getElem prev.1 _ t (h1 ▸ ht), hadd t ht, Finset.range_add_one,
            Finset.filter_insert]
          by_cases hteq : t = plcp.getD k 0 + 1
          · simp only [hlt, hteq, ↓reduceIte, and_self]
            rw [Finset.card_insert_of_notMem (by simp)]
          · have hne : plcp.getD k 0 + 1 ≠ t := Ne.symm hteq
            simp only [hne, ↓reduceIte, and_false, Nat.add_zero]
        · intro t ht
          rw [incAt_getElem prev.2 _ t (h2 ▸ ht), hsub t ht, Finset.range_add_one,
            Finset.filter_insert]
          by_cases hteq : t = n - k + 1
          · simp only [hlt, hteq, ↓reduceIte, and_self]
            rw [Finset.card_insert_of_notMem (by simp)]
          · have hne : n - k + 1 ≠ t := Ne.symm hteq
            simp only [hne, ↓reduceIte, and_false, Nat.add_zero]
      · refine ⟨h1, h2, ?_, ?_⟩
        · intro t ht
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnot : ¬ (plcp.getD k 0 + 1 < n - k + 1 ∧ plcp.getD k 0 + 1 = t) :=
            fun h => hlt h.1
          simp only [hnot, ↓reduceIte]
          exact hadd t ht
        · intro t ht
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnot : ¬ (plcp.getD k 0 + 1 < n - k + 1 ∧ n - k + 1 = t) :=
            fun h => hlt h.1
          simp only [hnot, ↓reduceIte]
          exact hsub t ht
  exact hinv n

private theorem gmCountArray_spec (plcp : List ℕ) :
    let n := plcp.length
    let d := gmDiffArrays plcp
    let c := gmCountArray n d.1 d.2
    ∃ hc : c.size = n + 1,
      ∀ m (_hm1 : 1 ≤ m) (hmn : m ≤ n),
        c[m]'(by rw [hc]; omega) = plcpUniqueCount plcp m := by
  dsimp only [gmCountArray]
  let n := plcp.length
  let d := gmDiffArrays plcp
  obtain ⟨hd1, hd2, hadd_eq, hsub_eq⟩ := gmDiffArrays_spec plcp
  let step : Array ℕ × ℕ → ℕ → Array ℕ × ℕ := fun st idx =>
    let m := idx + 1
    let cur := st.2 + d.1.getD m 0 - d.2.getD m 0
    let arr := if hm : m < st.1.size then st.1.set m cur hm else st.1
    (arr, cur)
  -- Combinatorial sweep step: `active(m) + add(m+1) = active(m+1) + sub(m+1)`.
  let active (m : ℕ) : Finset ℕ :=
    (Finset.range n).filter fun i => plcp.getD i 0 + 1 ≤ m ∧ m ≤ n - i
  have hstep_active : ∀ m, m < n →
      (active m).card +
        ((Finset.range n).filter fun i =>
          plcp.getD i 0 + 1 < n - i + 1 ∧ plcp.getD i 0 + 1 = m + 1).card =
      (active (m + 1)).card +
        ((Finset.range n).filter fun i =>
          plcp.getD i 0 + 1 < n - i + 1 ∧ n - i + 1 = m + 1).card := by
    intro m hm
    let A := active m
    let B := (Finset.range n).filter fun i =>
      plcp.getD i 0 + 1 < n - i + 1 ∧ plcp.getD i 0 + 1 = m + 1
    let C := active (m + 1)
    let D := (Finset.range n).filter fun i =>
      plcp.getD i 0 + 1 < n - i + 1 ∧ n - i + 1 = m + 1
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [A, B, active, Finset.mem_filter] at h1 h2; omega
    have hdisjCD : Disjoint C D := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [C, D, active, Finset.mem_filter] at h1 h2; omega
    have hunion : A ∪ B = C ∪ D := by
      ext i
      simp only [A, B, C, D, active, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩)
        · by_cases hle : m + 1 ≤ n - i
          · left; exact ⟨hi, by omega, hle⟩
          · right; exact ⟨hi, by omega, by omega⟩
        · left; exact ⟨hi, by omega, by omega⟩
      · rintro (⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩)
        · by_cases hle : plcp.getD i 0 + 1 ≤ m
          · left; exact ⟨hi, hle, by omega⟩
          · right; exact ⟨hi, by omega, by omega⟩
        · left; exact ⟨hi, by omega, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisjAB, hunion, Finset.card_union_of_disjoint hdisjCD]
  have hinv : ∀ k (hk : k ≤ n),
      let out := (List.range k).foldl step (Array.replicate (n + 1) 0, 0)
      ∃ hsz : out.1.size = n + 1,
        out.2 = (active k).card ∧
        ∀ m (_hm1 : 1 ≤ m) (hmk : m ≤ k), out.1[m]'(by rw [hsz]; omega) = (active m).card := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, ?_, fun m hm1 hm0 => by omega⟩
      have hemp : active 0 = ∅ := by
        ext i; simp only [active, Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      simp [hemp]
    | succ k ih =>
      obtain ⟨hsz, hcur, hprev⟩ := ih (by omega)
      set prev := (List.range k).foldl step (Array.replicate (n + 1) 0, 0)
      have hfold : (List.range (k + 1)).foldl step (Array.replicate (n + 1) 0, 0) =
          step prev k := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hfold]
      dsimp only [step]
      have hk1_lt : k + 1 < n + 2 := by omega
      have hget1 : d.1.getD (k + 1) 0 =
          ((Finset.range n).filter fun i =>
            plcp.getD i 0 + 1 < n - i + 1 ∧ plcp.getD i 0 + 1 = k + 1).card := by
        have hlt1 : k + 1 < d.1.size := by dsimp only [d]; omega
        simp only [Array.getD, hlt1, ↓reduceDIte]
        exact hadd_eq (k + 1) hk1_lt
      have hget2 : d.2.getD (k + 1) 0 =
          ((Finset.range n).filter fun i =>
            plcp.getD i 0 + 1 < n - i + 1 ∧ n - i + 1 = k + 1).card := by
        have hlt2 : k + 1 < d.2.size := by dsimp only [d]; omega
        simp only [Array.getD, hlt2, ↓reduceDIte]
        exact hsub_eq (k + 1) hk1_lt
      have hnext_cur : prev.2 + d.1.getD (k + 1) 0 - d.2.getD (k + 1) 0 =
          (active (k + 1)).card := by
        rw [hcur, hget1, hget2]
        have hs := hstep_active k (by omega)
        omega
      have hm_sz : k + 1 < prev.1.size := by omega
      have hsz_next : (if hm : k + 1 < prev.1.size then
          prev.1.set (k + 1) (prev.2 + d.1.getD (k + 1) 0 - d.2.getD (k + 1) 0) hm
          else prev.1).size = n + 1 := by
        simp only [hm_sz, ↓reduceDIte]
        rw [Array.size_set, hsz]
      refine ⟨hsz_next, hnext_cur, ?_⟩
      intro m hm1 hmk
      simp only [hm_sz, ↓reduceDIte]
      by_cases hmeq : m = k + 1
      · subst hmeq; simpa using hnext_cur
      · rw [Array.getElem_set_ne hm_sz (by omega) (by omega)]
        exact hprev m hm1 (by omega)
  obtain ⟨hsz, _, hall⟩ := hinv n le_rfl
  refine ⟨hsz, fun m hm1 hmn => ?_⟩
  rw [hall m hm1 hmn]
  unfold plcpUniqueCount
  simp [hm1, hmn, active, n]

private theorem gmFillRange_spec (m : ℕ) :
    ∀ fuel (ans : Array ℕ) (pos : ℕ),
      let res := gmFillRange ans m pos fuel
      ∃ hsz : res.1.size = ans.size,
        res.2 = fuel ∧
        ∀ j (hj : j < ans.size),
          res.1[j]'(hsz ▸ hj) =
            if pos ≤ j ∧ j < pos + fuel then m else ans[j]'hj := by
  intro fuel
  induction fuel with
  | zero =>
    intro ans pos
    refine ⟨rfl, rfl, fun j hj => by simp [gmFillRange]⟩
  | succ fuel ih =>
    intro ans pos
    dsimp only [gmFillRange]
    set ans' := if h : pos < ans.size then ans.set pos m h else ans
    have hans'_sz : ans'.size = ans.size := by dsimp only [ans']; split_ifs <;> simp
    obtain ⟨hsz, hst, hget⟩ := ih ans' (pos + 1)
    refine ⟨hsz.trans hans'_sz, by omega, fun j hj => ?_⟩
    have hj' : j < ans'.size := by omega
    have h1 := hget j hj'
    rw [h1]
    by_cases hmid : pos + 1 ≤ j ∧ j < pos + 1 + fuel
    · have hcond : pos ≤ j ∧ j < pos + (fuel + 1) := by omega
      simp [hmid, hcond]
    · simp only [hmid, ↓reduceIte]
      by_cases hpeq : j = pos
      · subst hpeq
        simp only [le_refl, true_and, show j < j + (fuel + 1) by omega, ↓reduceIte]
        dsimp only [ans']
        simp only [hj, ↓reduceDIte, Array.getElem_set_self]
      · have hnot : ¬ (pos ≤ j ∧ j < pos + (fuel + 1)) := by omega
        simp only [hnot, ↓reduceIte, ans']
        split_ifs with hlt
        · exact Array.getElem_set_ne hlt hj (Ne.symm hpeq)
        · rfl

private theorem gmAnswerTable_spec (n : ℕ) (countArr : Array ℕ) (cnt : ℕ → ℕ)
    (hcnt_eq : ∀ m, 1 ≤ m → m ≤ n → countArr.getD m 0 = cnt m)
    (hcnt_le : ∀ m, 1 ≤ m → m ≤ n → cnt m ≤ n) :
    let res := gmAnswerTable n countArr
    res.1.size = n + 1 ∧
      res.2 ≤ 3 * n + 1 ∧
      ∀ μ, (if h : μ < res.1.size then res.1[μ]'h else 0) = genomeMappabilityQuery cnt n μ := by
  dsimp only [gmAnswerTable]
  let init0 := Array.replicate (n + 1) 0
  let init := if h0 : 1 ≤ n then init0.set 0 1 (by simp [init0]) else init0
  have hinit_sz : init.size = n + 1 := by dsimp only [init]; split_ifs <;> simp [init0]
  have hinit_get : ∀ μ (hμ : μ < n + 1),
      init[μ]'(hinit_sz ▸ hμ) = if μ = 0 ∧ 1 ≤ n then 1 else 0 := by
    intro μ hμ
    dsimp only [init]
    by_cases h1 : 1 ≤ n
    · simp only [h1, ↓reduceDIte, and_true]
      by_cases h0 : μ = 0
      · subst h0; simp [init0]
      · simp only [h0, ↓reduceIte]
        rw [Array.getElem_set_ne (by simp [init0]) (by simp [init0]; omega) (Ne.symm h0)]
        simp [init0]
    · simp only [h1, ↓reduceDIte, and_false, ↓reduceIte, init0, Array.getElem_replicate]
  let step : Array ℕ × ℕ × ℕ → ℕ → Array ℕ × ℕ × ℕ := fun st idx =>
    let m := idx + 1
    let c := min (countArr.getD m 0) n
    if st.2.1 < c then
      let filled := gmFillRange st.1 m (st.2.1 + 1) (c - st.2.1)
      (filled.1, c, st.2.2 + filled.2 + 2)
    else
      (st.1, st.2.1, st.2.2 + 2)
  have hinv : ∀ k ≤ n,
      let out := (List.range k).foldl step (init, 0, 1)
      ∃ hsz : out.1.size = n + 1,
        out.2.1 ≤ n ∧
        out.2.2 = 1 + 2 * k + out.2.1 ∧
        (∀ m, 1 ≤ m → m ≤ k → cnt m ≤ out.2.1) ∧
        (out.2.1 = 0 ∨ ∃ m, 1 ≤ m ∧ m ≤ k ∧ cnt m = out.2.1) ∧
        (∀ μ (hμ : μ < n + 1),
          (μ = 0 → out.1[μ]'(hsz ▸ hμ) = if 1 ≤ n then 1 else 0) ∧
          (1 ≤ μ → μ ≤ out.2.1 →
            1 ≤ out.1[μ]'(hsz ▸ hμ) ∧ out.1[μ]'(hsz ▸ hμ) ≤ k ∧
            μ ≤ cnt (out.1[μ]'(hsz ▸ hμ)) ∧
            ∀ m, 1 ≤ m → m < out.1[μ]'(hsz ▸ hμ) → cnt m < μ) ∧
          (out.2.1 < μ → out.1[μ]'(hsz ▸ hμ) = 0)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [List.range_zero, List.foldl_nil]
      refine ⟨hinit_sz, Nat.zero_le n, by simp, fun m hm1 hm0 => by omega, Or.inl rfl,
        fun μ hμ => ?_⟩
      refine ⟨fun h0 => by rw [hinit_get μ hμ]; simp [h0],
        fun h1 h2 => by omega,
        fun hgt => by rw [hinit_get μ hμ]; simp [show μ ≠ 0 by omega]⟩
    | succ k ih =>
      set prev := (List.range k).foldl step (init, 0, 1)
      obtain ⟨hsz, hmax_le, hsteps, hge_all, hmax_att, hans⟩ := ih (by omega)
      have hfold : (List.range (k + 1)).foldl step (init, 0, 1) = step prev k := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      dsimp only [step]
      have hc_eq : min (countArr.getD (k + 1) 0) n = cnt (k + 1) := by
        rw [hcnt_eq (k + 1) (by omega) hk]
        exact min_eq_left (hcnt_le (k + 1) (by omega) hk)
      by_cases hlt : prev.2.1 < cnt (k + 1)
      · simp only [hc_eq, hlt, ↓reduceIte]
        obtain ⟨hfsz, hfst, hfget⟩ := gmFillRange_spec (k + 1) (cnt (k + 1) - prev.2.1)
          prev.1 (prev.2.1 + 1)
        refine ⟨hfsz.trans hsz, hcnt_le (k + 1) (by omega) hk, by omega, ?_,
          Or.inr ⟨k + 1, by omega, le_rfl, rfl⟩, fun μ hμ => ?_⟩
        · intro m hm1 hmk
          by_cases hmeq : m = k + 1
          · subst hmeq; exact le_rfl
          · exact (hge_all m hm1 (by omega)).trans hlt.le
        · have hget := hfget μ (hsz ▸ hμ)
          refine ⟨fun h0 => ?_, fun h1 hle => ?_, fun hgt => ?_⟩
          · rw [hget]; simp only [show ¬ (prev.2.1 + 1 ≤ μ ∧ μ < prev.2.1 + 1 +
              (cnt (k + 1) - prev.2.1)) by omega, ↓reduceIte]
            exact (hans μ hμ).1 h0
          · by_cases hnew : prev.2.1 < μ
            · have hin : prev.2.1 + 1 ≤ μ ∧ μ < prev.2.1 + 1 + (cnt (k + 1) - prev.2.1) := by
                omega
              rw [hget]; simp only [hin, and_self, ↓reduceIte]
              refine ⟨by omega, le_rfl, hle, fun m hm1 hmlt => ?_⟩
              have := hge_all m hm1 (by omega)
              omega
            · push Not at hnew
              have hout : ¬ (prev.2.1 + 1 ≤ μ ∧ μ < prev.2.1 + 1 + (cnt (k + 1) - prev.2.1)) := by
                omega
              rw [hget]; simp only [hout, ↓reduceIte]
              obtain ⟨ha, hb, hc, hd⟩ := (hans μ hμ).2.1 h1 hnew
              exact ⟨ha, by omega, hc, hd⟩
          · have hout : ¬ (prev.2.1 + 1 ≤ μ ∧ μ < prev.2.1 + 1 + (cnt (k + 1) - prev.2.1)) := by
              omega
            rw [hget]; simp only [hout, ↓reduceIte]
            exact (hans μ hμ).2.2 (by omega)
      · simp only [hc_eq, hlt, ↓reduceIte]
        push Not at hlt
        refine ⟨hsz, hmax_le, by omega, ?_, ?_, fun μ hμ => ?_⟩
        · intro m hm1 hmk
          by_cases hmeq : m = k + 1
          · subst hmeq; exact hlt
          · exact hge_all m hm1 (by omega)
        · rcases hmax_att with h0 | ⟨m, hm1, hmk, hmeq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨m, hm1, by omega, hmeq⟩
        · refine ⟨(hans μ hμ).1, fun h1 hle => ?_, (hans μ hμ).2.2⟩
          obtain ⟨ha, hb, hc, hd⟩ := (hans μ hμ).2.1 h1 hle
          exact ⟨ha, by omega, hc, hd⟩
  obtain ⟨hsz, hmax_le, hsteps, hge_all, _, hans⟩ := hinv n le_rfl
  change ((List.range n).foldl step (init, 0, 1)).1.size = n + 1 ∧
    ((List.range n).foldl step (init, 0, 1)).2.2 ≤ 3 * n + 1 ∧
    ∀ μ, (if h : μ < ((List.range n).foldl step (init, 0, 1)).1.size then
      ((List.range n).foldl step (init, 0, 1)).1[μ]'h else 0) = genomeMappabilityQuery cnt n μ
  set out := (List.range n).foldl step (init, 0, 1)
  refine ⟨hsz, by omega, fun μ => ?_⟩
  by_cases hμ_le : μ ≤ n
  · have hμ_sz : μ < out.1.size := by omega
    simp only [hμ_sz, ↓reduceDIte]
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [(hans 0 (by omega)).1 rfl]
      by_cases hn1 : 1 ≤ n
      · simp only [hn1, ↓reduceIte]
        exact (genomeMappabilityQuery_eq_of_isLeast le_rfl hn1 (Nat.zero_le _)
          (fun _ h1 hlt => by omega)).symm
      · simp only [hn1, ↓reduceIte]
        exact (genomeMappabilityQuery_eq_zero_iff.mpr fun _ h1 h2 => by omega).symm
    · by_cases hμ_max : μ ≤ out.2.1
      · obtain ⟨ha, hb, hc, hd⟩ := (hans μ (by omega)).2.1 (by omega) hμ_max
        exact (genomeMappabilityQuery_eq_of_isLeast ha hb hc hd).symm
      · push Not at hμ_max
        rw [(hans μ (by omega)).2.2 hμ_max]
        exact (genomeMappabilityQuery_eq_zero_iff.mpr fun m hm1 hmn => by
          have := hge_all m hm1 hmn; omega).symm
  · have hnot : ¬ μ < out.1.size := by omega
    simp only [hnot, ↓reduceDIte]
    exact (genomeMappabilityQuery_eq_zero_iff.mpr fun m hm1 hmn => by
      have := hcnt_le m hm1 hmn; omega).symm

/-- Unified exactness, `O(n)` build time, `O(n)` space, and `O(1)` query specification for
`buildGenomeMappabilityDS` (`thm:gmDS`, `main.tex:449-451`). -/
theorem buildGenomeMappabilityDS_spec (plcp : List ℕ) :
    let ds := buildGenomeMappabilityDS plcp
    ds.n = plcp.length ∧
      ds.ans.size = plcp.length + 1 ∧
      ds.buildSteps ≤ 10 * plcp.length + 4 ∧
      ds.wordSpace ≤ 4 * plcp.length + 6 ∧
      ∀ μ : ℕ, (ds.query μ).1 = genomeMappabilityQuery (plcpUniqueCount plcp) plcp.length μ ∧
        (ds.query μ).2 = 1 := by
  dsimp only [buildGenomeMappabilityDS]
  obtain ⟨hc_sz, hc_eq⟩ := gmCountArray_spec plcp
  have hcnt_get : ∀ m, 1 ≤ m → m ≤ plcp.length →
      (gmCountArray plcp.length (gmDiffArrays plcp).1 (gmDiffArrays plcp).2).getD m 0 =
        plcpUniqueCount plcp m := by
    intro m hm1 hmn
    have hlt : m < (gmCountArray plcp.length (gmDiffArrays plcp).1 (gmDiffArrays plcp).2).size := by
      omega
    simp only [Array.getD, hlt, ↓reduceDIte]
    exact hc_eq m hm1 hmn
  have hcnt_le : ∀ m, 1 ≤ m → m ≤ plcp.length → plcpUniqueCount plcp m ≤ plcp.length := by
    intro m hm1 hmn
    unfold plcpUniqueCount
    simp only [hm1, hmn, and_self, ↓reduceIte]
    exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨hans_sz, hans_st, hans_q⟩ := gmAnswerTable_spec plcp.length _ (plcpUniqueCount plcp)
    hcnt_get hcnt_le
  refine ⟨rfl, hans_sz, by omega, by omega, fun μ => ⟨hans_q μ, rfl⟩⟩

/-- Theorem `thm:gmDS` (`main.tex:449-451`) under Hamming distance: given any exact `PLCP_k` array
of `x`, `buildGenomeMappabilityDS` constructs in `O(n)` time and `O(n)` space a data structure
answering every online genome mappability query `μ` in `O(1)` time (`1` step). -/
theorem theorem_gmDS_hamming {α : Type*} [DecidableEq α] {k : ℕ} {x : List α} {plcp : List ℕ}
    (hlen : plcp.length = x.length)
    (hplcp : ∀ (i : ℕ) (hi : i < x.length), plcp[i]'(hlen ▸ hi) = plcpHamming k x i) :
    let ds := buildGenomeMappabilityDS plcp
    ds.buildSteps ≤ 10 * x.length + 4 ∧
      ds.wordSpace ≤ 4 * x.length + 6 ∧
      ∀ μ : ℕ, (ds.query μ).1 = genomeMappabilityQuery (uniqueSubstringsHamming k x) x.length μ ∧
        (ds.query μ).2 = 1 := by
  have hsp := buildGenomeMappabilityDS_spec plcp
  have hcnt_eq : ∀ m, 1 ≤ m → m ≤ x.length →
      plcpUniqueCount plcp m = uniqueSubstringsHamming k x m := by
    intro m hm1 hmn
    rw [uniqueSubstringsHamming_eq_card_plcp hm1 hmn]
    unfold plcpUniqueCount
    rw [hlen]
    simp only [hm1, hmn, and_self, ↓reduceIte]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hi => ?_
    have hget : plcp.getD i 0 = plcpHamming k x i := by
      have hi' : i < plcp.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact hplcp i hi
    rw [hget]
  refine ⟨by omega, by omega, fun μ => ⟨?_, (hsp.2.2.2.2 μ).2⟩⟩
  rw [(hsp.2.2.2.2 μ).1, hlen]
  exact genomeMappabilityQuery_congr hcnt_eq

/-- Theorem `thm:gmDS` (`main.tex:449-451`) under Levenshtein edit distance: given any exact
`PLCP_k` array of `x`, `buildGenomeMappabilityDS` constructs in `O(n)` time and `O(n)` space
a data structure answering every online genome mappability query `μ` in `O(1)` time (`1` step). -/
theorem theorem_gmDS_edit {α : Type*} [DecidableEq α] {k : ℕ} {x : List α} {plcp : List ℕ}
    (hlen : plcp.length = x.length)
    (hplcp : ∀ (i : ℕ) (hi : i < x.length), plcp[i]'(hlen ▸ hi) = plcpEdit k x i) :
    let ds := buildGenomeMappabilityDS plcp
    ds.buildSteps ≤ 10 * x.length + 4 ∧
      ds.wordSpace ≤ 4 * x.length + 6 ∧
      ∀ μ : ℕ, (ds.query μ).1 = genomeMappabilityQuery (uniqueSubstringsEdit k x) x.length μ ∧
        (ds.query μ).2 = 1 := by
  have hsp := buildGenomeMappabilityDS_spec plcp
  have hcnt_eq : ∀ m, 1 ≤ m → m ≤ x.length →
      plcpUniqueCount plcp m = uniqueSubstringsEdit k x m := by
    intro m hm1 hmn
    rw [uniqueSubstringsEdit_eq_card_plcp hm1 hmn]
    unfold plcpUniqueCount
    rw [hlen]
    simp only [hm1, hmn, and_self, ↓reduceIte]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hi => ?_
    have hget : plcp.getD i 0 = plcpEdit k x i := by
      have hi' : i < plcp.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact hplcp i hi
    rw [hget]
  refine ⟨by omega, by omega, fun μ => ⟨?_, (hsp.2.2.2.2 μ).2⟩⟩
  rw [(hsp.2.2.2.2 μ).1, hlen]
  exact genomeMappabilityQuery_congr hcnt_eq

/-- Combined Edit-distance Genome Mappability Data Structure corollary (`main.tex:453`):
combining Theorem `the:PLCP_new` (`solvePlcpEdit`) with Theorem `thm:gmDS`
(`buildGenomeMappabilityDS`) constructs the edit-distance genome mappability data structure
directly from `x` in `O(n * (c^k / k!) * log^k n * log log n)` average-case time and `O(n)`
worst-case extra space, answering every online query `μ` in `O(1)` time. -/
theorem theorem_gmDS_edit_combined {σ : ℕ} [NeZero σ] (hσ : 2 ≤ σ) :
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cs > (0 : ℝ), ∃ α : ℝ, 1 ≤ α ∧
      ∀ {n k : ℕ}, 4 ≤ n → 1 ≤ k →
        (k : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n) →
        let lam := Nat.ceil (α * Real.logb σ n)
        let W := Nat.clog 2 (σ + 1) * (lam + k)
        (∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
          let r := solvePlcpEdit σ k lam (toWord x) seed
          let ds := buildGenomeMappabilityDS r.plcpArr
          (∀ μ : ℕ, (ds.query μ).1 =
              genomeMappabilityQuery (uniqueSubstringsEdit k (toWord x)) n μ ∧
            (ds.query μ).2 = 1) ∧
          ((r.extraSpace + ds.wordSpace : ℕ) : ℝ) ≤ Cs * (n : ℝ)) ∧
        jointExpect σ n W (fun x seed =>
            let r := solvePlcpEdit σ k lam (toWord x) seed
            let ds := buildGenomeMappabilityDS r.plcpArr
            ((r.steps + ds.buildSteps : ℕ) : ℝ)) ≤
          Ct * (n : ℝ) * (c ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨c, hc, Ct, hCt, Cs, hCs, α, hα, hmain⟩ := theorem_plcp_new_edit (σ := σ) hσ
  have hc_ge1 : (1 : ℝ) ≤ max c 1 := le_max_right c 1
  refine ⟨max c 1, by linarith, Ct + 11, by linarith, Cs + 6, by linarith, α, hα, ?_⟩
  intro n k hn hk hk_le
  dsimp only
  obtain ⟨hdet, hexp⟩ := hmain hn hk hk_le
  set lam := Nat.ceil (α * Real.logb σ n)
  set W := Nat.clog 2 (σ + 1) * (lam + k)
  have hreg := regime_factorial_domination hn hk hk_le
  have hlogn : (2 : ℝ) ≤ Real.logb 2 n := two_le_logb_two hn
  have hloglog : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := one_le_loglog_two hn
  have hdom_ge1 : (1 : ℝ) ≤ ((max c 1) ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
      Real.logb 2 (Real.logb 2 n) := by
    have hck : (1 : ℝ) ≤ (max c 1) ^ k := one_le_pow₀ hc_ge1
    have h1 : (1 : ℝ) ≤ ((max c 1) ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k := by
      have : ((max c 1) ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k =
          (max c 1) ^ k * ((Real.logb 2 n) ^ k / (k.factorial : ℝ)) := by ring
      rw [this]
      exact one_le_mul_of_one_le_of_one_le hck hreg.2
    exact one_le_mul_of_one_le_of_one_le h1 hloglog
  have hpow_le : c ^ k / (k.factorial : ℝ) ≤ (max c 1) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le (le_max_left c 1) k) (by positivity)
  constructor
  · intro x seed
    obtain ⟨hsol, hsp_r⟩ := hdet x seed
    have hgm := theorem_gmDS_edit hsol.len_plcp hsol.plcp_eq
    have hgm_sp : ((buildGenomeMappabilityDS
        (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).wordSpace : ℝ) ≤ 6 * (n : ℝ) := by
      have h1 : (buildGenomeMappabilityDS
          (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).wordSpace ≤ 4 * n + 6 := by
        simpa [length_toWord] using hgm.2.1
      have h1R : ((buildGenomeMappabilityDS
          (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).wordSpace : ℝ) ≤ 4 * (n : ℝ) + 6 := by
        exact_mod_cast h1
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine ⟨by simpa [length_toWord] using hgm.2.2, ?_⟩
    push_cast
    linarith
  · have hgm_steps : ∀ (x : Fin n → Fin σ) (seed : Fin (2 ^ (W - 1))),
        (((solvePlcpEdit σ k lam (toWord x) seed).steps +
          (buildGenomeMappabilityDS
            (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).buildSteps : ℕ) : ℝ) ≤
          ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ) + 11 * (n : ℝ) := by
      intro x seed
      obtain ⟨hsol, _⟩ := hdet x seed
      have hgm := theorem_gmDS_edit hsol.len_plcp hsol.plcp_eq
      have h1 : (buildGenomeMappabilityDS
          (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).buildSteps ≤ 10 * n + 4 := by
        simpa [length_toWord] using hgm.1
      have h1R : ((buildGenomeMappabilityDS
          (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).buildSteps : ℝ) ≤ 10 * (n : ℝ) + 4 := by
        exact_mod_cast h1
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith
    have hexp' : jointExpect σ n W
        (fun x seed => ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ)) ≤
        Ct * (n : ℝ) * ((max c 1) ^ k / (k.factorial : ℝ)) *
          (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by
      have hlogn_nn : 0 ≤ Real.logb 2 n := by linarith
      have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 n) := by linarith
      exact hexp.trans (by gcongr)
    have h11 : 11 * (n : ℝ) ≤ 11 * (n : ℝ) *
        (((max c 1) ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
          Real.logb 2 (Real.logb 2 n)) := le_mul_of_one_le_right (by positivity) hdom_ge1
    calc
      jointExpect σ n W (fun x seed =>
          (((solvePlcpEdit σ k lam (toWord x) seed).steps +
            (buildGenomeMappabilityDS
              (solvePlcpEdit σ k lam (toWord x) seed).plcpArr).buildSteps : ℕ) : ℝ))
          ≤ jointExpect σ n W (fun x seed =>
              ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ) + 11 * (n : ℝ)) :=
        jointExpect_le σ n W hgm_steps
      _ = jointExpect σ n W
            (fun x seed => ((solvePlcpEdit σ k lam (toWord x) seed).steps : ℝ)) +
            11 * (n : ℝ) := by rw [jointExpect_add, jointExpect_const]
      _ ≤ Ct * (n : ℝ) * ((max c 1) ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) +
          11 * (n : ℝ) * (((max c 1) ^ k / (k.factorial : ℝ)) * (Real.logb 2 n) ^ k *
            Real.logb 2 (Real.logb 2 n)) := by linarith
      _ = (Ct + 11) * (n : ℝ) * ((max c 1) ^ k / (k.factorial : ℝ)) *
            (Real.logb 2 n) ^ k * Real.logb 2 (Real.logb 2 n) := by ring

end LinearTimeDS

section WordRAMQuery

open Cslib.WordRAM

/-- Concrete `Cslib.WordRAM` structured code (`Code .standard 4`) answering an online genome
mappability query in `O(1)` (`≤ 4`) WordRAM steps:
registers `0 = base`, `1 = ans.size`, `2 = μ`, output in register `3`. -/
def gmQueryCode : Code .standard 4 :=
  .branch (.lt 2 1)
    (.seq (.op (.bin .add 3 0 2)) (.op (.load 3 3)))
    (.op (.const 3 0))

/-- Verified `O(1)` (`≤ 4` steps) WordRAM execution of `gmQueryCode` against a stored
`GenomeMappabilityDS` table in memory (`Block.HoldsList base ds.ans.toList x.mem`). -/
theorem gmQueryCode_exec {w base μ : ℕ} {ds : GenomeMappabilityDS} {x : Data 4}
    (hmem : Block.HoldsList base ds.ans.toList x.mem)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = ds.ans.size) (hr2 : x.regs 2 = μ)
    (hfit : Fits w (base + ds.ans.size)) :
    ∃ y : Data 4, ExecWithin w gmQueryCode x y 4 ∧ y.regs 3 = (ds.query μ).1 := by
  by_cases hlt : μ < ds.ans.size
  · have hcond : (Cond.lt (r := 4) 2 1).Holds x := by
      rw [Cond.holds_lt, hr2, hr1]; exact hlt
    have hfit_addr : Fits w (base + μ) := hfit.of_le (by omega)
    have hbin : Exec w (.op (.bin .add (3 : Fin 4) 0 2)) x (x.set 3 (base + μ)) 1 := by
      have h := Exec.bin (w := w) (f := .add) (d := (3 : Fin 4)) (i := 0) (j := 2)
        (x := x) (by simpa [hr0, hr2] using hfit_addr)
      simpa [hr0, hr2] using h
    have hload : Exec w (.op (.load (B := .standard) (3 : Fin 4) 3))
        (x.set 3 (base + μ))
        ((x.set 3 (base + μ)).set 3 ((x.set 3 (base + μ)).mem (base + μ))) 1 := by
      have h := Exec.load (B := .standard) (w := w) (d := (3 : Fin 4)) (a := 3)
        (x := x.set 3 (base + μ))
      simpa [Data.set_regs_self] using h
    have hexec : ExecWithin w gmQueryCode x
        ((x.set 3 (base + μ)).set 3 ((x.set 3 (base + μ)).mem (base + μ))) 4 := by
      refine (ExecWithin.branch_pos hcond (ExecWithin.seq hbin.within hload.within)).mono (by omega)
    refine ⟨_, hexec, ?_⟩
    have hget := hmem.get μ (by simpa using hlt)
    simp only [Data.set_regs_self, Data.set_mem, GenomeMappabilityDS.query, hlt, ↓reduceDIte]
    simpa using hget
  · have hcond : ¬ (Cond.lt (r := 4) 2 1).Holds x := by
      rw [Cond.holds_lt, hr2, hr1]; exact hlt
    have hconst : Exec w (.op (.const (B := .standard) (3 : Fin 4) 0)) x (x.set 3 0) 1 :=
      Exec.const (fits_zero w)
    have hexec : ExecWithin w gmQueryCode x (x.set 3 0) 4 :=
      (ExecWithin.branch_neg hcond hconst.within).mono (by omega)
    refine ⟨_, hexec, ?_⟩
    simp [Data.set_regs_self, GenomeMappabilityDS.query, hlt]

/-- Assembled WordRAM program `gmQueryCode.program 3` halts with `(ds.query μ).1` in `≤ 5` steps. -/
theorem gmQueryProgram_executes {w base μ : ℕ} {ds : GenomeMappabilityDS} {x : Data 4}
    (hmem : Block.HoldsList base ds.ans.toList x.mem)
    (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = ds.ans.size) (hr2 : x.regs 2 = μ)
    (hfit : Fits w (base + ds.ans.size)) :
    ∃ t ≤ 5, Executes w (gmQueryCode.program 3) ⟨0, x⟩ (ds.query μ).1 t := by
  obtain ⟨y, ⟨t, ht_le, ht_exec⟩, hy⟩ := gmQueryCode_exec hmem hr0 hr1 hr2 hfit
  exact ⟨t + 1, by omega, hy ▸ ht_exec.executes 3⟩

end WordRAMQuery

end Papers.arxiv_1801_04425

