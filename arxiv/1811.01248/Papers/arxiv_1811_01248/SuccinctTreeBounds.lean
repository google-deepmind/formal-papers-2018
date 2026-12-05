module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.SuccinctTreeEnc
import Papers.arxiv_1811_01248.SuccinctBitVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Space Bounds for the Height-1 Succinct Tree Encoding (Lemma 3)

This module proves the `2m + o(m)` bit-space bound (`length_encodeTreeLarge_bounds`), header and
arena bit-width bounds, and sublinear decay (`treeOverhead_sublinear`) for the height-1 succinct
tree encoding `encodeTreeLarge` used in Lemma 3 (`lemma:succinct_tree`, `main.tex:180-183`) of
Kosolobov and Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`).

## Main results

* `Papers.arxiv_1811_01248.s2LocalOff_lt`: every L2 local payload offset fits in `treeWoff2 L`.
* `Papers.arxiv_1811_01248.length_encodeTreeLarge_bounds`: `encodeTreeLarge` occupies at most
  `2m + treeOverhead m - 1` bits and fits strictly below `2 ^ treeWhdr L`.
* `Papers.arxiv_1811_01248.treeOverhead_sublinear`: `treeOverhead m = o(m)` as `m → ∞`.
-/

public section

namespace Papers.arxiv_1811_01248

/-! ## Full `TreeLargeEnc` serialization & `2m + o(m)` space bound -/

/-- Exact arithmetic helper: `k` disjoint spans of size `≥ S` summing to `≤ N` satisfy `k * S ≤ N`.
-/
theorem count_ge_mul_le_sum {α : Type*} (l : List α) (f : α → ℕ) (S : ℕ) :
    (l.filter fun x => decide (S ≤ f x)).length * S ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : S ≤ f a
    · simp only [decide_eq_true h, ↓reduceIte, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega

/-- Telescoping sum of nondecreasing adjacent differences. -/
theorem sum_range_sub_mono (g : ℕ → ℕ) (hg : ∀ i, g i ≤ g (i + 1)) (k : ℕ) :
    ((List.range k).map fun i => g (i + 1) - g i).sum = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih]
    have h0k : g 0 ≤ g k := by
      clear ih; induction k with
      | zero => exact le_rfl
      | succ k ihk => exact ihk.trans (hg k)
    have hkk1 := hg k
    omega

/-- Total number of L1-sparse groups is bounded by `2(m + 1) / L ^ 5`. -/
theorem treeL1Sparse_count_le {m L : ℕ} (_hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m) :
    ((List.range (treeNG1 m L)).filter fun g₁ => s1IsSparse T L g₁).length * L ^ 5 ≤
      2 * (m + 1) := by
  have h1 := count_ge_mul_le_sum (List.range (treeNG1 m L)) (s1Span T L) (L ^ 5)
  have hsum : ((List.range (treeNG1 m L)).map (s1Span T L)).sum ≤ 2 * (m + 1) := by
    have ht := sum_range_sub_mono (fun g₁ => treeOpenOrEnd T (g₁ * treeG1 L))
      (fun g₁ => treeOpenOrEnd_mono T (Nat.mul_le_mul_right _ (Nat.le_succ g₁))) (treeNG1 m L)
    have hle : treeOpenOrEnd T (treeNG1 m L * treeG1 L) ≤ 2 * (m + 1) := by
      simp only [treeOpenOrEnd_eq]
      split_ifs with h
      · exact (openPos_lt T ⟨_, h⟩).le
      · exact le_rfl
    have heq : (List.range (treeNG1 m L)).map (s1Span T L) =
        (List.range (treeNG1 m L)).map
          (fun g₁ => treeOpenOrEnd T ((g₁ + 1) * treeG1 L) - treeOpenOrEnd T (g₁ * treeG1 L)) := rfl
    rw [heq, ht]; omega
  exact h1.trans hsum

/-- Length bound on `selL1SparseArena`. -/
theorem length_s1SparseArena_le {m L : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m) :
    (s1SparseList T L).flatten.length * L ^ 2 ≤ 2 * (m + 1) * (L + 3) := by
  have hcnt := treeL1Sparse_count_le hL T
  have hflat : (s1SparseList T L).flatten.length ≤
      ((List.range (treeNG1 m L)).filter fun g₁ => s1IsSparse T L g₁).length *
        (treeG1 L * treeWpos L) := by
    simp only [s1SparseList_eq]
    rw [List.length_flatten, List.map_map]
    have hgen : ∀ l : List ℕ,
        (l.map (List.length ∘ s1SparseChunk T L)).sum ≤
          (l.filter fun g₁ => s1IsSparse T L g₁).length * (treeG1 L * treeWpos L) := by
      intro l; induction l with
      | nil => simp
      | cons g₁ l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.filter_cons]
        by_cases hsp : s1IsSparse T L g₁ = true
        · simp only [hsp, ↓reduceIte, List.length_cons]
          have hlen : (s1SparseChunk T L g₁).length ≤ treeG1 L * treeWpos L := by
            simp only [s1SparseChunk_eq, hsp, ↓reduceIte, length_encodeArray, List.length_map,
              List.length_range]
            exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
          rw [Nat.add_mul, Nat.one_mul]; omega
        · have hf : s1IsSparse T L g₁ = false := by cases h : s1IsSparse T L g₁ <;> simp_all
          simp only [hf, s1SparseChunk_eq, Bool.false_eq_true, ↓reduceIte, List.length_nil,
            Nat.zero_add]
          exact ih
    exact hgen _
  have hmul : (s1SparseList T L).flatten.length * L ^ 2 ≤
      ((List.range (treeNG1 m L)).filter fun g₁ => s1IsSparse T L g₁).length * L ^ 5 * (L + 3) := by
    have h1 := Nat.mul_le_mul_right (L ^ 2) hflat
    have h2 : treeG1 L * treeWpos L * L ^ 2 = L ^ 5 * (L + 3) := by
      simp only [treeG1_eq, treeWpos_eq]; ring
    calc (s1SparseList T L).flatten.length * L ^ 2
        ≤ ((List.range (treeNG1 m L)).filter fun g₁ => s1IsSparse T L g₁).length *
            (treeG1 L * treeWpos L) * L ^ 2 := h1
      _ = ((List.range (treeNG1 m L)).filter fun g₁ => s1IsSparse T L g₁).length *
            (treeG1 L * treeWpos L * L ^ 2) := by ring
      _ = ((List.range (treeNG1 m L)).filter fun g₁ => s1IsSparse T L g₁).length *
            L ^ 5 * (L + 3) := by rw [h2]; ring
  exact hmul.trans (Nat.mul_le_mul_right (L + 3) hcnt)

/-- Total number of L2 subgroups across all `g₁ < nG1`. -/
theorem sum_s1NSub_le {m L : ℕ} (hL : 2 ^ 26 ≤ L) :
    ((List.range (treeNG1 m L)).map (s1NSub m L)).sum ≤ 2 * (m + 1) / L + 2 := by
  have hG1_pos : 0 < treeG1 L := by simp only [treeG1_eq]; positivity
  have hG2_pos : 0 < treeG2 L := by simp only [treeG2_eq]; omega
  have hng1_le : treeNG1 m L ≤ (m + 1) / treeG1 L + 1 := by
    simp only [treeNG1_eq]
    have h1 : m + 1 + treeG1 L - 1 ≤ m + 1 + treeG1 L := by omega
    have h2 := Nat.div_le_div_right (c := treeG1 L) h1
    rwa [Nat.add_div_right _ hG1_pos] at h2
  have hbound : ∀ g₁ < treeNG1 m L, s1NSub m L g₁ ≤ L ^ 2 := fun g₁ _ => by
    simp only [s1NSub_eq, s1Count_eq]
    have h1 : min (treeG1 L) (m + 1 - g₁ * treeG1 L) + treeG2 L - 1 ≤
        L ^ 2 * treeG2 L + (treeG2 L - 1) := by
      have : treeG1 L = L ^ 2 * treeG2 L := by simp only [treeG1_eq, treeG2_eq]; ring
      have := Nat.min_le_left (treeG1 L) (m + 1 - g₁ * treeG1 L)
      omega
    have h2 := Nat.div_le_div_right (c := treeG2 L) h1
    rw [Nat.mul_comm (L ^ 2), Nat.mul_add_div hG2_pos,
      Nat.div_eq_of_lt (by omega : treeG2 L - 1 < treeG2 L), Nat.add_zero] at h2
    exact h2
  -- Even tighter: for each `g₁ < (m + 1) / G₁`, `s1NSub ≤ L ^ 2`, and last group `≤ rem / L + 1`.
  have hsum_le : ((List.range (treeNG1 m L)).map (s1NSub m L)).sum ≤
      ((m + 1) / treeG1 L) * L ^ 2 + ((m + 1) % treeG1 L + L - 1) / L := by
    rcases eq_or_ne ((m + 1) % treeG1 L) 0 with hmod0 | hmodpos
    · have hng1_eq : treeNG1 m L = (m + 1) / treeG1 L := by
        simp only [treeNG1_eq]
        have hdm := Nat.div_add_mod (m + 1) (treeG1 L)
        rw [hmod0, Nat.add_zero] at hdm
        have hlt : treeG1 L - 1 < treeG1 L := by omega
        have heq2 : (m + 1) + treeG1 L - 1 =
            treeG1 L * ((m + 1) / treeG1 L) + (treeG1 L - 1) := by omega
        rw [heq2, Nat.mul_add_div hG1_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
      have h1 : ((List.range (treeNG1 m L)).map (s1NSub m L)).sum ≤ treeNG1 m L * L ^ 2 := by
        have hgen : ∀ k ≤ treeNG1 m L, ((List.range k).map (s1NSub m L)).sum ≤ k * L ^ 2 := by
          intro k hk; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            have := ih (by omega); have := hbound k (by omega)
            rw [Nat.add_mul, Nat.one_mul]; omega
        exact hgen _ le_rfl
      rw [hng1_eq] at h1
      rw [hng1_eq]
      exact h1.trans (Nat.le_add_right _ _)
    · have hng1_eq : treeNG1 m L = (m + 1) / treeG1 L + 1 := by
        simp only [treeNG1_eq]
        have hdm := Nat.div_add_mod (m + 1) (treeG1 L)
        have hlt := Nat.mod_lt (m + 1) hG1_pos
        have hmod_pos : 1 ≤ (m + 1) % treeG1 L := Nat.pos_of_ne_zero hmodpos
        have heq : m + 1 + treeG1 L - 1 =
            treeG1 L * ((m + 1) / treeG1 L + 1) + ((m + 1) % treeG1 L - 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hlt' : (m + 1) % treeG1 L - 1 < treeG1 L := by omega
        rw [heq, Nat.mul_add_div hG1_pos, Nat.div_eq_of_lt hlt', Nat.add_zero]
      rw [hng1_eq, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      have h1 : ((List.range ((m + 1) / treeG1 L)).map (s1NSub m L)).sum ≤
          ((m + 1) / treeG1 L) * L ^ 2 := by
        have hgen : ∀ k ≤ (m + 1) / treeG1 L,
            ((List.range k).map (s1NSub m L)).sum ≤ k * L ^ 2 := by
          intro k hk; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            have := ih (by omega); have := hbound k (by omega)
            rw [Nat.add_mul, Nat.one_mul]; omega
        exact hgen _ le_rfl
      have hlast : s1NSub m L ((m + 1) / treeG1 L) ≤ ((m + 1) % treeG1 L + L - 1) / L := by
        simp only [s1NSub_eq, s1Count_eq, treeG2_eq]
        have hdm := Nat.div_add_mod (m + 1) (treeG1 L)
        have hsub : m + 1 - (m + 1) / treeG1 L * treeG1 L = (m + 1) % treeG1 L := by
          rw [Nat.mul_comm] at hdm; omega
        rw [hsub]
        exact Nat.div_le_div_right
          (by have := Nat.min_le_right (treeG1 L) ((m + 1) % treeG1 L); omega)
      omega
  have hdiv_comb : ((m + 1) / treeG1 L) * L ^ 2 + ((m + 1) % treeG1 L + L - 1) / L ≤
      (m + 1) / L + 1 := by
    have hdm := Nat.div_add_mod (m + 1) (treeG1 L)
    have hG1_eq : treeG1 L = L * L ^ 2 := by simp only [treeG1_eq]; ring
    have hmul_le : ((m + 1) / treeG1 L * L ^ 2 + ((m + 1) % treeG1 L) / L) * L ≤ m + 1 := by
      have h1 : ((m + 1) % treeG1 L) / L * L ≤ (m + 1) % treeG1 L := Nat.div_mul_le_self _ _
      rw [Nat.add_mul]
      calc (m + 1) / treeG1 L * L ^ 2 * L + (m + 1) % treeG1 L / L * L
          = treeG1 L * ((m + 1) / treeG1 L) + (m + 1) % treeG1 L / L * L := by rw [hG1_eq]; ring
        _ ≤ treeG1 L * ((m + 1) / treeG1 L) + (m + 1) % treeG1 L := Nat.add_le_add_left h1 _
        _ = m + 1 := hdm
    have hq_le : (m + 1) / treeG1 L * L ^ 2 + (m + 1) % treeG1 L / L ≤ (m + 1) / L :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
    have hceil : ((m + 1) % treeG1 L + L - 1) / L ≤ (m + 1) % treeG1 L / L + 1 := by
      have h1 := Nat.div_le_div_right (c := L)
        (by omega : (m + 1) % treeG1 L + L - 1 ≤ (m + 1) % treeG1 L + L)
      rwa [Nat.add_div_right _ (by omega)] at h1
    omega
  have h2m : (m + 1) / L ≤ 2 * (m + 1) / L := Nat.div_le_div_right (by omega)
  omega

/-- Length bound on `selL2DirArena`. -/
theorem length_s1L2DirArena_le {m L : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m) :
    (s1L2DirList T L).flatten.length ≤ (2 * (m + 1) / L + 2) * treeWl2Rec L := by
  simp only [s1L2DirList_eq]
  rw [List.length_flatten, List.map_map]
  have h1 : ((List.range (treeNG1 m L)).map (List.length ∘ s1L2DirChunk T L)).sum ≤
      ((List.range (treeNG1 m L)).map (s1NSub m L)).sum * treeWl2Rec L := by
    have hgen : ∀ l : List ℕ,
        (l.map (List.length ∘ s1L2DirChunk T L)).sum ≤ (l.map (s1NSub m L)).sum * treeWl2Rec L := by
      intro l; induction l with
      | nil => simp
      | cons g₁ l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have hlen : (s1L2DirChunk T L g₁).length ≤ s1NSub m L g₁ * treeWl2Rec L := by
          simp only [s1L2DirChunk_eq]
          split_ifs
          · simp
          · rw [List.length_flatten, List.map_map]
            have hconst : (List.range (s1NSub m L g₁)).map
                (List.length ∘ s2DirRecord T L g₁) =
                List.replicate (s1NSub m L g₁) (treeWl2Rec L) := by
              apply List.ext_getElem (by simp)
              intro i _ _; simp [length_s2DirRecord]
            rw [hconst, List.sum_replicate, smul_eq_mul]
        rw [Nat.add_mul]; omega
    exact hgen _
  exact h1.trans (Nat.mul_le_mul_right _ (sum_s1NSub_le hL))

/-- Local L2 payload offset inside any single L1-dense group fits strictly in `treeWoff2 L` bits. -/
theorem s2LocalOff_lt {m L g₁ g₂ : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m) :
    s2LocalOff T L g₁ g₂ < 2 ^ treeWoff2 L := by
  have hchunk_le : ∀ g₂', (s2PayChunk T L g₁ g₂').length ≤ L * treeWrel1 L := fun g₂' => by
    simp only [s2PayChunk_eq]
    split_ifs
    · rw [length_encodeArray, List.length_map, List.length_range]
      exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    · rw [length_encodeArray, List.length_map, List.length_range]
      have h1 : treeR L * treeWcum L ≤ treeB2 L := treeWselWord_le_B2 hL
      have h2 : treeB2 L ≤ L := Nat.div_le_self L 8
      have h3 : 1 ≤ treeWrel1 L := by simp only [treeWrel1_eq]; omega
      have h4 : L ≤ L * treeWrel1 L := Nat.le_mul_of_pos_right L h3
      omega
  have hnSub_le : s1NSub m L g₁ ≤ L ^ 2 := by
    simp only [s1NSub_eq, s1Count_eq]
    have hG2_pos : 0 < treeG2 L := by simp only [treeG2_eq]; omega
    have h1 : min (treeG1 L) (m + 1 - g₁ * treeG1 L) + treeG2 L - 1 ≤
        L ^ 2 * treeG2 L + (treeG2 L - 1) := by
      have : treeG1 L = L ^ 2 * treeG2 L := by simp only [treeG1_eq, treeG2_eq]; ring
      have := Nat.min_le_left (treeG1 L) (m + 1 - g₁ * treeG1 L); omega
    have h2 := Nat.div_le_div_right (c := treeG2 L) h1
    rw [Nat.mul_comm (L ^ 2), Nat.mul_add_div hG2_pos,
      Nat.div_eq_of_lt (by omega : treeG2 L - 1 < treeG2 L), Nat.add_zero] at h2
    exact h2
  have hoff_le : s2LocalOff T L g₁ g₂ ≤ L ^ 2 * (L * treeWrel1 L) := by
    simp only [s2LocalOff_eq, s1L2PayList_eq]
    split_ifs
    · simp
    · have hsub :
          ((((List.range (s1NSub m L g₁)).map (s2PayChunk T L g₁)).take g₂).map List.length).sum ≤
          (((List.range (s1NSub m L g₁)).map (s2PayChunk T L g₁)).map List.length).sum := by
        rw [List.map_map, List.map_take, List.map_map]
        have h1 := List.take_append_drop g₂ ((List.range (s1NSub m L g₁)).map
          (List.length ∘ s2PayChunk T L g₁))
        have h2 := congrArg List.sum h1
        rw [List.sum_append] at h2
        exact Nat.le.intro h2
      have hsum : (((List.range (s1NSub m L g₁)).map (s2PayChunk T L g₁)).map List.length).sum ≤
          s1NSub m L g₁ * (L * treeWrel1 L) := by
        rw [List.map_map]
        have hgen : ∀ k, ((List.range k).map (List.length ∘ s2PayChunk T L g₁)).sum ≤
            k * (L * treeWrel1 L) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            dsimp only [Function.comp_apply]
            have := hchunk_le k; rw [Nat.add_mul, Nat.one_mul]; omega
        exact hgen _
      exact (hsub.trans hsum).trans (Nat.mul_le_mul_right _ hnSub_le)
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
  have hrel_lt : treeWrel1 L < 2 ^ (3 * Nat.log 2 L + 7) := by
    simp only [treeWrel1_eq]
    have h1 : 5 * Nat.log 2 L + 6 < L := by
      have ha := treeLog_le_sqrt_div hL
      have hb := treeR_sq_le L; have hc := treeR_ge hL
      nlinarith only [ha, hb, hc]
    have h2 : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ (3 * Nat.log 2 L + 7) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hL3 : L ^ 3 < 2 ^ (3 * Nat.log 2 L + 3) := by
    have := Nat.pow_lt_pow_left hL_lt (by norm_num : 3 ≠ 0)
    rwa [← Nat.pow_mul, show (Nat.log 2 L + 1) * 3 = 3 * Nat.log 2 L + 3 by ring] at this
  have hprod : L ^ 2 * (L * treeWrel1 L) < 2 ^ treeWoff2 L := by
    have h1 := Nat.mul_lt_mul'' hL3 hrel_lt
    rw [← Nat.pow_add] at h1
    have heq : L ^ 2 * (L * treeWrel1 L) = L ^ 3 * treeWrel1 L := by ring
    have hexp : 3 * Nat.log 2 L + 3 + (3 * Nat.log 2 L + 7) = treeWoff2 L := by
      simp only [treeWoff2_eq]; ring
    rw [heq, ← hexp]; exact h1
  exact lt_of_le_of_lt hoff_le hprod

/-- Total L2-sparse count across all `(g₁, g₂)` is at most `2 * N / (B₂ * (r - 1))`. -/
theorem treeL2PayArena_length_le {m L : ℕ} (hL : 2 ^ 26 ≤ L) (T : RootedTreeDFS m) :
    (s1L2PayListAll T L).flatten.length ≤
      (4 * (m + 1) / treeB1 L + 2) * (L * treeWrel1 L) +
      (2 * (m + 1) / L + 2) * treeWselWord L := by
  have hB2 : 0 < treeB2 L := by have := treeB2_ge hL; omega
  have hr_ge : 2 ^ 13 ≤ treeR L := treeR_ge hL
  have hB1_pos : 0 < treeB1 L := by have := treeB1_pos hL; omega
  -- Split each `s2PayChunk` length into sparse part + dense part!
  let spBits : ℕ → ℕ → ℕ := fun g₁ g₂ =>
    if s2IsSparse T L g₁ g₂ then (s2PayChunk T L g₁ g₂).length else 0
  let dnBits : ℕ → ℕ → ℕ := fun g₁ g₂ =>
    if s2IsSparse T L g₁ g₂ then 0 else (s2PayChunk T L g₁ g₂).length
  have hsplit_g1 : ∀ g₁, (s1L2PayChunk T L g₁).length ≤
      ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum +
      ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum := fun g₁ => by
    simp only [s1L2PayChunk_eq, s1L2PayList_eq]
    split_ifs
    · simp
    · rw [List.length_flatten, List.map_map]
      have hgen : ∀ l : List ℕ, (l.map (List.length ∘ s2PayChunk T L g₁)).sum =
          (l.map (spBits g₁)).sum + (l.map (dnBits g₁)).sum := by
        intro l; induction l with
        | nil => simp
        | cons x l ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          have hsp_x : spBits g₁ x =
              if s2IsSparse T L g₁ x then (s2PayChunk T L g₁ x).length else 0 := rfl
          have hdn_x : dnBits g₁ x =
              if s2IsSparse T L g₁ x then 0 else (s2PayChunk T L g₁ x).length := rfl
          rw [hsp_x, hdn_x]
          cases s2IsSparse T L g₁ x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      exact (hgen _).le
  have htot_split : (s1L2PayListAll T L).flatten.length ≤
      ((List.range (treeNG1 m L)).map fun g₁ =>
        ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum).sum +
      ((List.range (treeNG1 m L)).map fun g₁ =>
        ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum).sum := by
    simp only [s1L2PayListAll_eq]
    rw [List.length_flatten, List.map_map]
    have hgen : ∀ l : List ℕ, (l.map (List.length ∘ s1L2PayChunk T L)).sum ≤
        (l.map fun g₁ => ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum).sum +
        (l.map fun g₁ => ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons g₁ l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have := hsplit_g1 g₁; omega
    exact hgen _
  -- Dense part: each L2-dense subgroup uses exactly `treeWselWord L` bits
  have hdn_le : ((List.range (treeNG1 m L)).map fun g₁ =>
      ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum).sum ≤
      (2 * (m + 1) / L + 2) * treeWselWord L := by
    have h1 : ∀ g₁, ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum ≤
        s1NSub m L g₁ * treeWselWord L := fun g₁ => by
      have hgen : ∀ k, ((List.range k).map (dnBits g₁)).sum ≤ k * treeWselWord L := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
          have hd : dnBits g₁ k ≤ treeWselWord L := by
            simp only [dnBits, s2PayChunk_eq, treeWselWord_eq]
            split_ifs
            · exact Nat.zero_le _
            · rw [length_encodeArray, List.length_map, List.length_range]
          rw [Nat.add_mul, Nat.one_mul]; omega
      exact hgen _
    have h2 : ((List.range (treeNG1 m L)).map fun g₁ =>
        ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum).sum ≤
        ((List.range (treeNG1 m L)).map (s1NSub m L)).sum * treeWselWord L := by
      have hgen : ∀ l : List ℕ,
          (l.map fun g₁ => ((List.range (s1NSub m L g₁)).map (dnBits g₁)).sum).sum ≤
          (l.map (s1NSub m L)).sum * treeWselWord L := by
        intro l; induction l with
        | nil => simp
        | cons g₁ l ih =>
          simp only [List.map_cons, List.sum_cons]
          have := h1 g₁; rw [Nat.add_mul]; omega
      exact hgen _
    exact h2.trans (Nat.mul_le_mul_right _ (sum_s1NSub_le hL))
  -- Sparse part: count total L2-sparse subgroups `nSp2`, prove `nSp2 * (B₂ * (r - 1)) ≤ 2(m + 1)`
  let spCnt : ℕ → ℕ := fun g₁ =>
    ((List.range (s1NSub m L g₁)).filter fun g₂ => s2IsSparse T L g₁ g₂).length
  have hsp_g1_bits : ∀ g₁, ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum ≤
      spCnt g₁ * (L * treeWrel1 L) := fun g₁ => by
    dsimp only [spCnt]
    have hgen : ∀ l : List ℕ, (l.map (spBits g₁)).sum ≤
        (l.filter fun g₂ => s2IsSparse T L g₁ g₂).length * (L * treeWrel1 L) := by
      intro l; induction l with
      | nil => simp
        | cons g₂ l ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          have hsp_g : spBits g₁ g₂ =
              if s2IsSparse T L g₁ g₂ then (s2PayChunk T L g₁ g₂).length else 0 := rfl
          rw [hsp_g]
          by_cases h : s2IsSparse T L g₁ g₂ = true
          · simp only [h, ↓reduceIte, List.length_cons]
            have hlen : (s2PayChunk T L g₁ g₂).length ≤ L * treeWrel1 L := by
              simp only [s2PayChunk_eq, h, ↓reduceIte, length_encodeArray, List.length_map,
                List.length_range]
              exact Nat.mul_le_mul_right _ (by
                simp only [s2Count_eq, treeG2_eq]; exact Nat.min_le_left _ _)
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have hf : s2IsSparse T L g₁ g₂ = false := by
              cases h' : s2IsSparse T L g₁ g₂ <;> simp_all
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
    exact hgen _
  have hsp_g1_span : ∀ g₁, spCnt g₁ * (treeB2 L * (treeR L - 1)) ≤ s1Span T L g₁ := fun g₁ => by
    have h1 := count_ge_mul_le_sum (List.range (s1NSub m L g₁)) (s2Span T L g₁)
      (treeB2 L * (treeR L - 1))
    have ht := sum_range_sub_mono (fun g₂ => treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L))
      (fun g₂ => treeOpenOrEnd_mono T (by rw [Nat.add_mul, Nat.one_mul]; omega)) (s1NSub m L g₁)
    have hsum_eq : ((List.range (s1NSub m L g₁)).map (s2Span T L g₁)).sum =
        treeOpenOrEnd T (g₁ * treeG1 L + s1NSub m L g₁ * treeG2 L) -
          treeOpenOrEnd T (g₁ * treeG1 L) := by
      have hmap : (List.range (s1NSub m L g₁)).map (s2Span T L g₁) =
          (List.range (s1NSub m L g₁)).map (fun g₂ =>
            treeOpenOrEnd T (g₁ * treeG1 L + (g₂ + 1) * treeG2 L) -
              treeOpenOrEnd T (g₁ * treeG1 L + g₂ * treeG2 L)) := rfl
      rw [hmap, ht]; simp only [Nat.zero_mul, Nat.add_zero]
    have hsub_le : s1NSub m L g₁ * treeG2 L ≤ treeG1 L := by
      simp only [s1NSub_eq, s1Count_eq]
      have hG2_pos : 0 < treeG2 L := by simp only [treeG2_eq]; omega
      have h1' : min (treeG1 L) (m + 1 - g₁ * treeG1 L) + treeG2 L - 1 ≤
          L ^ 2 * treeG2 L + (treeG2 L - 1) := by
        have : treeG1 L = L ^ 2 * treeG2 L := by simp only [treeG1_eq, treeG2_eq]; ring
        have := Nat.min_le_left (treeG1 L) (m + 1 - g₁ * treeG1 L); omega
      have h2' := Nat.div_le_div_right (c := treeG2 L) h1'
      rw [Nat.mul_comm (L ^ 2), Nat.mul_add_div hG2_pos,
        Nat.div_eq_of_lt (by omega : treeG2 L - 1 < treeG2 L), Nat.add_zero] at h2'
      have h3' := Nat.mul_le_mul_right (treeG2 L) h2'
      have h4' : L ^ 2 * treeG2 L = treeG1 L := by simp only [treeG1_eq, treeG2_eq]; ring
      simpa only [Nat.add_zero, h4'] using h3'
    have htop := treeOpenOrEnd_mono T (u := g₁ * treeG1 L + s1NSub m L g₁ * treeG2 L)
      (v := (g₁ + 1) * treeG1 L) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have : treeOpenOrEnd T (g₁ * treeG1 L + s1NSub m L g₁ * treeG2 L) -
        treeOpenOrEnd T (g₁ * treeG1 L) ≤ s1Span T L g₁ := by simp only [s1Span_eq]; omega
    exact h1.trans (hsum_eq ▸ this)
  set nSp2 := ((List.range (treeNG1 m L)).map spCnt).sum
  have hnSp2_mul : nSp2 * (treeB2 L * (treeR L - 1)) ≤ 2 * (m + 1) := by
    have h1 : nSp2 * (treeB2 L * (treeR L - 1)) ≤
        ((List.range (treeNG1 m L)).map (s1Span T L)).sum := by
      dsimp only [nSp2]
      have hgen : ∀ l : List ℕ, (l.map spCnt).sum * (treeB2 L * (treeR L - 1)) ≤
          (l.map (s1Span T L)).sum := by
        intro l; induction l with
        | nil => simp
        | cons g₁ l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [Nat.add_mul]; have := hsp_g1_span g₁; omega
      exact hgen _
    have hsum : ((List.range (treeNG1 m L)).map (s1Span T L)).sum ≤ 2 * (m + 1) := by
      have ht := sum_range_sub_mono (fun g₁ => treeOpenOrEnd T (g₁ * treeG1 L))
        (fun g₁ => treeOpenOrEnd_mono T (Nat.mul_le_mul_right _ (Nat.le_succ g₁))) (treeNG1 m L)
      have hle : treeOpenOrEnd T (treeNG1 m L * treeG1 L) ≤ 2 * (m + 1) := by
        simp only [treeOpenOrEnd_eq]; split_ifs with h
        · exact (openPos_lt T ⟨_, h⟩).le
        · exact le_rfl
      have heq : (List.range (treeNG1 m L)).map (s1Span T L) =
          (List.range (treeNG1 m L)).map (fun g₁ =>
            treeOpenOrEnd T ((g₁ + 1) * treeG1 L) - treeOpenOrEnd T (g₁ * treeG1 L)) := rfl
      rw [heq, ht]; omega
    exact h1.trans hsum
  have hnSp2_le : nSp2 ≤ 4 * (m + 1) / treeB1 L + 2 := by
    have hB1_le : treeB1 L ≤ 2 * (treeB2 L * (treeR L - 1)) := by
      simp only [treeB1_eq]
      have : treeR L ≤ 2 * (treeR L - 1) := by omega
      calc treeB2 L * treeR L ≤ treeB2 L * (2 * (treeR L - 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (treeB2 L * (treeR L - 1)) := by ring
    have h2 : nSp2 * treeB1 L ≤ 4 * (m + 1) := by
      calc nSp2 * treeB1 L ≤ nSp2 * (2 * (treeB2 L * (treeR L - 1))) := Nat.mul_le_mul_left _ hB1_le
        _ = 2 * (nSp2 * (treeB2 L * (treeR L - 1))) := by ring
        _ ≤ 2 * (2 * (m + 1)) := Nat.mul_le_mul_left 2 hnSp2_mul
        _ = 4 * (m + 1) := by ring
    have h3 : nSp2 ≤ 4 * (m + 1) / treeB1 L := (Nat.le_div_iff_mul_le hB1_pos).mpr h2
    omega
  have hsp_le : ((List.range (treeNG1 m L)).map fun g₁ =>
      ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum).sum ≤
      (4 * (m + 1) / treeB1 L + 2) * (L * treeWrel1 L) := by
    have h1 : ((List.range (treeNG1 m L)).map fun g₁ =>
        ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum).sum ≤
        nSp2 * (L * treeWrel1 L) := by
      dsimp only [nSp2]
      have hgen : ∀ l : List ℕ,
          (l.map fun g₁ => ((List.range (s1NSub m L g₁)).map (spBits g₁)).sum).sum ≤
          (l.map spCnt).sum * (L * treeWrel1 L) := by
        intro l; induction l with
        | nil => simp
        | cons g₁ l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [Nat.add_mul]; have := hsp_g1_bits g₁; omega
      exact hgen _
    exact h1.trans (Nat.mul_le_mul_right _ hnSp2_le)
  exact htot_split.trans (Nat.add_le_add hsp_le hdn_le)


private theorem tree_hdr_bits_le {m L : ℕ} (hL : 2 ^ 26 ≤ L) (hm : m + 1 < 2 ^ (L + 1))
    (hL2 : L ^ 2 ≤ (m + 1) / treeR L) :
    denseHb (2 * (m + 1)) + 39 * treeWhdr L ≤ (m + 1) / treeR L := by
  have hL_ge : 1000 ≤ L := le_trans (by decide) hL
  clear hL
  have h1 : Nat.log 2 (4 * Nat.log 2 (2 * (m + 1) + 16) + 64) ≤ 2 * L := by
    have ha : Nat.log 2 (2 * (m + 1) + 16) ≤ L + 2 := by
      have hlt : 2 * (m + 1) + 16 < 2 ^ (L + 3) := by
        have hpow : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by
          calc 2 ^ (L + 3) = 2 ^ (2 + (L + 1)) := congrArg (2 ^ ·) (by omega)
            _ = 2 ^ 2 * 2 ^ (L + 1) := Nat.pow_add 2 2 _
            _ = 4 * 2 ^ (L + 1) := rfl
        have h16 : 16 ≤ 2 ^ (L + 1) :=
          le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
    have h2L' : 4 * (L + 2) + 64 < 2 ^ L := by
      have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
        calc 2 ^ L = 2 ^ (4 + (L - 4)) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ 4 * 2 ^ (L - 4) := Nat.pow_add 2 4 _
          _ = 16 * 2 ^ (L - 4) := rfl
      have := Nat.lt_two_pow_self (n := L - 4)
      omega
    have hc : 4 * Nat.log 2 (2 * (m + 1) + 16) + 64 < 2 ^ (2 * L) :=
      lt_of_lt_of_le (b := 2 ^ L) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    exact ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hc).le
  have h2 : denseHb (2 * (m + 1)) + 39 * treeWhdr L ≤ 90 * L := by
    rw [denseHb_eq]; simp only [treeWhdr_eq]; linarith only [h1, hL_ge]
  have h3 : 90 * L ≤ L ^ 2 := by nlinarith only [hL_ge]
  omega

/-- Exact bit-space bound for `encodeTreeLarge`: at most `2 * m + treeOverhead m - 1` bits,
strictly `< 2 ^ treeWhdr L` (header offsets fit), and all three select arenas fit in `treeWptr L`.
-/
theorem length_encodeTreeLarge_bounds {m : ℕ} (T : RootedTreeDFS m)
    (hL : 2 ^ 26 ≤ Nat.log 2 (m + 1)) :
    let L := Nat.log 2 (m + 1)
    ((encodeTreeLarge T L).length : ℝ) + 1 ≤ 2 * (m : ℝ) + treeOverhead m ∧
    (encodeTreeLarge T L).length < 2 ^ treeWhdr L ∧
    (s1SparseList T L).flatten.length < 2 ^ treeWptr L ∧
    (s1L2DirList T L).flatten.length < 2 ^ treeWptr L ∧
    (s1L2PayListAll T L).flatten.length < 2 ^ treeWptr L := by
  intro L
  have h2L_le : 2 ^ L ≤ m + 1 := two_pow_log_le (Nat.succ_pos m)
  have hm_lt_2L1 : m + 1 < 2 ^ (L + 1) := lt_two_pow_log_succ (m + 1)
  have hB2_ge : 2 ^ 23 ≤ treeB2 L := treeB2_ge hL
  have hr_ge : 2 ^ 13 ≤ treeR L := treeR_ge hL
  have hB1_pos : 2 ^ 36 ≤ treeB1 L := treeB1_pos hL
  have hr_sq_le : treeR L * treeR L ≤ L := treeR_sq_le L
  have hr_le_L : treeR L ≤ L := Nat.sqrt_le_self L
  have hlog_div : 32 * (Nat.log 2 L + 4) ≤ treeR L := treeLog_le_sqrt_div hL
  -- Useful lower bound `L * treeR L ≤ 16 * treeB1 L`
  have hLr_le_16B1 : L * treeR L ≤ 16 * treeB1 L := by
    simp only [treeB1_eq, treeB2_eq]
    have h1 : L ≤ 16 * (L / 8) := by omega
    calc L * treeR L ≤ 16 * (L / 8) * treeR L := Nat.mul_le_mul_right _ h1
      _ = 16 * (L / 8 * treeR L) := by ring
  -- Helper: `(m + 1) / treeB1 L * L ≤ 16 * (m + 1) / treeR L`
  have hdiv_B1_L : (m + 1) / treeB1 L * L ≤ 16 * (m + 1) / treeR L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (m + 1) / treeB1 L * treeB1 L ≤ m + 1 := Nat.div_mul_le_self _ _
    calc (m + 1) / treeB1 L * L * treeR L = (m + 1) / treeB1 L * (L * treeR L) := by ring
      _ ≤ (m + 1) / treeB1 L * (16 * treeB1 L) := Nat.mul_le_mul_left _ hLr_le_16B1
      _ = 16 * ((m + 1) / treeB1 L * treeB1 L) := by ring
      _ ≤ 16 * (m + 1) := Nat.mul_le_mul_left 16 h1
  -- Helper: `2 ^ (L / 4) * treeR L ≤ m + 1`
  have h2qL_le : 2 ^ (L / 4) * L ^ 2 ≤ m + 1 := by
    have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := lt_two_pow_log_succ L
    have hL2 : L ^ 2 < 2 ^ (2 * Nat.log 2 L + 2) := by
      have := Nat.pow_lt_pow_left hL_lt (by norm_num : 2 ≠ 0)
      rwa [← Nat.pow_mul, show (Nat.log 2 L + 1) * 2 = 2 * Nat.log 2 L + 2 by ring] at this
    have hexp : L / 4 + (2 * Nat.log 2 L + 2) ≤ L := by
      have : 4 * (2 * Nat.log 2 L + 2) ≤ L := by nlinarith only [hlog_div, hr_sq_le, hr_ge]
      omega
    calc 2 ^ (L / 4) * L ^ 2 ≤ 2 ^ (L / 4) * 2 ^ (2 * Nat.log 2 L + 2) :=
          Nat.mul_le_mul_left _ hL2.le
      _ = 2 ^ (L / 4 + (2 * Nat.log 2 L + 2)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ m + 1 := h2L_le
  have hL2_le_div : L ^ 2 ≤ (m + 1) / treeR L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : treeR L ≤ 2 ^ (L / 4) := by
      have : L < 2 ^ (L / 4) := by
        have h4 : 4 * (Nat.log 2 L + 1) ≤ L := by nlinarith only [hlog_div, hr_sq_le, hr_ge]
        have h1' : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ (L / 4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le (lt_two_pow_log_succ L) h1'
      omega
    calc L ^ 2 * treeR L ≤ L ^ 2 * 2 ^ (L / 4) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (L / 4) * L ^ 2 := by ring
      _ ≤ m + 1 := h2qL_le
  have h2qL_div : 2 ^ (L / 4) ≤ (m + 1) / treeR L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : treeR L ≤ L ^ 2 := by nlinarith only [hr_le_L, hr_ge]
    exact (Nat.mul_le_mul_left _ h1).trans h2qL_le
  -- Bound the sum of all 18 non-`pioDense` chunks + header above `2 * m` in `ℕ`!
  set K := Nat.log 2 L + 4
  have hK_pos : 4 ≤ K := by dsimp [K]; omega
  -- Helper: `2 * (m + 1) / B₁ ≤ 32 * (m + 1) / (L * r)` → bound each chunk by `C * (m + 1) * K / r`
  have hdiv_r_pos : 100 ≤ (m + 1) / treeR L := by
    have : 100 ≤ L ^ 2 := by nlinarith only [hL]
    omega
  have hN_div_B1 : 2 * (m + 1) / treeB1 L * L ≤ 32 * ((m + 1) / treeR L) + 32 := by
    have h1 : 2 * (m + 1) / treeB1 L * L ≤ 32 * (m + 1) / treeR L := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have ha : 2 * (m + 1) / treeB1 L * treeB1 L ≤ 2 * (m + 1) := Nat.div_mul_le_self _ _
      calc 2 * (m + 1) / treeB1 L * L * treeR L = 2 * (m + 1) / treeB1 L * (L * treeR L) := by ring
        _ ≤ 2 * (m + 1) / treeB1 L * (16 * treeB1 L) := Nat.mul_le_mul_left _ hLr_le_16B1
        _ = 16 * (2 * (m + 1) / treeB1 L * treeB1 L) := by ring
        _ ≤ 16 * (2 * (m + 1)) := Nat.mul_le_mul_left 16 ha
        _ = 32 * (m + 1) := by ring
    have h2 : 32 * (m + 1) / treeR L ≤ 32 * ((m + 1) / treeR L) + 32 := by
      have hdm := Nat.div_add_mod (m + 1) (treeR L)
      have hmd := Nat.mod_lt (m + 1) (by omega : 0 < treeR L)
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < treeR L)]
      nlinarith only [hdm, hmd]
    exact h1.trans h2
  have hdiv_L_le_r : (m + 1) / L ≤ (m + 1) / treeR L := Nat.div_le_div_left hr_le_L (by omega)
  have h2div_L : 2 * (m + 1) / L ≤ 2 * ((m + 1) / treeR L) + 2 := by
    have h1 : 2 * (m + 1) / L ≤ 2 * (m + 1) / treeR L := Nat.div_le_div_left hr_le_L (by omega)
    have h2 : 2 * (m + 1) / treeR L ≤ 2 * ((m + 1) / treeR L) + 2 := by
      have hdm := Nat.div_add_mod (m + 1) (treeR L)
      have hmd := Nat.mod_lt (m + 1) (by omega : 0 < treeR L)
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < treeR L)]
      nlinarith only [hdm, hmd]
    exact h1.trans h2
  -- Bound each of the 18 non-`pioDense` chunks + header!
  have hnm_le : treeNMac m L ≤ 2 * (m + 1) / treeB1 L + 1 := treeNMac_le (m := m) (L := L) hL
  have hB1_le_L2 : treeB1 L ≤ L ^ 2 := by
    have := treeB1_le_sq hL; nlinarith only [this, hr_le_L]
  -- c0 (`bpPad`): `≤ 2 * m + 2 + 2 * B₁ ≤ 2 * m + 3 * L^2`
  have hc0 : (treeBpPad T L).length ≤ 2 * m + 3 * ((m + 1) / treeR L) := by
    rw [length_treeBpPad (L := L) hL T]
    have h1 : treeNMac m L * treeB1 L ≤ 2 * (m + 1) + treeB1 L := by
      have := Nat.mul_le_mul_right (treeB1 L) hnm_le
      rw [Nat.add_mul, Nat.one_mul] at this
      have := Nat.div_mul_le_self (2 * (m + 1)) (treeB1 L); omega
    have : (treeNMac m L + 1) * treeB1 L = treeNMac m L * treeB1 L + treeB1 L := by ring
    omega
  -- c1 (`rankSuper`) & c10 (`macroExc`): `(nMac + 1) * (L + 3) ≤ 100 * ((m + 1) / r)`
  have hnm_Wpos : (treeNMac m L + 1) * treeWpos L ≤ 100 * ((m + 1) / treeR L) := by
    have h1 : treeWpos L ≤ 2 * L := by simp only [treeWpos_eq]; omega
    have h2 : (treeNMac m L + 1) * treeWpos L ≤ (2 * (m + 1) / treeB1 L + 2) * (2 * L) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : (2 * (m + 1) / treeB1 L + 2) * (2 * L) =
        2 * (2 * (m + 1) / treeB1 L * L) + 4 * L := by
      ring
    have h4 : 4 * L ≤ L ^ 2 := by nlinarith only [hL]
    omega
  -- c2 (`rankMicro`) & c11 (`macroMinWord`): `(nMac+1) * r * (2 log L + 4) ≤ 100 * K * ((m+1)/r)`
  have hnm_Wrm : (treeNMac m L + 1) * treeR L * treeWrm L ≤ 100 * K * ((m + 1) / treeR L) := by
    have hWrm : treeWrm L ≤ 2 * K := by simp only [treeWrm_eq, K]; omega
    have h1 : (treeNMac m L + 1) * treeR L ≤ 2 * (m + 1) / treeB1 L * L + 2 * L := by
      have ha : (treeNMac m L + 1) * treeR L ≤ (2 * (m + 1) / treeB1 L + 2) * L :=
        Nat.mul_le_mul (by omega) hr_le_L
      simpa only [Nat.add_mul] using ha
    have h2 : (treeNMac m L + 1) * treeR L ≤ 40 * ((m + 1) / treeR L) := by
      have : 2 * L ≤ L ^ 2 := by nlinarith only [hL]
      omega
    calc (treeNMac m L + 1) * treeR L * treeWrm L
        ≤ (40 * ((m + 1) / treeR L)) * (2 * K) := Nat.mul_le_mul h2 hWrm
      _ = 80 * K * ((m + 1) / treeR L) := by ring
      _ ≤ 100 * K * ((m + 1) / treeR L) := by nlinarith only [hK_pos, hdiv_r_pos]
  -- c3..c6 (`s1Pos`, `s1IsSp`, `s1Ptr`, `s1PayPtr`): `nG1 * (3L + 16) ≤ 10 * ((m + 1) / r)`
  have hng1_bits : treeNG1 m L * (treeWpos L + 1 + treeWptr L + treeWptr L) ≤
      10 * ((m + 1) / treeR L) := by
    have hG1_pos : 0 < treeG1 L := by simp only [treeG1_eq]; positivity
    have h1 : treeNG1 m L ≤ (m + 1) / treeG1 L + 1 := by
      simp only [treeNG1_eq]
      have ha := Nat.div_le_div_right (c := treeG1 L)
        (by omega : m + 1 + treeG1 L - 1 ≤ m + 1 + treeG1 L)
      rwa [Nat.add_div_right _ hG1_pos] at ha
    have h2 : (m + 1) / treeG1 L * (4 * L) ≤ (m + 1) / treeR L := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have ha : (m + 1) / treeG1 L * treeG1 L ≤ m + 1 := Nat.div_mul_le_self _ _
      have hb : 4 * L * treeR L ≤ treeG1 L := by
        simp only [treeG1_eq]
        have h4L : 4 * L ≤ L * L := by nlinarith only [hL]
        calc 4 * L * treeR L ≤ 4 * L * L := Nat.mul_le_mul_left _ hr_le_L
          _ ≤ (L * L) * L := Nat.mul_le_mul_right L h4L
          _ = L ^ 3 := by ring
      calc (m + 1) / treeG1 L * (4 * L) * treeR L
          = (m + 1) / treeG1 L * (4 * L * treeR L) := by ring
        _ ≤ (m + 1) / treeG1 L * treeG1 L := Nat.mul_le_mul_left _ hb
        _ ≤ m + 1 := ha
    have h3 : treeWpos L + 1 + treeWptr L + treeWptr L ≤ 4 * L := by
      simp only [treeWpos_eq, treeWptr_eq]; omega
    have h4 : 4 * L ≤ L ^ 2 := by nlinarith only [hL]
    have h5 : treeNG1 m L * (treeWpos L + 1 + treeWptr L + treeWptr L) ≤
        ((m + 1) / treeG1 L + 1) * (4 * L) := Nat.mul_le_mul h1 h3
    rw [Nat.add_mul, Nat.one_mul] at h5; omega
  -- c7 (`selL1SparseArena`): `≤ 10 * ((m + 1) / r)`
  have hc7 : (s1SparseList T L).flatten.length ≤ 10 * ((m + 1) / treeR L) := by
    have h1 := length_s1SparseArena_le hL T
    have h2 : (s1SparseList T L).flatten.length * L ≤ 4 * (m + 1) := by
      have ha : L + 3 ≤ 2 * L := by omega
      have hb : 2 * (m + 1) * (L + 3) ≤ 4 * (m + 1) * L := by
        calc 2 * (m + 1) * (L + 3) ≤ 2 * (m + 1) * (2 * L) := Nat.mul_le_mul_left _ ha
          _ = 4 * (m + 1) * L := by ring
      have hc : (s1SparseList T L).flatten.length * L * L ≤ 4 * (m + 1) * L := by
        have heq : (s1SparseList T L).flatten.length * L * L =
            (s1SparseList T L).flatten.length * L ^ 2 := by ring
        rw [heq]; exact h1.trans hb
      exact Nat.le_of_mul_le_mul_right hc (by omega)
    have h3 : (s1SparseList T L).flatten.length ≤ 4 * (m + 1) / L :=
      (Nat.le_div_iff_mul_le (by omega)).mpr h2
    have h4 : 4 * (m + 1) / L ≤ 4 * (m + 1) / treeR L := Nat.div_le_div_left hr_le_L (by omega)
    have h5 : 4 * (m + 1) / treeR L ≤ 4 * ((m + 1) / treeR L) + 4 := by
      have hdm := Nat.div_add_mod (m + 1) (treeR L)
      have hmd := Nat.mod_lt (m + 1) (by omega : 0 < treeR L)
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < treeR L)]
      nlinarith only [hdm, hmd]
    omega
  -- c8 (`selL2DirArena`): `≤ 100 * K * ((m + 1) / r)`
  have hc8 : (s1L2DirList T L).flatten.length ≤ 100 * K * ((m + 1) / treeR L) := by
    have h1 := length_s1L2DirArena_le hL T
    have h2 : treeWl2Rec L ≤ 12 * K := by
      simp only [treeWl2Rec_eq, treeWrel1_eq, treeWoff2_eq, K]; omega
    calc (s1L2DirList T L).flatten.length
        ≤ (2 * (m + 1) / L + 2) * treeWl2Rec L := h1
      _ ≤ (4 * ((m + 1) / treeR L)) * (12 * K) := Nat.mul_le_mul (by omega) h2
      _ = 48 * K * ((m + 1) / treeR L) := by ring
      _ ≤ 100 * K * ((m + 1) / treeR L) := by nlinarith only [hK_pos, hdiv_r_pos]
  -- c9 (`selL2PayArena`): `≤ 1000 * K * ((m + 1) / r)`
  have hc9 : (s1L2PayListAll T L).flatten.length ≤ 1000 * K * ((m + 1) / treeR L) := by
    have h1 : (s1L2PayListAll T L).flatten.length ≤
        (4 * (m + 1) / treeB1 L + 2) * (L * treeWrel1 L) +
          (2 * (m + 1) / L + 2) * treeWselWord L :=
      treeL2PayArena_length_le (L := L) hL T
    have hrel : treeWrel1 L ≤ 6 * K := by simp only [treeWrel1_eq, K]; omega
    have h4B1 : 4 * (m + 1) / treeB1 L * L ≤ 64 * ((m + 1) / treeR L) + 64 := by
      have ha : 4 * (m + 1) / treeB1 L * L ≤ 64 * (m + 1) / treeR L := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hb : 4 * (m + 1) / treeB1 L * treeB1 L ≤ 4 * (m + 1) := Nat.div_mul_le_self _ _
        calc 4 * (m + 1) / treeB1 L * L * treeR L
            = 4 * (m + 1) / treeB1 L * (L * treeR L) := by ring
          _ ≤ 4 * (m + 1) / treeB1 L * (16 * treeB1 L) := Nat.mul_le_mul_left _ hLr_le_16B1
          _ = 16 * (4 * (m + 1) / treeB1 L * treeB1 L) := by ring
          _ ≤ 16 * (4 * (m + 1)) := Nat.mul_le_mul_left 16 hb
          _ = 64 * (m + 1) := by ring
      have hc : 64 * (m + 1) / treeR L ≤ 64 * ((m + 1) / treeR L) + 64 := by
        have hdm := Nat.div_add_mod (m + 1) (treeR L)
        have hmd := Nat.mod_lt (m + 1) (by omega : 0 < treeR L)
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < treeR L)]
        nlinarith only [hdm, hmd]
      exact ha.trans hc
    have hpart1 : (4 * (m + 1) / treeB1 L + 2) * (L * treeWrel1 L) ≤
        800 * K * ((m + 1) / treeR L) := by
      have ha : (4 * (m + 1) / treeB1 L + 2) * L ≤ 130 * ((m + 1) / treeR L) := by
        rw [Nat.add_mul]; have : 2 * L ≤ L ^ 2 := by nlinarith only [hL]
        omega
      calc (4 * (m + 1) / treeB1 L + 2) * (L * treeWrel1 L)
          = (4 * (m + 1) / treeB1 L + 2) * L * treeWrel1 L := by ring
        _ ≤ 130 * ((m + 1) / treeR L) * (6 * K) := Nat.mul_le_mul ha hrel
        _ = 780 * K * ((m + 1) / treeR L) := by ring
        _ ≤ 800 * K * ((m + 1) / treeR L) := by nlinarith only [hK_pos, hdiv_r_pos]
    have hpart2 : (2 * (m + 1) / L + 2) * treeWselWord L ≤ 10 * K * ((m + 1) / treeR L) := by
      -- Notice `((m+1)/L) * r ≤ (m+1)/r` since `r * r ≤ L`!
      have ha : 2 * (m + 1) / L * treeR L ≤ 2 * ((m + 1) / treeR L) + 2 := by
        have hb : 2 * (m + 1) / L * treeR L ≤ 2 * (m + 1) / treeR L := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc 2 * (m + 1) / L * treeR L * treeR L
              = 2 * (m + 1) / L * (treeR L * treeR L) := by ring
            _ ≤ 2 * (m + 1) / L * L := Nat.mul_le_mul_left _ hr_sq_le
            _ ≤ 2 * (m + 1) := Nat.div_mul_le_self _ _
        have hc : 2 * (m + 1) / treeR L ≤ 2 * ((m + 1) / treeR L) + 2 := by
          have hdm := Nat.div_add_mod (m + 1) (treeR L)
          have hmd := Nat.mod_lt (m + 1) (by omega : 0 < treeR L)
          rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < treeR L)]
          nlinarith only [hdm, hmd]
        exact hb.trans hc
      have hb : (2 * (m + 1) / L + 2) * treeR L ≤ 6 * ((m + 1) / treeR L) := by
        rw [Nat.add_mul]; have : 2 * treeR L ≤ L ^ 2 := by nlinarith only [hr_le_L, hL]
        omega
      have hwcum : treeWcum L ≤ K := by simp only [treeWcum_eq, K]; omega
      calc (2 * (m + 1) / L + 2) * treeWselWord L
          = (2 * (m + 1) / L + 2) * treeR L * treeWcum L := by simp only [treeWselWord_eq]; ring
        _ ≤ 6 * ((m + 1) / treeR L) * K := Nat.mul_le_mul hb hwcum
        _ = 6 * K * ((m + 1) / treeR L) := by ring
        _ ≤ 10 * K * ((m + 1) / treeR L) := by nlinarith only [hK_pos, hdiv_r_pos]
    have h810 : 800 * K * ((m + 1) / treeR L) + 10 * K * ((m + 1) / treeR L) ≤
        1000 * K * ((m + 1) / treeR L) := by nlinarith only [hK_pos, hdiv_r_pos]
    omega
  -- c13 (`pioTarget`): `popcount (isMacroPio) * (L + 3) ≤ 200 * ((m + 1) / r)`
  have hpio_pop : popcount (isMacroPio T (treeB1 L)) ≤ 2 * treeNMac m L :=
    popcount_isMacroPio_le (B₁ := treeB1 L) T (by have := treeB1_pos hL; omega)
  have hc13 : popcount (isMacroPio T (treeB1 L)) * treeWpos L ≤ 200 * ((m + 1) / treeR L) := by
    have h1 := Nat.mul_le_mul_right (treeWpos L) hpio_pop
    have h2 : 2 * treeNMac m L * treeWpos L ≤ 2 * ((treeNMac m L + 1) * treeWpos L) := by
      have : treeNMac m L ≤ treeNMac m L + 1 := Nat.le_succ _
      nlinarith only [this]
    omega
  -- Header bits (`denseHb (2*(m+1)) + 39 * (2*L + 8)`) ≤ `90 * L ≤ L ^ 2 ≤ (m + 1) / r`
  have hhdr_bits : denseHb (2 * (m + 1)) + 39 * treeWhdr L ≤ (m + 1) / treeR L :=
    tree_hdr_bits_le hL hm_lt_2L1 hL2_le_div
  -- Sum of all 18 non-`pioDense` chunks + header + 1 ≤ `2 * m + 2000 * K * ((m + 1) / r)`
  have hnonPio_le :
      (encodeTreeLarge T L).length + 1 -
          (encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L))).length ≤
      2 * m + 2000 * K * ((m + 1) / treeR L) := by
    simp only [encodeTreeLarge_eq, treeLargeChunks_eq]
    simp only [List.length_append, length_encodeNat, length_encodeArray, length_treeLargeHeader,
      List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_map, List.length_range, Nat.add_zero]
    rw [← List.length_flatten (L := s1SparseList T L),
      ← List.length_flatten (L := s1L2DirList T L),
      ← List.length_flatten (L := s1L2PayListAll T L)]
    have ht1 : (popPrefixTbl L).length ≤ 2 ^ (L / 4) := length_popPrefixTbl_le hL
    have ht2 : (selChildTbl L).length ≤ 2 ^ (L / 4) := length_selChildTbl_le hL
    have ht3 : (selLeafTbl L).length ≤ 2 ^ (L / 4) := length_selLeafTbl_le hL
    have ht4 : (lastLtTbl L).length ≤ 2 ^ (L / 4) := length_lastLtTbl_le hL
    have ht5 : (bwdLeafTbl L).length ≤ 2 ^ (L / 4) := length_bwdLeafTbl_le hL
    have hrm_len : (treeRankMicro T L).length = (treeNMac m L + 1) * treeR L := by
      simp [treeRankMicro_eq]
    have hrs_len : (treeRankSuper T L).length = treeNMac m L + 1 := by simp [treeRankSuper_eq]
    have hme_len : (treeMacroExc T L).length = treeNMac m L + 1 := by simp [treeMacroExc_eq]
    have hs1p_len : (treeS1Ptr T L).length = treeNG1 m L := by simp [treeS1Ptr_eq]
    have hs1pp_len : (treeS1PayPtr T L).length = treeNG1 m L := by simp [treeS1PayPtr_eq]
    have hpt_len : (treePioTarget T L).length = popcount (isMacroPio T (treeB1 L)) := by
      simp [treePioTarget_eq]
    have hmw_len := length_treeMacroMinWords T L
    have hmw_le : treeNMac m L * treeWminWord L ≤ (treeNMac m L + 1) * treeR L * treeWrm L := by
      simp only [treeWminWord_eq, treeWexc_eq, treeWrm_eq]
      have : treeNMac m L ≤ treeNMac m L + 1 := Nat.le_succ _
      calc treeNMac m L * (treeR L * (2 * Nat.log 2 L + 4))
          = treeNMac m L * treeR L * (2 * Nat.log 2 L + 4) := by ring
        _ ≤ (treeNMac m L + 1) * treeR L * (2 * Nat.log 2 L + 4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    rw [hrm_len, hrs_len, hme_len, hs1p_len, hs1pp_len, hpt_len, hmw_len]
    have hs1_sum : treeNG1 m L * treeWpos L + treeNG1 m L * 1 + treeNG1 m L * treeWptr L +
        treeNG1 m L * treeWptr L =
        treeNG1 m L * (treeWpos L + 1 + treeWptr L + treeWptr L) := by ring
    have hcomb :
        3 * ((m + 1) / treeR L) + 100 * ((m + 1) / treeR L) + 100 * K * ((m + 1) / treeR L) +
          10 * ((m + 1) / treeR L) + 10 * ((m + 1) / treeR L) + 100 * K * ((m + 1) / treeR L) +
          1000 * K * ((m + 1) / treeR L) + 100 * ((m + 1) / treeR L) +
          100 * K * ((m + 1) / treeR L) + 200 * ((m + 1) / treeR L) +
          5 * ((m + 1) / treeR L) + ((m + 1) / treeR L) + 1 ≤
          2000 * K * ((m + 1) / treeR L) := by
      nlinarith only [hK_pos, hdiv_r_pos]
    omega
  -- Now bound `pioDense = encodeDense (2 * (m + 1)) (isMacroPio ...)` via `dense_bitvector_exists`
  set p := popcount (isMacroPio T (treeB1 L))
  have hp_le_N : p ≤ 2 * (m + 1) := by
    rw [show p = popcount (isMacroPio T (treeB1 L)) from rfl, popcount_eq_card_filter]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hN_le18 : 2 * (m + 1) ≤ 2 * (m + 1) * (Nat.log 2 (2 * (m + 1)) + 2) ^ 18 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hpio_dense := (dense_bitvector_exists (M_ref := 2 * (m + 1)) (isMacroPio T (treeB1 L))
    hp_le_N le_rfl hN_le18).1
  -- Elementary `log₂ C(N, p) ≤ p * log₂ N ≤ p * (L + 2) ≤ 200 * ((m + 1) / r)`!
  have hlog_choose : Real.logb 2 (Nat.choose (2 * (m + 1)) p : ℝ) ≤
      (200 * ((m + 1) / treeR L : ℕ) : ℝ) := by
    have hch_le : Nat.choose (2 * (m + 1)) p ≤ (2 ^ (L + 2)) ^ p := by
      have h1 : Nat.choose (2 * (m + 1)) p ≤ (2 * (m + 1)) ^ p := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
      have h2 : 2 * (m + 1) ≤ 2 ^ (L + 2) := by
        have : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      exact h1.trans (Nat.pow_le_pow_left h2 p)
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * (m + 1)) p : ℝ) := by
      exact_mod_cast Nat.choose_pos hp_le_N
    have hpow_eq : ((2 ^ (L + 2)) ^ p : ℝ) = (2 : ℝ) ^ ((L + 2) * p) := by
      rw [← pow_mul]
    have h1 : Real.logb 2 (Nat.choose (2 * (m + 1)) p : ℝ) ≤ ((L + 2) * p : ℝ) := by
      calc Real.logb 2 (Nat.choose (2 * (m + 1)) p : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ ((L + 2) * p)) := by
            apply Real.logb_le_logb_of_le (by norm_num) hch_pos
            rw [← hpow_eq]; exact_mod_cast hch_le
        _ = ((L + 2) * p : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
            push_cast; ring
    have h2 : (L + 2) * p ≤ 200 * ((m + 1) / treeR L) := by
      have ha : (L + 2) * p ≤ p * treeWpos L := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left p (by simp only [treeWpos_eq]; omega)
      exact ha.trans hc13
    have h2R : (((L + 2) * p : ℕ) : ℝ) ≤ ((200 * ((m + 1) / treeR L) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2R
    exact h1.trans h2R
  -- Convert `2200 * K * ((m+1) / r)` into `≤ 10⁶ * (m+1) * (log₂(log₂(2(m+1)) + 4))² / √(L+4)`
  have hlog2N_ge : L ≤ Nat.log 2 (2 * (m + 1)) := Nat.log_mono_right (by omega)
  have hsqrt_le : Real.sqrt ((L : ℝ) + 4) ≤ 2 * (treeR L : ℝ) := by
    have h1 : (L : ℝ) + 4 ≤ 4 * ((treeR L : ℝ) ^ 2) := by
      have hsq : L < (treeR L + 1) * (treeR L + 1) := Nat.lt_succ_sqrt L
      have hnat : L + 4 ≤ 4 * (treeR L * treeR L) := by nlinarith only [hsq, hr_ge]
      exact_mod_cast (by simpa [sq] using hnat : L + 4 ≤ 4 * treeR L ^ 2)
    calc Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt (4 * (treeR L : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 2 * (treeR L : ℝ) := by
          rw [show (4 : ℝ) * (treeR L : ℝ) ^ 2 = (2 * (treeR L : ℝ)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  have hK_le_log2 : (K : ℝ) ≤ 2 * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 := by
    have hlg_ge : (26 : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
      have h1 : (2 : ℝ) ^ (26 : ℕ) ≤ (L : ℝ) + 4 := by
        have : 2 ^ 26 ≤ L + 4 := by omega
        exact_mod_cast this
      calc (26 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (26 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        _ ≤ Real.logb 2 ((L : ℝ) + 4) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    have hlg_mono : Real.logb 2 ((L : ℝ) + 4) ≤
        Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by exact_mod_cast (by omega : L + 4 ≤ Nat.log 2 (2 * (m + 1)) + 4))
    have hnat_log : (Nat.log 2 L : ℝ) ≤ Real.logb 2 ((L : ℝ) + 4) := by
      have h1 := nat_log_le_logb_two L (by omega)
      exact h1.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
    dsimp only [K]
    push_cast
    nlinarith only [hlg_ge, hlg_mono, hnat_log]
  have hterm_le :
      2200 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) ≤
        1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4) := by
    have hdiv_r : (((m + 1) / treeR L : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / (treeR L : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (treeR L : ℝ))]
      exact_mod_cast Nat.div_mul_le_self (m + 1) (treeR L)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((L : ℝ) + 4) := by positivity
    have hr_pos : (0 : ℝ) < (treeR L : ℝ) := by positivity
    have hinv : ((m : ℝ) + 1) / (treeR L : ℝ) ≤ 2 * ((m : ℝ) + 1) / Real.sqrt ((L : ℝ) + 4) := by
      rw [div_le_div_iff₀ hr_pos hsqrt_pos]
      nlinarith only [hsqrt_le]
    have h1 : 2200 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) ≤
        2200 * (2 * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2) *
          (2 * ((m : ℝ) + 1) / Real.sqrt ((L : ℝ) + 4)) := by
      have hdiv_le := hdiv_r.trans hinv
      have hb : (0 : ℝ) ≤ (((m + 1) / treeR L : ℕ) : ℝ) := by positivity
      calc 2200 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ)
          = 2200 * ((K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ)) := by ring
        _ ≤ 2200 * ((2 * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2) *
              (2 * ((m : ℝ) + 1) / Real.sqrt ((L : ℝ) + 4))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul hK_le_log2 hdiv_le hb (by positivity)
        _ = 2200 * (2 * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2) *
              (2 * ((m : ℝ) + 1) / Real.sqrt ((L : ℝ) + 4)) := by ring
    have hpos_rhs : (0 : ℝ) ≤ ((m : ℝ) + 1) *
        (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((L : ℝ) + 4) := by positivity
    have hrhs_eq : 1000000 * ((m : ℝ) + 1) *
        (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 / Real.sqrt ((L : ℝ) + 4) =
        1000000 * (((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4)) := by ring
    have hlhs_eq : 2200 * (2 * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2) *
        (2 * ((m : ℝ) + 1) / Real.sqrt ((L : ℝ) + 4)) =
        8800 * (((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4)) := by ring
    linarith
  have hpio_ov :
      1000000 * ((2 * (m + 1) : ℕ) : ℝ) *
        (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4) ≤
      2000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
        Real.sqrt ((L : ℝ) + 4) := by
    have hs1 : Real.sqrt ((L : ℝ) + 4) ≤ Real.sqrt ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L + 4 ≤ Nat.log 2 (2 * (m + 1)) + 4))
    have hnum : 1000000 * ((2 * (m + 1) : ℕ) : ℝ) *
        (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 =
        2000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 := by
      push_cast; ring
    rw [hnum]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs1
  have htot_real : ((encodeTreeLarge T L).length : ℝ) + 1 ≤ 2 * (m : ℝ) + treeOverhead m := by
    have hsub_le : (encodeTreeLarge T L).length + 1 ≤
        2 * m + 2000 * K * ((m + 1) / treeR L) +
          (encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L))).length := by omega
    have hsub_real : ((encodeTreeLarge T L).length : ℝ) + 1 ≤
        2 * (m : ℝ) + 2000 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) +
          ((encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L))).length : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hsub_le
      push_cast at h; exact h
    have h200_le : 200 * (((m + 1) / treeR L : ℕ) : ℝ) ≤
        200 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) := by
      have hnat : 200 * ((m + 1) / treeR L) ≤ 200 * K * ((m + 1) / treeR L) := by
        nlinarith only [hK_pos, hdiv_r_pos]
      have h := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at h; exact h
    have hsc_nonneg : (0 : ℝ) ≤ (treeSmallConst : ℝ) := Nat.cast_nonneg _
    have hL_eq_R : (Nat.log 2 (m + 1) : ℝ) = (L : ℝ) := rfl
    have hp_eq : popcount (isMacroPio T (treeB1 L)) = p := rfl
    rw [hp_eq] at hpio_dense
    have hsumK : 2000 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) +
        200 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) =
        2200 * (K : ℝ) * (((m + 1) / treeR L : ℕ) : ℝ) := by ring
    have hsum3 :
        1000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4) +
        2000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4) =
        3000000 * ((m : ℝ) + 1) * (Real.logb 2 ((Nat.log 2 (2 * (m + 1)) : ℝ) + 4)) ^ 2 /
          Real.sqrt ((L : ℝ) + 4) := by ring
    simp only [treeOverhead_eq]
    rw [hL_eq_R]
    linarith [hsub_real, hpio_dense, hlog_choose, h200_le, hterm_le, hpio_ov, hsc_nonneg,
      hsumK, hsum3]
  have h1000_lt_ptr : 1000 * K * ((m + 1) / treeR L) < 2 ^ treeWptr L := by
    have hK_le : 32 * K ≤ treeR L := hlog_div
    have hmul : 1000 * K * ((m + 1) / treeR L) ≤ 32 * (m + 1) := by
      have ha : 32 * (1000 * K * ((m + 1) / treeR L)) ≤ 32 * (32 * (m + 1)) := by
        have hdiv := Nat.div_mul_le_self (m + 1) (treeR L)
        have hb : 1000 * (32 * K) * ((m + 1) / treeR L) ≤
            1000 * treeR L * ((m + 1) / treeR L) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hK_le)
        calc 32 * (1000 * K * ((m + 1) / treeR L))
            = 1000 * (32 * K) * ((m + 1) / treeR L) := by ring
          _ ≤ 1000 * treeR L * ((m + 1) / treeR L) := hb
          _ = 1000 * ((m + 1) / treeR L * treeR L) := by ring
          _ ≤ 1000 * (m + 1) := Nat.mul_le_mul_left 1000 hdiv
          _ ≤ 32 * (32 * (m + 1)) := by omega
      omega
    have hpow : 2 ^ treeWptr L = 32 * 2 ^ (L + 1) := by
      simp only [treeWptr_eq]; rw [show L + 6 = 5 + (L + 1) by omega, Nat.pow_add]
    omega
  have hpio_lt : (encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L))).length <
      2 ^ (2 * L + 4) := by
    have hN_log_ge : denseThresholdL ≤ Nat.log 2 (2 * (m + 1)) := by
      rw [denseThresholdL_eq]; exact hL.trans hlog2N_ge
    have hN_log_le : Nat.log 2 (2 * (m + 1)) ≤ L + 1 := by
      have hlt : 2 * (m + 1) < 2 ^ (L + 2) := by rw [Nat.pow_succ, Nat.mul_comm]; omega
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
    have hsmF : denseIsSmall (2 * (m + 1)) (2 * (m + 1)) = false := by
      cases h : denseIsSmall (2 * (m + 1)) (2 * (m + 1))
      · rfl
      · exfalso
        rcases (denseIsSmall_eq_true_iff _ _).mp h with h0 | h0 | hlt
        · omega
        · omega
        · omega
    rw [encodeDense_of_large _ hsmF]
    have h1 := length_encodeDenseLarge_lt_two_pow_B_ptr (M_ref := 2 * (m + 1))
      (isMacroPio T (treeB1 L)) hN_log_ge (by omega) hp_le_N le_rfl hN_le18
    have h2 : (mkDenseParams (Nat.log 2 (2 * (m + 1)))).B_ptr ≤ 2 * Nat.log 2 (2 * (m + 1)) :=
      B_ptr_le_two_L hN_log_ge
    have h3 : 2 ^ (mkDenseParams (Nat.log 2 (2 * (m + 1)))).B_ptr ≤ 2 ^ (2 * L + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlen_hdr : (encodeTreeLarge T L).length < 2 ^ treeWhdr L := by
    have h1 : (encodeTreeLarge T L).length ≤
        2 * m + 2000 * K * ((m + 1) / treeR L) +
          (encodeDense (2 * (m + 1)) (isMacroPio T (treeB1 L))).length := by omega
    have h2 : 2 * m + 2000 * K * ((m + 1) / treeR L) < 2 ^ (L + 8) := by
      have hp1 : 2 ^ (L + 8) = 4 * 2 ^ treeWptr L := by
        simp only [treeWptr_eq]; rw [show L + 8 = 2 + (L + 6) by omega, Nat.pow_add]
      have hp2 : 2 * m < 2 ^ treeWptr L := by
        simp only [treeWptr_eq]; rw [show L + 6 = 5 + (L + 1) by omega, Nat.pow_add]; omega
      have h2000 : 2000 * K * ((m + 1) / treeR L) = 2 * (1000 * K * ((m + 1) / treeR L)) := by ring
      omega
    have h3 : 2 ^ (L + 8) ≤ 2 ^ (2 * L + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ treeWhdr L = 16 * 2 ^ (2 * L + 4) := by
      simp only [treeWhdr_eq]; rw [show 2 * L + 8 = 4 + (2 * L + 4) by omega, Nat.pow_add]
    omega
  have h10_le : 10 * ((m + 1) / treeR L) ≤ 1000 * K * ((m + 1) / treeR L) := by
    nlinarith only [hK_pos, hdiv_r_pos]
  have h100_le : 100 * K * ((m + 1) / treeR L) ≤ 1000 * K * ((m + 1) / treeR L) := by
    nlinarith only [hK_pos, hdiv_r_pos]
  exact ⟨htot_real, hlen_hdr, by omega, by omega, by omega⟩

/-- The `treeOverhead m` term is `o(m)` as `m → ∞`. -/
theorem treeOverhead_sublinear :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → treeOverhead m ≤ ε * (m : ℝ) := by
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (12 * 3000000 * 64 / ε)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 * ((treeSmallConst : ℝ) + (denseSmallConst : ℝ)) / ε)
  set K := max (max K₁ K₂) 16
  set M₀ := max (2 ^ (K ^ 4)) K
  refine ⟨M₀, fun m hm => ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm_ge_pow : 2 ^ (K ^ 4) ≤ m := (le_max_left _ _).trans hm
  have hm_ge_K : K ≤ m := (le_max_right _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_ge : K ^ 4 ≤ Nat.log 2 (m + 1) :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hlog_2 : Nat.log 2 (2 * (m + 1)) ≤ Nat.log 2 (m + 1) + 1 := by
    have hlt : 2 * (m + 1) < 2 ^ (Nat.log 2 (m + 1) + 2) := by
      have := lt_two_pow_log_succ (m + 1)
      rw [Nat.pow_succ, Nat.mul_comm]; omega
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt)
  set x : ℝ := (Nat.log 2 (2 * (m + 1)) : ℝ) + 4
  have hx_ge : (1 : ℝ) ≤ x := by
    dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * (m + 1)))]
  have hx_ge_K4 : (K : ℝ) ^ 4 ≤ x := by
    have h1 : K ^ 4 ≤ Nat.log 2 (2 * (m + 1)) + 4 := by
      have := Nat.log_mono_right (b := 2) (by omega : m + 1 ≤ 2 * (m + 1))
      omega
    dsimp only [x]; exact_mod_cast h1
  have hsqrt_cmp : Real.sqrt x ≤ 2 * Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by
    have h1 : x ≤ 4 * ((Nat.log 2 (m + 1) : ℝ) + 4) := by
      dsimp only [x]; have : (Nat.log 2 (2 * (m + 1)) : ℝ) ≤ (Nat.log 2 (m + 1) : ℝ) + 1 := by
        exact_mod_cast hlog_2
      linarith
    calc Real.sqrt x ≤ Real.sqrt (4 * ((Nat.log 2 (m + 1) : ℝ) + 4)) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hfourth : (K : ℝ) ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : (K : ℝ) ^ 2 ≤ Real.sqrt x := by
      calc (K : ℝ) ^ 2 = Real.sqrt (((K : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt ((K : ℝ) ^ 4) := by ring_nf
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_ge_K4
    calc (K : ℝ) = Real.sqrt ((K : ℝ) ^ 2) := (Real.sqrt_sq hK_pos.le).symm
      _ ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt h1
  have hfrac : (Real.logb 2 x) ^ 2 / Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ 128 / (K : ℝ) := by
    have h1 := logb_sq_div_sqrt_le_div_fourth_root hx_ge
    have h2 : 64 / Real.sqrt (Real.sqrt x) ≤ 64 / (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hK_pos hfourth
    have h3 : (Real.logb 2 x) ^ 2 / Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤
        2 * ((Real.logb 2 x) ^ 2 / Real.sqrt x) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ (Real.logb 2 x) ^ 2 := sq_nonneg _
      nlinarith only [hsqrt_cmp, hnn]
    have h4 : 2 * (64 / (K : ℝ)) = 128 / (K : ℝ) := by ring
    linarith
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hterm1 : 3000000 * ((m : ℝ) + 1) * (Real.logb 2 x) ^ 2 /
      Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) ≤ (ε / 2) * (m : ℝ) := by
    have hK1_le : 12 * 3000000 * 64 / ε ≤ (K : ℝ) :=
      le_trans hK₁.le (by exact_mod_cast (le_trans (le_max_left K₁ K₂) (le_max_left _ 16)))
    have h128 : 3000000 * 2 * (128 / (K : ℝ)) ≤ ε / 2 := by
      have hmul := (div_le_iff₀ hε).mp hK1_le
      rw [show (3000000 : ℝ) * 2 * (128 / (K : ℝ)) = 3000000 * 256 / (K : ℝ) by ring,
        div_le_iff₀ hK_pos]
      linarith
    have hnn : 0 ≤ (Real.logb 2 x) ^ 2 / Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4) := by positivity
    calc 3000000 * ((m : ℝ) + 1) * (Real.logb 2 x) ^ 2 / Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)
        = 3000000 * ((m : ℝ) + 1) *
            ((Real.logb 2 x) ^ 2 / Real.sqrt ((Nat.log 2 (m + 1) : ℝ) + 4)) := by ring
      _ ≤ 3000000 * (2 * (m : ℝ)) * (128 / (K : ℝ)) := by
          apply mul_le_mul (by linarith) hfrac hnn (by positivity)
      _ = (3000000 * 2 * (128 / (K : ℝ))) * (m : ℝ) := by ring
      _ ≤ (ε / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right h128 hm_pos.le
  have hterm2 : (treeSmallConst : ℝ) + (denseSmallConst : ℝ) ≤ (ε / 2) * (m : ℝ) := by
    have hK2_le : 2 * ((treeSmallConst : ℝ) + (denseSmallConst : ℝ)) / ε ≤ (K : ℝ) :=
      le_trans hK₂.le (by exact_mod_cast (le_trans (le_max_right K₁ K₂) (le_max_left _ 16)))
    have hmK : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_K
    have hmul := (div_le_iff₀ hε).mp hK2_le
    nlinarith only [hmul, hmK, hε]
  simp only [treeOverhead_eq]
  linarith

end Papers.arxiv_1811_01248
