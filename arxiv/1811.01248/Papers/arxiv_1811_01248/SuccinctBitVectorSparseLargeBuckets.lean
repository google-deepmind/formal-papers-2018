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

public import Papers.arxiv_1811_01248.SuccinctBitVectorSparseLargeAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Popcount Sparse Regime: Bucket Decomposition and Low-Bit Encoding (Lemma 2)

This module constructs the bucket decomposition (`SparseBucketDecomp`) and the unary-top / low-bit
storage (`SparseLowData`) with full `select` recovery invariants for the large-popcount sparse
regime of Lemma 2 (`lemma:rrr`, `main.tex:171-174`).

## Main definitions

* `Papers.arxiv_1811_01248.SparseBucketDecomp`: bucket split `(q, M, H, cExt, st, cOf)` and
  structural invariants.
* `Papers.arxiv_1811_01248.SparseLowData`: big-bucket indicator, unary-top bits, low-bit arrays,
  and cumulative directory arrays with verified `select` recovery.

## Main results

* `Papers.arxiv_1811_01248.exists_sparseBucketDecomp`: existence of the bucket decomposition.
* `Papers.arxiv_1811_01248.exists_sparseLowData`: existence of the low-bit and unary-top data.
-/

public section

namespace Papers.arxiv_1811_01248

/-- Bucket decomposition `(q, M, m', H, cExt, st, cOf)` for a large-popcount sparse bitvector. -/
structure SparseBucketDecomp {n : ℕ} (f : Fin n → Bool) where
  /-- Low-bit shift width `q` (bucket width `2 ^ q`). -/
  q : ℕ
  /-- Number of high-order buckets `M = ⌈n / 2 ^ q⌉`. -/
  M : ℕ
  /-- High-order occupancy bitvector `H : Fin M → Bool` marking non-empty buckets. -/
  H : Fin M → Bool
  /-- Number of non-empty buckets `m' = popcount H`. -/
  m' : ℕ
  /-- Unary prefix-sum indicator `cExt` of non-empty bucket sizes (length `m + 1`). -/
  cExt : List Bool
  hq_ge : 26 ≤ q
  hmK2q_le : popcount f * (Nat.log 2 (popcount f) + 2) ^ 17 * 2 ^ q ≤ n
  hn_le_M2q : n ≤ M * 2 ^ q
  hM2q_lt : M * 2 ^ q < n + 2 ^ q
  hM_le_18 : M ≤ popcount f * (Nat.log 2 (popcount f) + 2) ^ 18
  hm_le_M : popcount f ≤ M
  hm'_eq : popcount H = m'
  hm'_pos : 1 ≤ m'
  hm'_le_m : m' ≤ popcount f
  hcExt_len : cExt.length = popcount f + 1
  hcExt_cnt : cExt.count true = m' + 1
  hx_lt_n : ∀ i < popcount f, selPos f (i + 1) < n
  hh_lt_M : ∀ i < popcount f, selPos f (i + 1) / 2 ^ q < M
  hx_strict : ∀ i j, i < j → j < popcount f → selPos f (i + 1) < selPos f (j + 1)
  hH_true_iff : ∀ b (hb : b < M), H ⟨b, hb⟩ = true ↔ ∃ i < popcount f, selPos f (i + 1) / 2 ^ q = b
  hst_0 : selPos (listToFinBoolNE cExt) 1 = 0
  hst_strict : ∀ r < m',
    selPos (listToFinBoolNE cExt) (r + 1) < selPos (listToFinBoolNE cExt) (r + 2)
  hst_le_m : ∀ r ≤ m', selPos (listToFinBoolNE cExt) (r + 1) ≤ popcount f
  hst_lt_m : ∀ r < m', selPos (listToFinBoolNE cExt) (r + 1) < popcount f
  hrk_cExt_eq : ∀ i < popcount f,
    rank1 (listToFinBoolNE cExt) i = rank1 H (selPos f (i + 1) / 2 ^ q)
  hselH_eq : ∀ i < popcount f,
    selPos H (rank1 H (selPos f (i + 1) / 2 ^ q)) = selPos f (i + 1) / 2 ^ q
  hmem_bucket_iff : ∀ i < popcount f, ∀ r < m',
    (selPos (listToFinBoolNE cExt) (r + 1) ≤ i ∧ i < selPos (listToFinBoolNE cExt) (r + 2)) ↔
      rank1 (listToFinBoolNE cExt) i = r + 1
  hcOf_pos : ∀ r < m',
    1 ≤ selPos (listToFinBoolNE cExt) (r + 2) - selPos (listToFinBoolNE cExt) (r + 1)
  hsum_cOf : ((List.range m').map fun r =>
    selPos (listToFinBoolNE cExt) (r + 2) - selPos (listToFinBoolNE cExt) (r + 1)).sum = popcount f
  hcOf_le_2q : ∀ r < m',
    selPos (listToFinBoolNE cExt) (r + 2) - selPos (listToFinBoolNE cExt) (r + 1) ≤ 2 ^ q

/-- Existence of the bucket decomposition for any large-popcount sparse bitvector. -/
theorem exists_sparseBucketDecomp {n : ℕ} (f : Fin n → Bool)
    (hm_large : denseThresholdL ≤ Nat.log 2 (popcount f))
    (hn_gt : popcount f * (Nat.log 2 (popcount f) + 2) ^ 18 < n) :
    Nonempty (SparseBucketDecomp f) := by
  classical
  set m := popcount f
  set L := Nat.log 2 m
  have hL : 2 ^ 26 ≤ L := by rwa [denseThresholdL_eq] at hm_large
  have hm_pos : 1 ≤ m := by
    by_contra h; have h0 : m = 0 := by omega
    have hL0 : L = 0 := by simp [L, h0]
    omega
  have hm_ge_pow : 2 ^ L ≤ m := two_pow_log_le hm_pos
  have hm_lt_pow : m < 2 ^ (L + 1) := lt_two_pow_log_succ m
  have hm_ge_big : 2 ^ 26 ≤ m := (Nat.le_of_lt Nat.lt_two_pow_self).trans hm_ge_pow |>.trans' hL
  set K := (L + 2) ^ 17
  have hK_pos : 1 ≤ K := Nat.one_le_pow 17 _ (by omega)
  have hmK_pos : 0 < m * K := Nat.mul_pos hm_pos hK_pos
  have hdiv_ge : L + 2 ≤ n / (m * K) := by
    rw [Nat.le_div_iff_mul_le hmK_pos]
    have hpow : m * K * (L + 2) = m * (L + 2) ^ 18 := by
      dsimp [K]; rw [Nat.mul_assoc, ← Nat.pow_succ]
    have hcomm : (L + 2) * (m * K) = m * K * (L + 2) := Nat.mul_comm _ _
    omega
  set q := Nat.log 2 (n / (m * K))
  have hq_ge : 26 ≤ q := by
    have h1 : 2 ^ 26 ≤ n / (m * K) := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1
  have h2q_le_div : 2 ^ q ≤ n / (m * K) := two_pow_log_le (by omega)
  have hdiv_lt_2q1 : n / (m * K) < 2 ^ (q + 1) := lt_two_pow_log_succ _
  have hmK2q_le : m * K * 2 ^ q ≤ n := by
    have := (Nat.le_div_iff_mul_le hmK_pos).mp h2q_le_div
    rwa [Nat.mul_comm] at this
  have hn_lt_2mK2q : n < 2 * (m * K) * 2 ^ q := by
    have h1 : n / (m * K) + 1 ≤ 2 ^ (q + 1) := hdiv_lt_2q1
    have h2 : n < (n / (m * K) + 1) * (m * K) := by
      have := Nat.div_add_mod n (m * K)
      have := Nat.mod_lt n hmK_pos
      nlinarith
    have h3 : (n / (m * K) + 1) * (m * K) ≤ 2 ^ (q + 1) * (m * K) :=
      Nat.mul_le_mul_right _ h1
    have h4 : 2 ^ (q + 1) * (m * K) = 2 * (m * K) * 2 ^ q := by rw [Nat.pow_succ]; ring
    omega
  have h2q_pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  set M := (n + 2 ^ q - 1) / 2 ^ q
  have hn_le_M2q : n ≤ M * 2 ^ q := by
    have h1 : M * 2 ^ q + (n + 2 ^ q - 1) % 2 ^ q = n + 2 ^ q - 1 := by
      have := Nat.div_add_mod (n + 2 ^ q - 1) (2 ^ q); rwa [Nat.mul_comm] at this
    have h2 : (n + 2 ^ q - 1) % 2 ^ q < 2 ^ q := Nat.mod_lt _ h2q_pos
    omega
  have hM2q_lt : M * 2 ^ q < n + 2 ^ q := by
    have h1 : M * 2 ^ q ≤ n + 2 ^ q - 1 := Nat.div_mul_le_self _ _
    omega
  have hM_ge_mK : m * K ≤ M :=
    Nat.le_of_mul_le_mul_right (hmK2q_le.trans hn_le_M2q) h2q_pos
  have hM_le_2mK : M ≤ 2 * m * K := by
    have h1 : M * 2 ^ q < (2 * m * K + 1) * 2 ^ q := by
      have : (2 * m * K + 1) * 2 ^ q = 2 * (m * K) * 2 ^ q + 2 ^ q := by ring
      omega
    have h2 : M < 2 * m * K + 1 := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hM_le_18 : M ≤ m * (L + 2) ^ 18 := by
    have h1 : 2 * m * K ≤ m * (L + 2) ^ 18 := by
      have hpow : m * (L + 2) ^ 18 = (L + 2) * (m * K) := by
        dsimp [K]; rw [Nat.pow_succ]; ring
      rw [hpow, show 2 * m * K = 2 * (m * K) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hM_le_2mK.trans h1
  have hm_le_M : m ≤ M := (Nat.le_mul_of_pos_right m hK_pos).trans hM_ge_mK
  -- Sorted 1-positions `xOf i = selPos f (i + 1)` and bucket indices `hOf i = xOf i / 2^q`
  let xOf : ℕ → ℕ := fun i => selPos f (i + 1)
  let hOf : ℕ → ℕ := fun i => xOf i / 2 ^ q
  let lOf : ℕ → ℕ := fun i => xOf i % 2 ^ q
  have hx_lt_n : ∀ i < m, xOf i < n := fun i hi => selPos_lt f (by omega) (by omega)
  have hh_lt_M : ∀ i < m, hOf i < M := fun i hi => by
    have h1 := hx_lt_n i hi
    exact (Nat.div_lt_iff_lt_mul h2q_pos).mpr (lt_of_lt_of_le h1 hn_le_M2q)
  have hx_strict : ∀ i j, i < j → j < m → xOf i < xOf j := fun i j hij hj =>
    selPos_strictMono f (by omega) (by omega) (by omega)
  have hh_mono : ∀ i j, i ≤ j → j < m → hOf i ≤ hOf j := fun i j hij hj => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact Nat.div_le_div_right (hx_strict i j hlt hj).le
  -- Nonempty bucket bitmap `H : Fin M → Bool`
  let H : Fin M → Bool := fun b => decide (∃ i < m, hOf i = b.1)
  set m' := popcount H
  -- Bucket-start indicator `cExt` (length `m + 1`, sentinel `cExt[m] = true`)
  let cExt : List Bool :=
    ((List.range m).map fun i => decide (i = 0 ∨ hOf i ≠ hOf (i - 1))) ++ [true]
  have hcExt_len : cExt.length = m + 1 := by simp [cExt]
  have hcExt_get : ∀ i (hi : i < m),
      cExt[i]'(by omega) = decide (i = 0 ∨ hOf i ≠ hOf (i - 1)) := by
    intro i hi
    dsimp only [cExt]
    rw [List.getElem_append_left (by simp [hi])]; simp
  have hcExt_last : cExt[m]'(by omega) = true := by
    simp [cExt]
  -- Key bijection between `true`s in `cExt.take m` and nonempty buckets in `H`
  have hH_true_iff : ∀ b (hb : b < M), H ⟨b, hb⟩ = true ↔ ∃ i < m, hOf i = b := by
    intro b hb; simp [H]
  -- `(cExt.take (i + 1)).count true = rank1 H (hOf i)` for ALL `i < m`!
  have hrank_cExt_eq_rank_H : ∀ i < m,
      (cExt.take (i + 1)).count true = rank1 H (hOf i) := by
    intro i hi
    induction i with
    | zero =>
      have h0 : (cExt.take 1).count true = 1 := by
        rw [list_count_true_take_succ cExt (by omega), List.take_zero, List.count_nil,
          hcExt_get 0 hi]; simp
      have hH0 : rank1 H (hOf 0) = 1 := by
        have htrue : H ⟨hOf 0, hh_lt_M 0 hi⟩ = true := (hH_true_iff _ _).mpr ⟨0, hi, rfl⟩
        have hnone : ∀ b : Fin M, b.1 < hOf 0 → H b = false := by
          intro b hb; simp only [H, decide_eq_false_iff_not]; push Not
          intro j hj; have := hh_mono 0 j (Nat.zero_le j) hj; omega
        rw [rank1_eq_card_filter]
        have hfilt : (Finset.univ.filter fun b : Fin M => b.1 ≤ hOf 0 ∧ H b = true) =
            {⟨hOf 0, hh_lt_M 0 hi⟩} := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨hle, hbT⟩
            by_contra hne
            have hlt : b.1 < hOf 0 := lt_of_le_of_ne hle (fun he => hne (Fin.ext he))
            have := hnone b hlt; simp [this] at hbT
          · intro heq; subst heq; exact ⟨le_rfl, htrue⟩
        rw [hfilt, Finset.card_singleton]
      rw [h0, hH0]
    | succ k ih =>
      have hk : k < m := by omega
      rw [list_count_true_take_succ cExt (by omega), ih hk, hcExt_get (k + 1) hi]
      have hle : hOf k ≤ hOf (k + 1) := hh_mono k (k + 1) (by omega) hi
      by_cases heq : hOf (k + 1) = hOf k
      · simp [heq]
      · have hlt : hOf k < hOf (k + 1) := lt_of_le_of_ne hle (Ne.symm heq)
        simp only [Nat.add_sub_cancel, show (k + 1 = 0 ∨ hOf (k + 1) ≠ hOf k) from Or.inr heq,
          decide_true, ↓reduceIte]
        -- No nonempty bucket strictly between `hOf k` and `hOf (k + 1)`
        have hgap : ∀ b : Fin M, hOf k < b.1 → b.1 < hOf (k + 1) → H b = false := by
          intro b h1 h2; simp only [H, decide_eq_false_iff_not]; push Not
          intro j hj
          by_cases hjk : j ≤ k
          · have := hh_mono j k hjk hk; omega
          · have := hh_mono (k + 1) j (by omega) hj; omega
        have htrue : H ⟨hOf (k + 1), hh_lt_M (k + 1) hi⟩ = true :=
          (hH_true_iff _ _).mpr ⟨k + 1, hi, rfl⟩
        rw [rank1_eq_card_filter, rank1_eq_card_filter]
        have hfilt : (Finset.univ.filter fun b : Fin M => b.1 ≤ hOf (k + 1) ∧ H b = true) =
            insert ⟨hOf (k + 1), hh_lt_M (k + 1) hi⟩
              (Finset.univ.filter fun b : Fin M => b.1 ≤ hOf k ∧ H b = true) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hle', hbT⟩
            by_cases hbe : b.1 = hOf (k + 1)
            · exact Or.inl (Fin.ext hbe)
            · right; refine ⟨?_, hbT⟩
              by_contra hgt; push Not at hgt
              have := hgap b hgt (lt_of_le_of_ne hle' hbe); simp [this] at hbT
          · intro hcase; rcases hcase with rfl | ⟨hle', hbT⟩
            · exact ⟨le_rfl, htrue⟩
            · exact ⟨hle'.trans hlt.le, hbT⟩
        rw [hfilt, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
  -- `cExt.count true = m' + 1` and `1 ≤ m' ≤ m`
  have hm'_eq_rank_last : rank1 H (hOf (m - 1)) = m' := by
    dsimp only [m']; rw [popcount_eq_card_filter, rank1_eq_card_filter]
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hbT
    obtain ⟨j, hj, hjb⟩ := (hH_true_iff b.1 b.2).mp hbT
    rw [← hjb]; exact hh_mono j (m - 1) (by omega) (by omega)
  have hcExt_take_m : (cExt.take m).count true = m' := by
    have h1 := hrank_cExt_eq_rank_H (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, hm'_eq_rank_last] at h1
    exact h1
  have hcExt_cnt : cExt.count true = m' + 1 := by
    have h1 : cExt = cExt.take (m + 1) := by rw [List.take_of_length_le (by omega)]
    rw [h1, list_count_true_take_succ cExt (by omega), hcExt_last, hcExt_take_m]; simp
  have hm'_pos : 1 ≤ m' := by
    have h0 := hrank_cExt_eq_rank_H 0 hm_pos
    have h1 : rank1 H (hOf 0) ≤ m' := rank1_le_popcount H (hOf 0)
    rw [list_count_true_take_succ cExt (by omega), List.take_zero, List.count_nil,
      hcExt_get 0 hm_pos] at h0
    simp at h0; omega
  have hm'_le_m : m' ≤ m := by
    rw [← hcExt_take_m]; exact (List.count_le_length).trans (by simp)
  -- Helper function `st r = selPos (listToFinBoolNE cExt) (r + 1)` for `r ≤ m'`
  let st : ℕ → ℕ := fun r => selPos (listToFinBoolNE cExt) (r + 1)
  have hcExt_pop : popcount (listToFinBoolNE cExt) = m' + 1 := by
    rw [popcount_listToFinBoolNE, hcExt_cnt]
  have hst_m' : st m' = m := by
    dsimp only [st]
    exact selPos_listToFinBoolNE cExt (by omega) hcExt_last (by omega)
  have hst_0 : st 0 = 0 := by
    dsimp only [st]
    exact selPos_listToFinBoolNE cExt (by omega) (by rw [hcExt_get 0 hm_pos]; simp) (by simp)
  have hst_strict : ∀ r < m', st r < st (r + 1) := fun r hr =>
    selPos_strictMono (listToFinBoolNE cExt) (by omega) (by omega) (by rw [hcExt_pop]; omega)
  have hst_le_m : ∀ r ≤ m', st r ≤ m := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact hst_m'.le
    · rw [← hst_m']
      exact (selPos_strictMono (listToFinBoolNE cExt) (by omega) (by omega) hcExt_pop.ge).le
  have hst_lt_m : ∀ r < m', st r < m := by
    intro r hr
    rw [← hst_m']
    exact selPos_strictMono (listToFinBoolNE cExt) (by omega) (by omega) hcExt_pop.ge
  -- For every `i < m`, `r1 := rank1 (listToFinBoolNE cExt) i` satisfies `st (r1 - 1) ≤ i < st r1`
  -- and `selPos H r1 = hOf i`!
  have hrk_cExt_eq : ∀ i < m, rank1 (listToFinBoolNE cExt) i = rank1 H (hOf i) := by
    intro i hi
    rw [rank1_listToFinBoolNE cExt (by omega), hrank_cExt_eq_rank_H i hi]
  have hselH_eq : ∀ i < m, selPos H (rank1 H (hOf i)) = hOf i := by
    intro i hi
    have hH_t : H ⟨hOf i, hh_lt_M i hi⟩ = true := (hH_true_iff _ _).mpr ⟨i, hi, rfl⟩
    have hr1 : 1 ≤ rank1 H (hOf i) := rank1_pos_of_true H hH_t
    have hr2 : rank1 H (hOf i) ≤ m' := rank1_le_popcount H (hOf i)
    have hs1 : select1 H (rank1 H (hOf i)) = some ⟨hOf i, hh_lt_M i hi⟩ :=
      (select1_eq_some_iff H _ _).mpr ⟨hH_t, rfl⟩
    have hs2 := select1_eq_some_selPos H hr1 hr2
    exact congrArg Fin.val (Option.some.inj (hs2.symm.trans hs1))
  have hmem_bucket_iff : ∀ i < m, ∀ r < m',
      (st r ≤ i ∧ i < st (r + 1)) ↔ rank1 (listToFinBoolNE cExt) i = r + 1 := by
    intro i hi r hr
    have h1 : rank1 (listToFinBoolNE cExt) (st r) = r + 1 := by
      have hs := (select1_eq_some_iff (listToFinBoolNE cExt) (r + 1)
        ⟨st r, selPos_lt _ (by omega) (by rw [hcExt_pop]; omega)⟩).mp
        (select1_eq_some_selPos _ (by omega) (by rw [hcExt_pop]; omega))
      exact hs.2
    have h2 : rank1 (listToFinBoolNE cExt) (st (r + 1)) = r + 2 := by
      have hs := (select1_eq_some_iff (listToFinBoolNE cExt) (r + 2)
        ⟨st (r + 1), selPos_lt _ (by omega) (by rw [hcExt_pop]; omega)⟩).mp
        (select1_eq_some_selPos _ (by omega) (by rw [hcExt_pop]; omega))
      exact hs.2
    have hc_st1 : cExt[st (r + 1)]'(by have := hst_le_m (r + 1) (by omega); omega) = true := by
      have hs := (select1_eq_some_iff (listToFinBoolNE cExt) (r + 2)
        ⟨st (r + 1), selPos_lt _ (by omega) (by rw [hcExt_pop]; omega)⟩).mp
        (select1_eq_some_selPos _ (by omega) (by rw [hcExt_pop]; omega))
      have hlen_c : st (r + 1) < cExt.length := by have := hst_le_m (r + 1) (by omega); omega
      rw [listToFinBoolNE_apply hlen_c] at hs; exact hs.1
    constructor
    · intro ⟨hge, hlt⟩
      have hlo : r + 1 ≤ rank1 (listToFinBoolNE cExt) i := h1 ▸ rank1_mono _ hge
      have hhi : rank1 (listToFinBoolNE cExt) i ≤ r + 1 := by
        have hlen1 : st (r + 1) < cExt.length := by have := hst_le_m (r + 1) (by omega); omega
        have hstep : (cExt.take (st (r + 1) + 1)).count true =
            (cExt.take (st (r + 1))).count true + 1 := by
          rw [list_count_true_take_succ cExt hlen1, hc_st1]; simp
        have hrk2 : (cExt.take (st (r + 1) + 1)).count true = r + 2 := by
          rw [← rank1_listToFinBoolNE cExt hlen1]; exact h2
        have htk_le : (cExt.take (i + 1)).count true ≤ (cExt.take (st (r + 1))).count true := by
          have hsub : cExt.take (st (r + 1)) =
              cExt.take (i + 1) ++ (cExt.drop (i + 1)).take (st (r + 1) - (i + 1)) := by
            rw [← List.take_add, show i + 1 + (st (r + 1) - (i + 1)) = st (r + 1) by omega]
          rw [hsub, List.count_append]; omega
        rw [rank1_listToFinBoolNE cExt (by omega)]; omega
      omega
    · intro heq
      constructor
      · by_contra hlt; push Not at hlt
        have hc_str : cExt[st r]'(by have := hst_lt_m r hr; omega) = true := by
          have hs := (select1_eq_some_iff (listToFinBoolNE cExt) (r + 1)
            ⟨st r, selPos_lt _ (by omega) (by rw [hcExt_pop]; omega)⟩).mp
            (select1_eq_some_selPos _ (by omega) (by rw [hcExt_pop]; omega))
          have hlen_c : st r < cExt.length := by have := hst_lt_m r hr; omega
          rw [listToFinBoolNE_apply hlen_c] at hs; exact hs.1
        have hstep : (cExt.take (st r + 1)).count true = (cExt.take (st r)).count true + 1 := by
          rw [list_count_true_take_succ cExt (by have := hst_lt_m r hr; omega), hc_str]; simp
        have hrk1 : (cExt.take (st r + 1)).count true = r + 1 := by
          rw [← rank1_listToFinBoolNE cExt (by have := hst_lt_m r hr; omega)]; exact h1
        have htk_le : (cExt.take (i + 1)).count true ≤ (cExt.take (st r)).count true := by
          have hsub : cExt.take (st r) =
              cExt.take (i + 1) ++ (cExt.drop (i + 1)).take (st r - (i + 1)) := by
            rw [← List.take_add, show i + 1 + (st r - (i + 1)) = st r by omega]
          rw [hsub, List.count_append]; omega
        rw [rank1_listToFinBoolNE cExt (by omega)] at heq; omega
      · by_contra hge; push Not at hge
        have hlo : r + 2 ≤ rank1 (listToFinBoolNE cExt) i := h2 ▸ rank1_mono _ hge
        omega
  -- Bucket sizes `cOf r = st (r + 1) - st r` and bucket-id `bOf r = selPos H (r + 1)`
  let cOf : ℕ → ℕ := fun r => st (r + 1) - st r
  have hcOf_pos : ∀ r < m', 1 ≤ cOf r := fun r hr => by
    dsimp only [cOf]; have := hst_strict r hr; omega
  have hsum_cOf : ((List.range m').map cOf).sum = m := by
    have := sum_range_sub_start m' st (fun r hr => (hst_strict r hr).le)
    rw [hst_0, hst_m'] at this; omega
  have hcOf_le_2q : ∀ r < m', cOf r ≤ 2 ^ q := by
    intro r hr
    have hlo : st r < m := hst_lt_m r hr
    have hhi : st (r + 1) - 1 < m := by
      have := hst_le_m (r + 1) (by omega); have := hst_strict r hr; omega
    have hsame : hOf (st r) = hOf (st (r + 1) - 1) := by
      have h1 := (hmem_bucket_iff (st r) hlo r hr).mp ⟨le_rfl, hst_strict r hr⟩
      have h2 := (hmem_bucket_iff (st (r + 1) - 1) hhi r hr).mp
        ⟨by have := hst_strict r hr; omega,
        by have := hst_strict r hr; omega⟩
      rw [hrk_cExt_eq _ hlo] at h1; rw [hrk_cExt_eq _ hhi] at h2
      have hs1 := hselH_eq (st r) hlo; have hs2 := hselH_eq (st (r + 1) - 1) hhi
      rw [h1] at hs1; rw [h2] at hs2; exact hs1.symm.trans hs2
    -- `xOf (st r + δ)` is strictly increasing for `δ < cOf r`, all in same bucket!
    have hdiff : ∀ δ < cOf r, xOf (st r) + δ ≤ xOf (st r + δ) := by
      intro δ hδ; induction δ with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hx_strict (st r + k) (st r + k + 1) (by omega)
          (by have := hst_le_m (r + 1) (by omega); dsimp only [cOf] at hδ; omega)
        rw [← Nat.add_assoc (st r) k 1]; omega
    have hlast := hdiff (cOf r - 1) (by have := hcOf_pos r hr; omega)
    rw [show st r + (cOf r - 1) = st (r + 1) - 1 by dsimp [cOf]; have := hst_strict r hr; omega]
      at hlast
    have hdiv1 := Nat.div_add_mod (xOf (st r)) (2 ^ q)
    have hdiv2 := Nat.div_add_mod (xOf (st (r + 1) - 1)) (2 ^ q)
    have hmod2 := Nat.mod_lt (xOf (st (r + 1) - 1)) h2q_pos
    dsimp only [hOf] at hsame
    rw [hsame] at hdiv1; omega
  exact ⟨{
    q := q, M := M, H := H, m' := m', cExt := cExt,
    hq_ge := hq_ge, hmK2q_le := hmK2q_le, hn_le_M2q := hn_le_M2q, hM2q_lt := hM2q_lt,
    hM_le_18 := hM_le_18, hm_le_M := hm_le_M, hm'_eq := rfl, hm'_pos := hm'_pos,
    hm'_le_m := hm'_le_m, hcExt_len := hcExt_len, hcExt_cnt := hcExt_cnt,
    hx_lt_n := hx_lt_n, hh_lt_M := hh_lt_M, hx_strict := hx_strict, hH_true_iff := hH_true_iff,
    hst_0 := hst_0, hst_strict := hst_strict, hst_le_m := hst_le_m, hst_lt_m := hst_lt_m,
    hrk_cExt_eq := hrk_cExt_eq, hselH_eq := hselH_eq, hmem_bucket_iff := hmem_bucket_iff,
    hcOf_pos := hcOf_pos, hsum_cOf := hsum_cOf, hcOf_le_2q := hcOf_le_2q }⟩

/-- Low-bit, unary-top, and big-bucket directory data built on top of `SparseBucketDecomp`. -/
structure SparseLowData {n : ℕ} (f : Fin n → Bool) (B : SparseBucketDecomp f) where
  /-- Indicator bitvector marking big buckets (`size ≥ L ^ 2`). -/
  isBig : List Bool
  /-- Ordered list of non-empty bucket indices classified as big. -/
  bigBuckets : List ℕ
  /-- Prefix count of elements stored in big buckets before each big bucket. -/
  bigPrefCount : List ℕ
  /-- Cumulative low-bit savings from big buckets before each big bucket. -/
  bigSaved : List ℕ
  /-- Bit offset inside `uBig` for each big bucket's unary-top stream. -/
  bigUOff : List ℕ
  /-- Saved top-bit count `j` for each big bucket. -/
  bigJ : List ℕ
  /-- Concatenated unary-top bitvector for all big buckets. -/
  uBig : List Bool
  /-- Concatenated `q`-bit low-part array for all non-big buckets. -/
  nonBigLow : List Bool
  /-- Concatenated `(q - j)`-bit low-part stream for all big buckets. -/
  bigLow : List Bool
  hisBig_def : isBig = (List.range B.m').map fun r =>
    decide ((Nat.log 2 (popcount f)) ^ 2 ≤
      selPos (listToFinBoolNE B.cExt) (r + 2) - selPos (listToFinBoolNE B.cExt) (r + 1))
  hbigBuckets_def : bigBuckets = (List.range B.m').filter fun r =>
    decide ((Nat.log 2 (popcount f)) ^ 2 ≤
      selPos (listToFinBoolNE B.cExt) (r + 2) - selPos (listToFinBoolNE B.cExt) (r + 1))
  hisBig_len : isBig.length = B.m'
  hnBig_eq : isBig.count true = bigBuckets.length
  hbig_elem_le : (bigBuckets.map fun r =>
    selPos (listToFinBoolNE B.cExt) (r + 2) - selPos (listToFinBoolNE B.cExt) (r + 1)).sum ≤
    popcount f
  hnBig_L2_le : isBig.count true * (Nat.log 2 (popcount f)) ^ 2 ≤ popcount f
  hju_le_q : ∀ r < B.m',
    Nat.log 2 (selPos (listToFinBoolNE B.cExt) (r + 2) -
      selPos (listToFinBoolNE B.cExt) (r + 1)) ≤ B.q
  hju_le_L : ∀ r < B.m',
    Nat.log 2 (selPos (listToFinBoolNE B.cExt) (r + 2) -
      selPos (listToFinBoolNE B.cExt) (r + 1)) ≤ Nat.log 2 (popcount f)
  huBig_len_le : uBig.length ≤ 2 * (bigBuckets.map fun r =>
    selPos (listToFinBoolNE B.cExt) (r + 2) - selPos (listToFinBoolNE B.cExt) (r + 1)).sum
  huBig_len_le_2m : uBig.length ≤ 2 * popcount f
  hbigPref_len : bigPrefCount.length = isBig.count true + 1
  hbigSaved_len : bigSaved.length = isBig.count true
  hbigUOff_len : bigUOff.length = isBig.count true
  hbigJ_len : bigJ.length = isBig.count true
  hbigPref_le : ∀ x ∈ bigPrefCount, x ≤ popcount f
  hbigSaved_le : ∀ x ∈ bigSaved, x ≤ popcount f * Nat.log 2 (popcount f)
  hbigUOff_le : ∀ x ∈ bigUOff, x ≤ 2 * popcount f
  hbigJ_le : ∀ x ∈ bigJ, x ≤ Nat.log 2 (popcount f) ∧ x ≤ B.q
  hlow_cancel : nonBigLow.length + bigLow.length +
    (bigBuckets.map fun r =>
      (selPos (listToFinBoolNE B.cExt) (r + 2) - selPos (listToFinBoolNE B.cExt) (r + 1)) *
        (Nat.log 2 (selPos (listToFinBoolNE B.cExt) (r + 2) -
          selPos (listToFinBoolNE B.cExt) (r + 1)) + 1)).sum =
    popcount f * B.q + (bigBuckets.map fun r =>
      selPos (listToFinBoolNE B.cExt) (r + 2) - selPos (listToFinBoolNE B.cExt) (r + 1)).sum
  hselect : ∀ i (_hi : i < popcount f),
    1 ≤ rank1 (listToFinBoolNE B.cExt) i ∧
    rank1 (listToFinBoolNE B.cExt) i ≤ B.m' ∧
    selPos B.H (rank1 (listToFinBoolNE B.cExt) i) = selPos f (i + 1) / 2 ^ B.q ∧
    selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i) ≤ i ∧
    i < selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i + 1) ∧
    selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i + 1) ≤ popcount f ∧
    (selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i + 1) -
        selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i) <
        (Nat.log 2 (popcount f)) ^ 2 →
      ∃ hrk : rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE B.cExt) i - 1) <
          bigPrefCount.length,
        bigPrefCount[rank1 (listToFinBoolNE isBig)
            (rank1 (listToFinBoolNE B.cExt) i - 1)]'hrk ≤ i ∧
        (i - bigPrefCount[rank1 (listToFinBoolNE isBig)
            (rank1 (listToFinBoolNE B.cExt) i - 1)]'hrk) * B.q + B.q ≤ nonBigLow.length ∧
        readBits nonBigLow ((i - bigPrefCount[rank1 (listToFinBoolNE isBig)
            (rank1 (listToFinBoolNE B.cExt) i - 1)]'hrk) * B.q) B.q =
          selPos f (i + 1) % 2 ^ B.q) ∧
    ((Nat.log 2 (popcount f)) ^ 2 ≤
        selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i + 1) -
        selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i) →
      1 ≤ rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE B.cExt) i - 1) ∧
      ∃ hu : rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE B.cExt) i - 1) - 1 <
          isBig.count true,
        let u := rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE B.cExt) i - 1) - 1
        let δ := i - selPos (listToFinBoolNE B.cExt) (rank1 (listToFinBoolNE B.cExt) i)
        let pref := bigPrefCount[u]'(by omega)
        let saved := bigSaved[u]'(by omega)
        let uOff := bigUOff[u]'(by omega)
        let ju := bigJ[u]'(by omega)
        pref + δ + 1 ≤ popcount (listToFinBoolNE uBig) ∧
        uOff + δ ≤ selPos (listToFinBoolNE uBig) (pref + δ + 1) ∧
        selPos (listToFinBoolNE uBig) (pref + δ + 1) - (uOff + δ) < 2 ^ ju ∧
        saved ≤ pref * B.q ∧
        (pref * B.q - saved) + δ * (B.q - ju) + (B.q - ju) ≤ bigLow.length ∧
        (selPos (listToFinBoolNE uBig) (pref + δ + 1) - (uOff + δ)) * 2 ^ (B.q - ju) +
          readBits bigLow ((pref * B.q - saved) + δ * (B.q - ju)) (B.q - ju) =
          selPos f (i + 1) % 2 ^ B.q)

/-- The sum of a nonnegative function over a prefix `l.take t` is at most the sum over `l`. -/
theorem list_sum_take_le {α : Type*} (l : List α) (t : ℕ) (f : α → ℕ) :
    ((l.take t).map f).sum ≤ (l.map f).sum := by
  have h : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
  conv_rhs => rw [h]
  rw [List.map_append, List.sum_append]
  omega

/-- The sum over `l.take t` plus `f l[t]` is at most the sum over `l`. -/
theorem list_sum_take_add_le {α : Type*} (l : List α) {t : ℕ} (ht : t < l.length)
    (f : α → ℕ) : ((l.take t).map f).sum + f l[t] ≤ (l.map f).sum := by
  have h : l = l.take t ++ l[t] :: l.drop (t + 1) := by
    have h1 := List.take_append_getElem ht
    have h2 := List.take_append_drop (t + 1) l
    rw [← h1, List.append_assoc, List.singleton_append] at h2
    exact h2.symm
  conv_rhs => rw [h]
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- Construction of `SparseLowData` with verified low-bit length and `select` invariants. -/
theorem exists_sparseLowData {n : ℕ} (f : Fin n → Bool) (B : SparseBucketDecomp f) :
    Nonempty (SparseLowData f B) := by
  set m := popcount f
  set L := Nat.log 2 m
  set q := B.q
  set M := B.M
  set m' := B.m'
  set H := B.H
  set cExt := B.cExt
  let xOf : ℕ → ℕ := fun i => selPos f (i + 1)
  let hOf : ℕ → ℕ := fun i => xOf i / 2 ^ q
  let lOf : ℕ → ℕ := fun i => xOf i % 2 ^ q
  let st : ℕ → ℕ := fun r => selPos (listToFinBoolNE cExt) (r + 1)
  let cOf : ℕ → ℕ := fun r => st (r + 1) - st r
  have h2q_pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hh_lt_M : ∀ i < m, hOf i < M := B.hh_lt_M
  have hx_strict : ∀ i j, i < j → j < m → xOf i < xOf j := B.hx_strict
  have hH_true_iff : ∀ b (hb : b < M), H ⟨b, hb⟩ = true ↔ ∃ i < m, hOf i = b := B.hH_true_iff
  have hm'_eq : popcount H = m' := B.hm'_eq
  have hst_0 : st 0 = 0 := B.hst_0
  have hst_strict : ∀ r < m', st r < st (r + 1) := B.hst_strict
  have hst_le_m : ∀ r ≤ m', st r ≤ m := B.hst_le_m
  have hrk_cExt_eq : ∀ i < m, rank1 (listToFinBoolNE cExt) i = rank1 H (hOf i) := B.hrk_cExt_eq
  have hselH_eq : ∀ i < m, selPos H (rank1 H (hOf i)) = hOf i := B.hselH_eq
  have hmem_bucket_iff : ∀ i < m, ∀ r < m',
      (st r ≤ i ∧ i < st (r + 1)) ↔ rank1 (listToFinBoolNE cExt) i = r + 1 := B.hmem_bucket_iff
  have hcOf_pos : ∀ r < m', 1 ≤ cOf r := B.hcOf_pos
  have hsum_cOf : ((List.range m').map cOf).sum = m := B.hsum_cOf
  have hcOf_le_2q : ∀ r < m', cOf r ≤ 2 ^ q := B.hcOf_le_2q
  -- Big-bucket indicator `isBig` and list `bigBuckets`
  let isBig : List Bool := (List.range m').map fun r => decide (L ^ 2 ≤ cOf r)
  have hisBig_len : isBig.length = m' := by simp [isBig]
  let bigBuckets : List ℕ := (List.range m').filter fun r => decide (L ^ 2 ≤ cOf r)
  have hnBig_eq : isBig.count true = bigBuckets.length := count_true_map_range m' _
  set nBig := isBig.count true
  have hbig_elem_le : ((bigBuckets.map cOf).sum) ≤ m := by
    rw [← hsum_cOf]; exact list_sum_filter_le _ _ _
  have hnBig_L2_le : nBig * L ^ 2 ≤ m := by
    have h1 : bigBuckets.length * L ^ 2 ≤ (bigBuckets.map cOf).sum :=
      sum_map_ge_mul bigBuckets cOf (L ^ 2) (fun r hr => by
        rw [List.mem_filter] at hr; exact of_decide_eq_true hr.2)
    rw [hnBig_eq]; exact h1.trans hbig_elem_le
  -- Cumulative arrays for big buckets
  let bigPrefCount : List ℕ := (List.range (nBig + 1)).map fun u =>
    ((bigBuckets.take u).map cOf).sum
  let bigSaved : List ℕ := (List.range nBig).map fun u =>
    ((bigBuckets.take u).map fun r => cOf r * Nat.log 2 (cOf r)).sum
  let uChunk : ℕ → List Bool := fun r =>
    let ju := Nat.log 2 (cOf r)
    unaryMonotone (2 ^ ju) ((List.range (cOf r)).map fun δ => lOf (st r + δ) / 2 ^ (q - ju))
  let bigUOff : List ℕ := (List.range nBig).map fun u =>
    ((bigBuckets.take u).map fun r => (uChunk r).length).sum
  let bigJ : List ℕ := bigBuckets.map fun r => Nat.log 2 (cOf r)
  let uBig : List Bool := (bigBuckets.map uChunk).flatten
  -- `nonBigLow`: `q`-bit low parts of all elements in non-big buckets
  let nonBigLowChunk : ℕ → List Bool := fun r =>
    if cOf r < L ^ 2 then
      encodeArray q ((List.range (cOf r)).map fun δ => lOf (st r + δ))
    else []
  let nonBigLow : List Bool := ((List.range m').map nonBigLowChunk).flatten
  -- `bigLow`: `(q - j_u)`-bit bottom parts of all elements in big buckets
  let bigLowChunk : ℕ → List Bool := fun r =>
    let ju := Nat.log 2 (cOf r)
    encodeArray (q - ju) ((List.range (cOf r)).map fun δ => lOf (st r + δ) % 2 ^ (q - ju))
  let bigLow : List Bool := (bigBuckets.map bigLowChunk).flatten
  -- Key properties of `uChunk r` for every `r < m'`
  have hju_le_q : ∀ r < m', Nat.log 2 (cOf r) ≤ q := fun r hr => by
    have h1 := hcOf_le_2q r hr
    have h2 : Nat.log 2 (cOf r) ≤ Nat.log 2 (2 ^ q) := Nat.log_mono_right h1
    rwa [Nat.log_pow (by norm_num)] at h2
  have hju_le_L : ∀ r < m', Nat.log 2 (cOf r) ≤ L := fun r hr => by
    have h1 : cOf r ≤ m := by have := hst_le_m (r + 1) (by omega); dsimp [cOf]; omega
    exact Nat.log_mono_right h1
  have huChunk_vals_lt : ∀ r < m',
      ∀ v ∈ (List.range (cOf r)).map (fun δ => lOf (st r + δ) / 2 ^ (q - Nat.log 2 (cOf r))),
        v < 2 ^ Nat.log 2 (cOf r) := by
    intro r hr v hv
    rw [List.mem_map] at hv; obtain ⟨δ, _, rfl⟩ := hv
    have hj := hju_le_q r hr
    rw [Nat.div_lt_iff_lt_mul Nat.one_le_two_pow, ← Nat.pow_add, Nat.add_sub_cancel' hj]
    exact Nat.mod_lt _ h2q_pos
  have huChunk_vals_sort : ∀ r < m',
      ((List.range (cOf r)).map fun δ =>
        lOf (st r + δ) / 2 ^ (q - Nat.log 2 (cOf r))).Pairwise (· ≤ ·) := by
    intro r hr
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_map, List.length_range] at ha hb
    simp only [List.getElem_map, List.getElem_range]
    apply Nat.div_le_div_right
    have ha_m : st r + a < m := by have := hst_le_m (r + 1) (by omega); dsimp [cOf] at ha; omega
    have hb_m : st r + b < m := by have := hst_le_m (r + 1) (by omega); dsimp [cOf] at hb; omega
    have hlt_x : xOf (st r + a) < xOf (st r + b) := hx_strict _ _ (by omega) hb_m
    have hha : hOf (st r + a) = selPos H (r + 1) := by
      have h1 := (hmem_bucket_iff (st r + a) ha_m r hr).mp
        ⟨by omega, by dsimp [cOf] at ha; omega⟩
      rw [hrk_cExt_eq _ ha_m] at h1
      have hs := hselH_eq (st r + a) ha_m; exact (h1 ▸ hs).symm
    have hhb : hOf (st r + b) = selPos H (r + 1) := by
      have h1 := (hmem_bucket_iff (st r + b) hb_m r hr).mp
        ⟨by omega, by dsimp [cOf] at hb; omega⟩
      rw [hrk_cExt_eq _ hb_m] at h1
      have hs := hselH_eq (st r + b) hb_m; exact (h1 ▸ hs).symm
    have hsame : xOf (st r + a) / 2 ^ q = xOf (st r + b) / 2 ^ q := hha.trans hhb.symm
    have hd1 := Nat.div_add_mod (xOf (st r + a)) (2 ^ q)
    have hd2 := Nat.div_add_mod (xOf (st r + b)) (2 ^ q)
    rw [hsame] at hd1; dsimp only [lOf]; omega
  have huChunk_len : ∀ r < m', (uChunk r).length = cOf r + 2 ^ Nat.log 2 (cOf r) := by
    intro r hr
    dsimp only [uChunk]
    rw [length_unaryMonotone (huChunk_vals_lt r hr), List.length_map, List.length_range]
  have huChunk_len_le : ∀ r < m', (uChunk r).length ≤ 2 * cOf r := by
    intro r hr
    rw [huChunk_len r hr]
    have := two_pow_log_le (hcOf_pos r hr)
    omega
  have huChunk_cnt : ∀ r < m', (uChunk r).count true = cOf r := by
    intro r hr
    dsimp only [uChunk]
    rw [count_unaryMonotone (huChunk_vals_lt r hr), List.length_map, List.length_range]
  have huBig_len_le : uBig.length ≤ 2 * (bigBuckets.map cOf).sum := by
    dsimp only [uBig]
    rw [List.length_flatten, List.map_map]
    have hle := list_sum_map_le_sum_map bigBuckets (fun r => (uChunk r).length) (fun r => 2 * cOf r)
      (fun r hr => huChunk_len_le r (List.mem_range.mp (List.mem_filter.mp hr).1))
    have h2 : (bigBuckets.map fun r => 2 * cOf r).sum = 2 * (bigBuckets.map cOf).sum := by
      clear hle; induction bigBuckets with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    exact hle.trans h2.le
  have huBig_len_le_2m : uBig.length ≤ 2 * m := huBig_len_le.trans (by omega)
  -- Exact bit-length of `nonBigLow` + `bigLow`!
  have hnonBigLow_len : nonBigLow.length = (m - (bigBuckets.map cOf).sum) * q := by
    dsimp only [nonBigLow]
    rw [List.length_flatten, List.map_map]
    have h1 : ((List.range m').map fun r => (nonBigLowChunk r).length).sum =
        (((List.range m').filter fun r => !decide (L ^ 2 ≤ cOf r)).map cOf).sum * q := by
      have hgen : ∀ l : List ℕ, (l.map fun r => (nonBigLowChunk r).length).sum =
          ((l.filter fun r => !decide (L ^ 2 ≤ cOf r)).map cOf).sum * q := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
          dsimp only [nonBigLowChunk]
          by_cases hlt : cOf a < L ^ 2
          · simp [hlt, show ¬ L ^ 2 ≤ cOf a by omega, length_encodeArray]; ring
          · simp [hlt, show L ^ 2 ≤ cOf a by omega]
      exact hgen (List.range m')
    change ((List.range m').map fun r => (nonBigLowChunk r).length).sum = _
    rw [h1]
    have hpart := list_sum_filter_add_not (List.range m') (fun r => decide (L ^ 2 ≤ cOf r)) cOf
    rw [hsum_cOf] at hpart
    have : (((List.range m').filter fun r => !decide (L ^ 2 ≤ cOf r)).map cOf).sum =
        m - (bigBuckets.map cOf).sum := by dsimp [bigBuckets]; omega
    rw [this]
  have hbigLow_len : bigLow.length =
      (bigBuckets.map cOf).sum * q -
        (bigBuckets.map fun r => cOf r * Nat.log 2 (cOf r)).sum := by
    dsimp only [bigLow]
    rw [List.length_flatten, List.map_map]
    have hgen : ∀ l : List ℕ, (∀ r ∈ l, Nat.log 2 (cOf r) ≤ q) →
        (l.map fun r => (bigLowChunk r).length).sum +
          (l.map fun r => cOf r * Nat.log 2 (cOf r)).sum = (l.map cOf).sum * q := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have ha := hl a (by simp)
        have hlen_a : (bigLowChunk a).length = cOf a * (q - Nat.log 2 (cOf a)) := by
          simp [bigLowChunk, length_encodeArray]
        have hmul : cOf a * (q - Nat.log 2 (cOf a)) + cOf a * Nat.log 2 (cOf a) = cOf a * q := by
          rw [← Nat.mul_add, Nat.sub_add_cancel ha]
        have ih' := ih (fun x hx => hl x (by simp [hx]))
        omega
    have h := hgen bigBuckets (fun r hr => hju_le_q r (List.mem_range.mp (List.mem_filter.mp hr).1))
    change (bigBuckets.map fun r => (bigLowChunk r).length).sum = _
    omega
  have hlow_cancel : nonBigLow.length + bigLow.length +
      (bigBuckets.map fun r => cOf r * (Nat.log 2 (cOf r) + 1)).sum =
      m * q + (bigBuckets.map cOf).sum := by
    have hsplit : (bigBuckets.map fun r => cOf r * (Nat.log 2 (cOf r) + 1)).sum =
        (bigBuckets.map fun r => cOf r * Nat.log 2 (cOf r)).sum + (bigBuckets.map cOf).sum := by
      generalize bigBuckets = l; induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    have hle_j : (bigBuckets.map fun r => cOf r * Nat.log 2 (cOf r)).sum ≤
        (bigBuckets.map cOf).sum * q := by
      have h1 := list_sum_map_le_sum_map bigBuckets (fun r => cOf r * Nat.log 2 (cOf r))
        (fun r => cOf r * q) (fun r hr => Nat.mul_le_mul_left _
          (hju_le_q r (List.mem_range.mp (List.mem_filter.mp hr).1)))
      have h2 : (bigBuckets.map fun r => cOf r * q).sum = (bigBuckets.map cOf).sum * q := by
        generalize bigBuckets = l; induction l with
        | nil => simp
        | cons a l ih => simp [ih]; ring
      exact h1.trans h2.le
    rw [hnonBigLow_len, hbigLow_len, hsplit]
    have hmul_sub : (m - (bigBuckets.map cOf).sum) * q = m * q - (bigBuckets.map cOf).sum * q :=
      Nat.sub_mul _ _ _
    have hle_mq : (bigBuckets.map cOf).sum * q ≤ m * q := Nat.mul_le_mul_right q hbig_elem_le
    omega
  have hbigPref_le : ∀ x ∈ bigPrefCount, x ≤ m := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx
    exact (list_sum_take_le bigBuckets u cOf).trans hbig_elem_le
  have hbigSaved_le : ∀ x ∈ bigSaved, x ≤ m * L := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx
    have ha := list_sum_map_le_sum_map (bigBuckets.take u)
      (fun r => cOf r * Nat.log 2 (cOf r)) (fun r => cOf r * L)
      (fun r hr => Nat.mul_le_mul_left _
        (hju_le_L r (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hr)).1)))
    have hb : ((bigBuckets.take u).map fun r => cOf r * L).sum =
        ((bigBuckets.take u).map cOf).sum * L := by
      generalize bigBuckets.take u = l; induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    exact ha.trans (hb.le.trans (Nat.mul_le_mul_right L
      ((list_sum_take_le bigBuckets u cOf).trans hbig_elem_le)))
  have hbigUOff_le : ∀ x ∈ bigUOff, x ≤ 2 * m := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx
    have h1 : ((bigBuckets.take u).map fun r => (uChunk r).length).sum ≤ uBig.length := by
      dsimp only [uBig]; rw [List.length_flatten, List.map_map]
      exact list_sum_take_le bigBuckets u (fun r => (uChunk r).length)
    exact h1.trans huBig_len_le_2m
  have hbigJ_le : ∀ x ∈ bigJ, x ≤ L ∧ x ≤ q := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
    have hr' := List.mem_range.mp (List.mem_filter.mp hr).1
    exact ⟨hju_le_L r hr', hju_le_q r hr'⟩
  have hselect : ∀ i (_hi : i < m),
      1 ≤ rank1 (listToFinBoolNE cExt) i ∧
      rank1 (listToFinBoolNE cExt) i ≤ m' ∧
      selPos H (rank1 (listToFinBoolNE cExt) i) = selPos f (i + 1) / 2 ^ q ∧
      selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i) ≤ i ∧
      i < selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i + 1) ∧
      selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i + 1) ≤ m ∧
      (selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i + 1) -
          selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i) < L ^ 2 →
        ∃ hrk : rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE cExt) i - 1) <
            bigPrefCount.length,
          bigPrefCount[rank1 (listToFinBoolNE isBig)
              (rank1 (listToFinBoolNE cExt) i - 1)]'hrk ≤ i ∧
          (i - bigPrefCount[rank1 (listToFinBoolNE isBig)
              (rank1 (listToFinBoolNE cExt) i - 1)]'hrk) * q + q ≤ nonBigLow.length ∧
          readBits nonBigLow ((i - bigPrefCount[rank1 (listToFinBoolNE isBig)
              (rank1 (listToFinBoolNE cExt) i - 1)]'hrk) * q) q =
            selPos f (i + 1) % 2 ^ q) ∧
      (L ^ 2 ≤ selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i + 1) -
          selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i) →
        1 ≤ rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE cExt) i - 1) ∧
        ∃ hu : rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE cExt) i - 1) - 1 <
            isBig.count true,
          let u := rank1 (listToFinBoolNE isBig) (rank1 (listToFinBoolNE cExt) i - 1) - 1
          let δ := i - selPos (listToFinBoolNE cExt) (rank1 (listToFinBoolNE cExt) i)
          let pref := bigPrefCount[u]'(by simp [bigPrefCount]; omega)
          let saved := bigSaved[u]'(by simp [bigSaved]; omega)
          let uOff := bigUOff[u]'(by simp [bigUOff]; omega)
          let ju := bigJ[u]'(by simp [bigJ]; omega)
          pref + δ + 1 ≤ popcount (listToFinBoolNE uBig) ∧
          uOff + δ ≤ selPos (listToFinBoolNE uBig) (pref + δ + 1) ∧
          selPos (listToFinBoolNE uBig) (pref + δ + 1) - (uOff + δ) < 2 ^ ju ∧
          saved ≤ pref * q ∧
          (pref * q - saved) + δ * (q - ju) + (q - ju) ≤ bigLow.length ∧
          (selPos (listToFinBoolNE uBig) (pref + δ + 1) - (uOff + δ)) * 2 ^ (q - ju) +
            readBits bigLow ((pref * q - saved) + δ * (q - ju)) (q - ju) =
            selPos f (i + 1) % 2 ^ q) := by
    intro i hi
    set r1 := rank1 (listToFinBoolNE cExt) i
    have hr1_eq : r1 = rank1 H (hOf i) := hrk_cExt_eq i hi
    have hH_t : H ⟨hOf i, hh_lt_M i hi⟩ = true := (hH_true_iff _ _).mpr ⟨i, hi, rfl⟩
    have hr1_ge : 1 ≤ r1 := hr1_eq ▸ rank1_pos_of_true H hH_t
    have hr1_le : r1 ≤ m' := hr1_eq ▸ hm'_eq ▸ rank1_le_popcount H (hOf i)
    set r := r1 - 1
    have hr_lt : r < m' := by omega
    have hsel_H : selPos H r1 = hOf i := hr1_eq ▸ hselH_eq i hi
    have hmem := (hmem_bucket_iff i hi r hr_lt).mpr (by omega)
    have hst_r : selPos (listToFinBoolNE cExt) r1 = st r := by dsimp [st]; congr 1; omega
    have hen_r : selPos (listToFinBoolNE cExt) (r1 + 1) = st (r + 1) := by
      dsimp [st]; congr 1; omega
    have hen_le : st (r + 1) ≤ m := hst_le_m (r + 1) (by omega)
    refine ⟨hr1_ge, hr1_le, hsel_H, hst_r ▸ hmem.1, hen_r ▸ hmem.2, hen_r ▸ hen_le,
      ?_, ?_⟩
    · -- Non-big bucket `cOf r < L ^ 2`
      rw [hst_r, hen_r]
      intro hcr_lt
      have hcr_lt' : cOf r < L ^ 2 := hcr_lt
      have hrkB_eq : rank1 (listToFinBoolNE isBig) r =
          ((List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r')).length := by
        rw [rank1_listToFinBoolNE isBig (by omega), list_count_true_take_succ isBig (by omega)]
        have his_f : isBig[r]'(by omega) = false := by
          simp [isBig, show ¬ L ^ 2 ≤ cOf r by omega]
        rw [his_f]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have htk : isBig.take r = (List.range r).map fun r' => decide (L ^ 2 ≤ cOf r') := by
          dsimp only [isBig]; rw [← List.map_take, take_range_of_le hr_lt.le]
        rw [htk, count_true_map_range]
      set u := rank1 (listToFinBoolNE isBig) r
      have hu_le_nBig : u ≤ nBig := by
        rw [hrkB_eq, hnBig_eq]
        have h1 : List.range m' = List.range r ++ (List.range m').drop r := by
          have := (List.take_append_drop r (List.range m')).symm
          rwa [take_range_of_le hr_lt.le] at this
        dsimp only [bigBuckets]; rw [h1, List.filter_append, List.length_append]; omega
      have hbig_take_u : bigBuckets.take u =
          (List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r') := by
        have h := take_filter_at_take (List.range m') (fun r' => decide (L ^ 2 ≤ cOf r')) r
        rw [take_range_of_le hr_lt.le] at h
        rw [hrkB_eq]; exact h
      have hpref_eq : bigPrefCount[u]'(by simp [bigPrefCount]; omega) =
          (((List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r')).map cOf).sum := by
        simp only [bigPrefCount, List.getElem_map, List.getElem_range, hbig_take_u]
      -- Number of non-big elements strictly before `st r` is `st r - bigPrefCount[u]`!
      have hst_sum : ((List.range r).map cOf).sum = st r := by
        have h := sum_range_sub_start r st (fun j hj => (hst_strict j (by omega)).le)
        rw [hst_0] at h; omega
      have hpart_r := list_sum_filter_add_not (List.range r)
        (fun r' => decide (L ^ 2 ≤ cOf r')) cOf
      rw [hst_sum] at hpart_r
      have hpref_le_st : bigPrefCount[u]'(by simp [bigPrefCount]; omega) ≤ st r := by
        rw [hpref_eq]; omega
      have hnb_pre_len : ((((List.range m').map nonBigLowChunk).take r).map List.length).sum =
          (st r - bigPrefCount[u]'(by simp [bigPrefCount]; omega)) * q := by
        rw [← List.map_take, take_range_of_le hr_lt.le, List.map_map]
        have hgen : ∀ l : List ℕ, (l.map fun r' => (nonBigLowChunk r').length).sum =
            ((l.filter fun r' => !decide (L ^ 2 ≤ cOf r')).map cOf).sum * q := by
          intro l; induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
            dsimp only [nonBigLowChunk]
            by_cases hlt : cOf a < L ^ 2
            · simp [hlt, show ¬ L ^ 2 ≤ cOf a by omega, length_encodeArray]; ring
            · simp [hlt, show L ^ 2 ≤ cOf a by omega]
        have h1 := hgen (List.range r)
        have h2 : (((List.range r).filter fun r' => !decide (L ^ 2 ≤ cOf r')).map cOf).sum =
            st r - bigPrefCount[u]'(by simp [bigPrefCount]; omega) := by rw [hpref_eq]; omega
        change ((List.range r).map fun r' => (nonBigLowChunk r').length).sum = _
        rw [h1, h2]
      have hchunk_r : HasSlice nonBigLow
          ((st r - bigPrefCount[u]'(by simp [bigPrefCount]; omega)) * q)
          (nonBigLowChunk r) := by
        have hs0 : HasSlice nonBigLow 0 (((List.range m').map nonBigLowChunk).flatten) :=
          hasSlice_refl nonBigLow
        have hg := hasSlice_flatten_get hs0 (i := r) (by simp [hr_lt])
        simpa only [Nat.zero_add, hnb_pre_len, List.getElem_map, List.getElem_range] using hg
      have hchunk_eq : nonBigLowChunk r =
          encodeArray q ((List.range (cOf r)).map fun δ => lOf (st r + δ)) := by
        simp [nonBigLowChunk, hcr_lt']
      rw [hchunk_eq] at hchunk_r
      have hδ_lt : i - st r < cOf r := by dsimp [cOf]; omega
      have hoff_eq : (i - bigPrefCount[u]'(by simp [bigPrefCount]; omega)) * q =
          (st r - bigPrefCount[u]'(by simp [bigPrefCount]; omega)) * q + (i - st r) * q := by
        rw [← Nat.add_mul]; congr 1; omega
      refine ⟨by simp [bigPrefCount]; omega, by omega, ?_, ?_⟩
      · have hle := hchunk_r.le_length
        have hlen_enc : (encodeArray q ((List.range (cOf r)).map fun δ => lOf (st r + δ))).length =
            cOf r * q := by simp [length_encodeArray]
        rw [hlen_enc] at hle
        rw [hoff_eq]
        have h1 : (i - st r + 1) * q ≤ cOf r * q := Nat.mul_le_mul_right q hδ_lt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · rw [hoff_eq]
        have hr_val := hasSlice_encodeArray_get hchunk_r (i := i - st r)
          (by simp [hδ_lt]) (by simp only [List.getElem_map,
            List.getElem_range]; exact Nat.mod_lt _ h2q_pos)
        simpa only [List.getElem_map, List.getElem_range,
          show st r + (i - st r) = i by omega] using hr_val
    · -- Big bucket `L ^ 2 ≤ cOf r`
      rw [hst_r, hen_r]
      intro hcr_ge
      have hcr_ge' : L ^ 2 ≤ cOf r := hcr_ge
      have his_t : isBig[r]'(by omega) = true := by simp [isBig, hcr_ge']
      have hrkB_eq : rank1 (listToFinBoolNE isBig) r =
          ((List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r')).length + 1 := by
        rw [rank1_listToFinBoolNE isBig (by omega), list_count_true_take_succ isBig (by omega),
          his_t]
        simp only [↓reduceIte]
        have htk : isBig.take r = (List.range r).map fun r' => decide (L ^ 2 ≤ cOf r') := by
          dsimp only [isBig]; rw [← List.map_take, take_range_of_le hr_lt.le]
        rw [htk, count_true_map_range]
      set u := rank1 (listToFinBoolNE isBig) r - 1
      have hu_eq : u = ((List.range r).filter fun r' => decide (L ^ 2 ≤ cOf r')).length := by
        omega
      have hu_lt : u < bigBuckets.length := by
        rw [hu_eq]
        have h1 : List.range m' = List.range r ++ r :: (List.range m').drop (r + 1) := by
          have h2 := (List.take_append_drop r (List.range m')).symm
          rw [take_range_of_le hr_lt.le] at h2
          have h3 : (List.range m').drop r = r :: (List.range m').drop (r + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hr_lt]), List.getElem_range]
          rwa [h3] at h2
        dsimp only [bigBuckets]; rw [h1, List.filter_append, List.filter_cons,
          show decide (L ^ 2 ≤ cOf r) = true by simp [hcr_ge']]
        simp
      have hbig_u : bigBuckets[u]'hu_lt = r := by
        have hg := getElem_filter_at_count (List.range m') (fun r' => decide (L ^ 2 ≤ cOf r'))
          (r := r) (by simp [hr_lt]) (by simp [hcr_ge'])
          (by simpa only [take_range_of_le hr_lt.le, ← hu_eq] using hu_lt)
        simpa only [take_range_of_le hr_lt.le, ← hu_eq, List.getElem_range] using hg
      have hpref_u : bigPrefCount[u]'(by simp [bigPrefCount]; omega) =
          ((bigBuckets.take u).map cOf).sum := by simp [bigPrefCount]
      have hsaved_u : bigSaved[u]'(by simp [bigSaved]; omega) =
          ((bigBuckets.take u).map fun r' => cOf r' * Nat.log 2 (cOf r')).sum := by
        simp [bigSaved]
      have huOff_u : bigUOff[u]'(by simp [bigUOff]; omega) =
          ((bigBuckets.take u).map fun r' => (uChunk r').length).sum := by
        simp [bigUOff]
      have hJ_u : bigJ[u]'(by simp only [bigJ, List.length_map]; exact hu_lt) =
          Nat.log 2 (cOf r) := by
        simp [bigJ, hbig_u]
      set ju := Nat.log 2 (cOf r)
      set δ := i - st r
      have hδ_lt : δ < cOf r := by dsimp [δ, cOf]; omega
      -- Connect `uBig` at `bigUOff[u] + δ + top`
      set topVal := lOf i / 2 ^ (q - ju)
      have htop_lt : topVal < 2 ^ ju := by
        have hj := hju_le_q r hr_lt
        rw [Nat.div_lt_iff_lt_mul Nat.one_le_two_pow, ← Nat.pow_add, Nat.add_sub_cancel' hj]
        exact Nat.mod_lt _ h2q_pos
      have hu_spec := unaryMonotone_spec (huChunk_vals_lt r hr_lt) (huChunk_vals_sort r hr_lt)
        (δ := δ) (by simp [hδ_lt])
      have hval_δ : ((List.range (cOf r)).map fun d' => lOf (st r + d') / 2 ^ (q - ju))[δ]'(by
          simp [hδ_lt]) = topVal := by
        simp [δ, topVal, show st r + (i - st r) = i by omega]
      obtain ⟨hpos_loc0, hbit_loc0, hcnt_loc⟩ := hu_spec
      have hpos_loc : δ + topVal < (uChunk r).length := by rwa [← hval_δ]
      have hbit_loc : (uChunk r)[δ + topVal]'hpos_loc = true := by
        convert hbit_loc0 using 2; exact congrArg (δ + ·) hval_δ.symm
      rw [hval_δ] at hcnt_loc
      set gPos := bigUOff[u]'(by simp [bigUOff]; omega) + (δ + topVal)
      have hu_idx_eq : (((bigBuckets.map uChunk).take u).map List.length).sum =
          bigUOff[u]'(by simp [bigUOff]; omega) := by
        rw [← List.map_take, List.map_map, huOff_u]; rfl
      have hgPos_lt : gPos < uBig.length := by
        have h1 : uBig.length = (bigBuckets.map fun r' => (uChunk r').length).sum := by
          dsimp only [uBig]; rw [List.length_flatten, List.map_map]; rfl
        have h2 := list_sum_take_add_le bigBuckets hu_lt (fun r' => (uChunk r').length)
        rw [hbig_u] at h2
        dsimp only [gPos]; rw [huOff_u]; omega
      have hg_bit : uBig[gPos]'hgPos_lt = true := by
        have hg := flatten_getElem_at (bigBuckets.map uChunk) (t := u) (pos := δ + topVal)
          (by simp [hu_lt]) (by simpa only [List.getElem_map, hbig_u] using hpos_loc)
          (by rw [hu_idx_eq]; exact hgPos_lt)
        simpa only [uBig, hu_idx_eq, List.getElem_map, hbig_u, hbit_loc] using hg
      have hg_cnt : (uBig.take gPos).count true =
          bigPrefCount[u]'(by simp [bigPrefCount]; omega) + δ := by
        have htk := flatten_take_at (bigBuckets.map uChunk) (t := u) (pos := δ + topVal)
          (by simp [hu_lt]) (by simpa only [List.getElem_map, hbig_u] using hpos_loc.le)
        rw [hu_idx_eq] at htk
        simp only [List.getElem_map, hbig_u, ← List.map_take] at htk
        have htk' : uBig.take gPos = ((bigBuckets.take u).map uChunk).flatten ++
            (uChunk r).take (δ + topVal) := htk
        rw [htk', List.count_append, count_flatten_eq_sum, List.map_map, hcnt_loc, hpref_u]
        congr 1; congr 1
        apply List.map_congr_left; intro r' hr'
        exact huChunk_cnt r' (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hr')).1)
      have hsel_uBig : selPos (listToFinBoolNE uBig)
          (bigPrefCount[u]'(by simp [bigPrefCount]; omega) + δ + 1) = gPos :=
        selPos_listToFinBoolNE uBig hgPos_lt hg_bit (by rw [hg_cnt])
      have hpop_uBig_ge : bigPrefCount[u]'(by simp [bigPrefCount]; omega) + δ + 1 ≤
          popcount (listToFinBoolNE uBig) := by
        rw [popcount_listToFinBoolNE]
        have hsplit : uBig = uBig.take gPos ++ uBig[gPos]'hgPos_lt :: uBig.drop (gPos + 1) := by
          have ha := List.take_append_getElem hgPos_lt
          have hb := List.take_append_drop (gPos + 1) uBig
          rw [← ha, List.append_assoc, List.singleton_append] at hb; exact hb.symm
        conv_rhs => rw [hsplit]
        rw [List.count_append, List.count_cons, hg_bit, hg_cnt]; simp
      -- Connect `bigLow` at `(pref * q - saved) + δ * (q - ju)`
      have hsaved_le : bigSaved[u]'(by simp [bigSaved]; omega) ≤
          bigPrefCount[u]'(by simp [bigPrefCount]; omega) * q := by
        rw [hsaved_u, hpref_u]
        have h1 := list_sum_map_le_sum_map (bigBuckets.take u)
          (fun r' => cOf r' * Nat.log 2 (cOf r')) (fun r' => cOf r' * q)
          (fun r' hr' => Nat.mul_le_mul_left _
            (hju_le_q r' (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hr')).1)))
        have h2 : ((bigBuckets.take u).map fun r' => cOf r' * q).sum =
            ((bigBuckets.take u).map cOf).sum * q := by
          generalize bigBuckets.take u = l; induction l with
          | nil => simp
          | cons a l ih => simp [ih]; ring
        exact h1.trans h2.le
      have hbigLow_pre : (((bigBuckets.map bigLowChunk).take u).map List.length).sum =
          bigPrefCount[u]'(by simp [bigPrefCount]; omega) * q -
            bigSaved[u]'(by simp [bigSaved]; omega) := by
        rw [← List.map_take, List.map_map, hpref_u, hsaved_u]
        have hgen : ∀ l : List ℕ, (∀ r' ∈ l, Nat.log 2 (cOf r') ≤ q) →
            (l.map fun r' => (bigLowChunk r').length).sum +
              (l.map fun r' => cOf r' * Nat.log 2 (cOf r')).sum = (l.map cOf).sum * q := by
          intro l hl; induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, Nat.add_mul]
            have ha := hl a (by simp)
            have hlen_a : (bigLowChunk a).length = cOf a * (q - Nat.log 2 (cOf a)) := by
              simp [bigLowChunk, length_encodeArray]
            have hmul : cOf a * (q - Nat.log 2 (cOf a)) + cOf a * Nat.log 2 (cOf a) =
                cOf a * q := by rw [← Nat.mul_add, Nat.sub_add_cancel ha]
            have ih' := ih (fun x hx => hl x (by simp [hx]))
            omega
        have h := hgen (bigBuckets.take u) (fun r' hr' =>
          hju_le_q r' (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hr')).1))
        change ((bigBuckets.take u).map fun r' => (bigLowChunk r').length).sum = _
        omega
      have hbigLow_sl : HasSlice bigLow
          (bigPrefCount[u]'(by simp [bigPrefCount]; omega) * q -
            bigSaved[u]'(by simp [bigSaved]; omega))
          (bigLowChunk r) := by
        have hs0 : HasSlice bigLow 0 ((bigBuckets.map bigLowChunk).flatten) :=
          hasSlice_refl bigLow
        have hg := hasSlice_flatten_get hs0 (i := u) (by simp [hu_lt])
        simpa only [Nat.zero_add, hbigLow_pre, List.getElem_map, hbig_u] using hg
      have hbot_read : readBits bigLow
          ((bigPrefCount[u]'(by simp [bigPrefCount]; omega) * q -
            bigSaved[u]'(by simp [bigSaved]; omega)) + δ * (q - ju)) (q - ju) =
          lOf i % 2 ^ (q - ju) := by
        have hr_val := hasSlice_encodeArray_get hbigLow_sl (i := δ) (by simp [hδ_lt])
          (by simp only [List.getElem_map,
            List.getElem_range]; exact Nat.mod_lt _ Nat.one_le_two_pow)
        simpa only [List.getElem_map, List.getElem_range, δ,
          show st r + (i - st r) = i by omega] using hr_val
      have hnBig_cnt : isBig.count true = bigBuckets.length := hnBig_eq
      refine ⟨show 1 ≤ rank1 (listToFinBoolNE isBig) r by omega,
        show rank1 (listToFinBoolNE isBig) r - 1 < isBig.count true by omega,
        hpop_uBig_ge, ?_, ?_, hsaved_le, ?_, ?_⟩
      · change bigUOff[u]'(by simp [bigUOff]; omega) + δ ≤
          selPos (listToFinBoolNE uBig) (bigPrefCount[u]'(by simp [bigPrefCount]; omega) + δ + 1)
        rw [hsel_uBig]; dsimp only [gPos]; omega
      · rw [hsel_uBig, hJ_u]; dsimp only [gPos]
        rw [show bigUOff[u]'(by simp [bigUOff]; omega) + (δ + topVal) -
          (bigUOff[u]'(by simp [bigUOff]; omega) + δ) = topVal by omega]
        exact htop_lt
      · have hle := hbigLow_sl.le_length
        simp only [bigLowChunk, length_encodeArray, List.length_map, List.length_range] at hle
        rw [hJ_u]
        change (bigPrefCount[u]'(by simp [bigPrefCount]; omega) * q -
          bigSaved[u]'(by simp [bigSaved]; omega)) + δ * (q - ju) + (q - ju) ≤ bigLow.length
        have h1 : (δ + 1) * (q - ju) ≤ cOf r * (q - ju) := Nat.mul_le_mul_right _ hδ_lt
        rw [Nat.add_mul, Nat.one_mul] at h1
        dsimp only [ju] at h1 ⊢; omega
      · rw [hsel_uBig, hJ_u, hbot_read]; dsimp only [gPos]
        rw [show bigUOff[u]'(by simp [bigUOff]; omega) + (δ + topVal) -
          (bigUOff[u]'(by simp [bigUOff]; omega) + δ) = topVal by omega]
        dsimp only [topVal, lOf, xOf]
        rw [Nat.mul_comm _ (2 ^ (q - ju))]
        exact Nat.div_add_mod (selPos f (i + 1) % 2 ^ q) (2 ^ (q - ju))
  exact ⟨{
    isBig := isBig, bigBuckets := bigBuckets, bigPrefCount := bigPrefCount,
    bigSaved := bigSaved, bigUOff := bigUOff, bigJ := bigJ,
    uBig := uBig, nonBigLow := nonBigLow, bigLow := bigLow,
    hisBig_def := rfl, hbigBuckets_def := rfl, hisBig_len := hisBig_len,
    hnBig_eq := hnBig_eq, hbig_elem_le := hbig_elem_le, hnBig_L2_le := hnBig_L2_le,
    hju_le_q := hju_le_q, hju_le_L := hju_le_L, huBig_len_le := huBig_len_le,
    huBig_len_le_2m := huBig_len_le_2m, hbigPref_len := by simp [bigPrefCount, nBig],
    hbigSaved_len := by simp [bigSaved, nBig], hbigUOff_len := by simp [bigUOff, nBig],
    hbigJ_len := by simp only [bigJ, List.length_map]; exact hnBig_eq.symm,
    hbigPref_le := hbigPref_le,
    hbigSaved_le := hbigSaved_le, hbigUOff_le := hbigUOff_le, hbigJ_le := hbigJ_le,
    hlow_cancel := hlow_cancel, hselect := hselect }⟩

end Papers.arxiv_1811_01248
