module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kammer, Andrej Sajenko, "Extra Space
   during Initialization of Succinct Data Structures and Dynamical Initializable Arrays",
   arXiv:1803.09675v1, https://arxiv.org/abs/1803.09675v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09675.ChoiceDict
public import CslibFrontier.Foundations.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Space Analysis and Literal-Bound Disproof for Theorem 3 (Section 3.2)

This module formalizes the information-theoretic and bit-space analysis for Theorem 3
(`main.tex` L764–915) of Kammer and Sajenko (`arXiv:1803.09675`):
1. **Literal-Bound Disproof (`theorem3_literal_binom_n_m_false`)**: `main.tex` L898 literally prints
   `\log_2 \binom{n}{m} + O(n^2 / \log_2^{1-\delta} n)` instead of `\binom{n^2}{m}` (the intended
   expression on L779, L781, L878, L890). We prove via a pigeonhole argument that no injective
   encoding of `n`-vertex `m`-edge graphs fits in the literal L898 bound when
   `m = ⌊n^2 / (\log_2 n)^{1-\delta}⌋₊`.
2. **Exact Submatrix Partition & Vandermonde Bound (`submatrix_payload_bits_le`)**: partitioning
   the `n × n` adjacency matrix into `⌈n/s⌉ × ⌈n/s⌉` submatrices yields exact payload cost
   `≤ \log_2 \binom{n^2}{m} + ⌈n/s⌉^2` via `Nat.prod_choose_le_choose_sum`.
3. **Complete Dynamic Bit-Space Bound (`theorem3_space_bound`)**: including uniform-page dynamic
   slab allocation, local submatrix handles, super-group pointer tables, `2n` chunked choice
   dictionaries, degree counters, Phase-1 group pointers, and lookup/transition tables, the total
   footprint is `≤ \log_2 \binom{n^2}{m} + C · n^2 / (\log_2 n)^{1-\delta}` bits for every
   `δ ∈ (1/2, 1)`, sufficiently large `n`, and arbitrary `0 ≤ m ≤ n^2`.

## Main definitions

* `matrixToVecEquiv`, `weightMatrix`: `n × n` adjacency matrix weight (`card = (n^2).choose m`).
* `numBlocks`, `blockLen`, `subCells`, `subWeight`: exact `s × s` submatrix partition.
* `slabGroupSize`, `slabChunkCap`, `slabPageBits`, `denseGraphTotalBits`: complete bit footprint.

## Main results

* `pow_le_choose`, `card_weightMatrix`, `theorem3_literal_binom_n_m_false`.
* `sum_blockLen`, `submatrix_payload_bits_le`, `theorem3_space_bound`.
-/

public section

namespace Papers.arxiv_1803_09675

/-! ## Section 1: Disproof of the Literal `\log_2 \binom{n}{m}` Bound (`main.tex` L898) -/

private theorem mul_choose_eq : ∀ n k : ℕ, (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
    have h1 := mul_choose_eq n k
    have h2 := mul_choose_eq n (k + 1)
    have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ' n k
    have h4 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
      Nat.choose_succ_succ' (n + 1) (k + 1)
    rw [h4]
    have hstep : (n + 2) * (n + 1).choose (k + 1) =
        (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
      rw [← h3]; ring
    linarith

/-- Elementary lower bound `q ^ m ≤ N.choose m` whenever `m * q ≤ N`. -/
theorem pow_le_choose : ∀ {N m q : ℕ}, m * q ≤ N → q ^ m ≤ N.choose m
  | _, 0, _, _ => by simp
  | N, m + 1, q, h => by
    by_cases hq : q = 0
    · subst hq; simp
    · have h1 : 1 ≤ N := by
        have : 1 ≤ (m + 1) * q := Nat.mul_pos (Nat.succ_pos m) (Nat.pos_of_ne_zero hq)
        omega
      have hsub : m * q ≤ N - 1 := by
        rw [Nat.add_mul, Nat.one_mul] at h; omega
      have ih := pow_le_choose hsub
      have hch : N * (N - 1).choose m = (m + 1) * N.choose (m + 1) := by
        have hEq := mul_choose_eq (N - 1) m
        rwa [Nat.sub_add_cancel h1] at hEq
      have hmul : (m + 1) * q ^ (m + 1) ≤ (m + 1) * N.choose (m + 1) := by
        calc (m + 1) * q ^ (m + 1)
            = ((m + 1) * q) * q ^ m := by rw [pow_succ]; ring
          _ ≤ N * (N - 1).choose m := Nat.mul_le_mul h ih
          _ = (m + 1) * N.choose (m + 1) := hch
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)

/-- Equivalence between `n × n` adjacency matrices and flat `n ^ 2`-bit vectors. -/
def matrixToVecEquiv (n : ℕ) : (Fin n × Fin n → Bool) ≃ (Fin (n ^ 2) → Bool) :=
  Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (sq n).symm)) (Equiv.refl Bool)

/-- Number of edges (1-entries) in an `n × n` Boolean adjacency matrix. -/
def weightMatrix {n : ℕ} (M : Fin n × Fin n → Bool) : ℕ :=
  weightVec (matrixToVecEquiv n M)

/-- Exact count of `n × n` adjacency matrices with `m` edges is `(n ^ 2).choose m`. -/
theorem card_weightMatrix (n m : ℕ) :
    Fintype.card { M : Fin n × Fin n → Bool // weightMatrix M = m } = (n ^ 2).choose m := by
  let e : { M : Fin n × Fin n → Bool // weightMatrix M = m } ≃
      { f : Fin (n ^ 2) → Bool // weightVec f = m } :=
    { toFun := fun p => ⟨matrixToVecEquiv n p.1, p.2⟩
      invFun := fun q => ⟨(matrixToVecEquiv n).symm q.1, by
        unfold weightMatrix; simp [q.2]⟩
      left_inv := fun p => Subtype.ext ((matrixToVecEquiv n).symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext ((matrixToVecEquiv n).apply_symm_apply q.1) }
  rw [Fintype.card_congr e, card_weightVec]

private theorem two_mul_lt_two_pow {k : ℕ} (hk : 4 ≤ k) : 2 * k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 4 ≤ k
    · have := ih h; rw [pow_succ]; omega
    · have hk4 : k = 3 := by omega
      subst hk4; decide

/-- **Disproof of the literal `\log_2 \binom{n}{m}` bound in `main.tex` L898**:
`main.tex` L898 prints `\log_2 \binom{n}{m} + O(n^2 / \log_2^{1-\delta} n)` instead of
`\log_2 \binom{n^2}{m} + O(n^2 / \log_2^{1-\delta} n)`. For EVERY `δ ∈ (1/2, 1)` and EVERY
constant `C : ℝ`, there exists `n ≥ 4` such that for `m = ⌊n^2 / (\log_2 n)^{1-\delta}⌋₊`:
1. `n < m`, so `Nat.choose n m = 0` and `Real.logb 2 (Nat.choose n m : ℝ) = 0`;
2. `2 ^ B < Fintype.card { M : Fin n × Fin n → Bool // weightMatrix M = m }`, where
   `B = ⌊Real.logb 2 (Nat.choose n m : ℝ) + C * n^2 / (\log_2 n)^{1-\delta}⌋₊`;
hence NO injective encoding of `n`-vertex `m`-edge graphs fits in the literal L898 bit bound. -/
theorem theorem3_literal_binom_n_m_false {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ < 1) (C : ℝ) :
    ∃ n : ℕ, 4 ≤ n ∧
      let L : ℝ := (Real.logb 2 (n : ℝ)) ^ (1 - δ)
      let m : ℕ := ⌊(n : ℝ) ^ 2 / L⌋₊
      let B : ℕ := ⌊Real.logb 2 (Nat.choose n m : ℝ) + C * (n : ℝ) ^ 2 / L⌋₊
      n < m ∧
      Nat.choose n m = 0 ∧
      2 ^ B < Fintype.card { M : Fin n × Fin n → Bool // weightMatrix M = m } ∧
      ¬ ∃ enc : { M : Fin n × Fin n → Bool // weightMatrix M = m } → Fin (2 ^ B),
          Function.Injective enc := by
  have h1δ : 0 < 1 - δ := by linarith
  let t : ℕ := 2 * ⌈max C 0⌉₊ + 3
  let base : ℝ := (2 : ℝ) ^ (t + 1)
  have hbase_pos : 0 < base := by positivity
  let k : ℕ := max 4 (⌈base ^ (1 / (1 - δ))⌉₊ + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  let n : ℕ := 2 ^ k
  have hn4 : 4 ≤ n := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk4
    omega
  refine ⟨n, hn4, ?_⟩
  dsimp only
  have hlogn : Real.logb 2 (n : ℝ) = (k : ℝ) := by
    have hn_cast : (n : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast rfl
    rw [hn_cast, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  set L : ℝ := (Real.logb 2 (n : ℝ)) ^ (1 - δ)
  have hL_eq : L = (k : ℝ) ^ (1 - δ) := by simp only [L, hlogn]
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hbase_le_L : base ≤ L := by
    rw [hL_eq]
    have hk_ge : base ^ (1 / (1 - δ)) ≤ (k : ℝ) := by
      have hceil : base ^ (1 / (1 - δ)) ≤ (⌈base ^ (1 / (1 - δ))⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈base ^ (1 / (1 - δ))⌉₊ + 1 ≤ k := le_max_right _ _
      have hle' : (⌈base ^ (1 / (1 - δ))⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hr := Real.rpow_le_rpow (by positivity) hk_ge (le_of_lt h1δ)
    rwa [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt h1δ),
      Real.rpow_one] at hr
  have hL_le_k : L ≤ (k : ℝ) := by
    rw [hL_eq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    calc (k : ℝ) ^ (1 - δ) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      _ = (k : ℝ) := Real.rpow_one _
  have h2k_lt_n : (2 * k : ℝ) < (n : ℝ) := by exact_mod_cast two_mul_lt_two_pow hk4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set m : ℕ := ⌊(n : ℝ) ^ 2 / L⌋₊
  have hratio_gt : (2 * n : ℝ) < (n : ℝ) ^ 2 / L := by
    rw [lt_div_iff₀ hL_pos]
    calc (2 * n : ℝ) * L ≤ (2 * n : ℝ) * (k : ℝ) := by nlinarith
      _ = (n : ℝ) * (2 * k : ℝ) := by ring
      _ < (n : ℝ) * (n : ℝ) := by nlinarith
      _ = (n : ℝ) ^ 2 := by ring
  have hm_gt_n : n < m := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / L := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      push_cast; linarith
    have h2 : n + 1 ≤ m := Nat.le_floor h1
    omega
  have hch0 : Nat.choose n m = 0 := Nat.choose_eq_zero_of_lt hm_gt_n
  have hlog0 : Real.logb 2 (Nat.choose n m : ℝ) = 0 := by simp [hch0]
  set B : ℕ := ⌊Real.logb 2 (Nat.choose n m : ℝ) + C * (n : ℝ) ^ 2 / L⌋₊
  have hm_mul_le : m * 2 ^ (t + 1) ≤ n ^ 2 := by
    have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 / L := Nat.floor_le (by positivity)
    have hprod : (m : ℝ) * base ≤ (n : ℝ) ^ 2 := by
      calc (m : ℝ) * base ≤ (m : ℝ) * L := mul_le_mul_of_nonneg_left hbase_le_L (Nat.cast_nonneg _)
        _ ≤ ((n : ℝ) ^ 2 / L) * L := mul_le_mul_of_nonneg_right hm_le (le_of_lt hL_pos)
        _ = (n : ℝ) ^ 2 := div_mul_cancel₀ _ (ne_of_gt hL_pos)
    have hcast : ((m * 2 ^ (t + 1) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      simpa [base] using hprod
    exact_mod_cast hcast
  have hpow_le : (2 ^ (t + 1)) ^ m ≤ (n ^ 2).choose m := pow_le_choose hm_mul_le
  have hB_lt : B < (t + 1) * m := by
    have hm_ge_half : (n : ℝ) ^ 2 / L - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2_le_ratio : (2 : ℝ) ≤ (n : ℝ) ^ 2 / L := by
      have : (8 : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * n)
      linarith
    have hhalf : (n : ℝ) ^ 2 / L ≤ 2 * (m : ℝ) := by linarith
    have hC_le : C ≤ (⌈max C 0⌉₊ : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
    have hCB : C * (n : ℝ) ^ 2 / L < ((t + 1) * m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hdiv_nonneg : 0 ≤ (n : ℝ) ^ 2 / L := by positivity
      calc C * (n : ℝ) ^ 2 / L = C * ((n : ℝ) ^ 2 / L) := by ring
        _ ≤ (⌈max C 0⌉₊ : ℝ) * ((n : ℝ) ^ 2 / L) :=
            mul_le_mul_of_nonneg_right hC_le hdiv_nonneg
        _ ≤ (⌈max C 0⌉₊ : ℝ) * (2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
        _ < ((t + 1 : ℕ) : ℝ) * (m : ℝ) := by
            have ht_strict : (⌈max C 0⌉₊ : ℝ) * 2 < ((t + 1 : ℕ) : ℝ) := by
              have : ((t + 1 : ℕ) : ℝ) = 2 * (⌈max C 0⌉₊ : ℝ) + 4 := by
                have ht' : t + 1 = 2 * ⌈max C 0⌉₊ + 4 := by omega
                exact_mod_cast ht'
              linarith
            nlinarith
        _ = ((t + 1) * m : ℝ) := by push_cast; ring
    have hB_eq : B = ⌊C * (n : ℝ) ^ 2 / L⌋₊ := by simp [B, hlog0]
    rw [hB_eq]
    by_cases hneg : C * (n : ℝ) ^ 2 / L ≤ 0
    · rw [Nat.floor_eq_zero.mpr (by linarith : C * (n : ℝ) ^ 2 / L < 1)]
      exact Nat.mul_pos (Nat.succ_pos t) (by omega)
    · have hnonneg : 0 ≤ C * (n : ℝ) ^ 2 / L := le_of_not_ge hneg
      have hle_B : (⌊C * (n : ℝ) ^ 2 / L⌋₊ : ℝ) ≤ C * (n : ℝ) ^ 2 / L := Nat.floor_le hnonneg
      have hlt_real : (⌊C * (n : ℝ) ^ 2 / L⌋₊ : ℝ) < (((t + 1) * m : ℕ) : ℝ) := by
        have : (((t + 1) * m : ℕ) : ℝ) = ((t + 1) * m : ℝ) := by push_cast; ring
        linarith
      exact_mod_cast hlt_real
  have hcard_lt : 2 ^ B < Fintype.card { M : Fin n × Fin n → Bool // weightMatrix M = m } := by
    rw [card_weightMatrix]
    calc 2 ^ B < 2 ^ ((t + 1) * m) := Nat.pow_lt_pow_right (by decide) hB_lt
      _ = (2 ^ (t + 1)) ^ m := Nat.pow_mul 2 (t + 1) m
      _ ≤ (n ^ 2).choose m := hpow_le
  refine ⟨hm_gt_n, hch0, hcard_lt, fun ⟨enc, hinj⟩ => ?_⟩
  have hle := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fin] at hle
  omega

/-! ## Section 2: Exact Submatrix Partition and Vandermonde Compression Bound -/

/-- Number of side-`s` blocks partitioning `n` vertices (`s ≥ 1`). -/
@[expose] def numBlocks (n s : ℕ) : ℕ :=
  (n + s - 1) / s

/-- Exact side length of block `i < numBlocks n s` (`s` for interior blocks, `≤ s` for last). -/
@[expose] def blockLen (n s i : ℕ) : ℕ :=
  min s (n - i * s)

/-- Block index `u / s` lies strictly below `numBlocks n s` whenever `0 < s`. -/
theorem div_lt_numBlocks {n s : ℕ} (hs : 0 < s) (u : Fin n) :
    u.val / s < numBlocks n s := by
  unfold numBlocks
  exact (Nat.div_lt_iff_lt_mul hs).mpr (by
    have h1 : n ≤ ((n + s - 1) / s) * s := by
      have := Nat.div_add_mod (n + s - 1) s
      have := Nat.mod_lt (n + s - 1) hs
      rw [Nat.mul_comm]; omega
    omega)

/-- Offset `u % s` inside block `u / s` lies strictly below `blockLen n s (u / s)`. -/
theorem mod_lt_blockLen {n s : ℕ} (hs : 0 < s) (u : Fin n) :
    u.val % s < blockLen n s (u.val / s) := by
  unfold blockLen
  rw [Nat.lt_min]
  have hdiv := Nat.div_add_mod u.val s
  have hmod := Nat.mod_lt u.val hs
  have hlt_u : u.val < n := u.isLt
  have hmul : u.val / s * s = s * (u.val / s) := Nat.mul_comm _ _
  exact ⟨hmod, by omega⟩

/-- Exact partition identity: the block lengths sum to `n`. -/
theorem sum_blockLen {n s : ℕ} (hs : 0 < s) :
    ∑ i : Fin (numBlocks n s), blockLen n s i.val = n := by
  have hdiv := Nat.div_add_mod n s
  have hmod := Nat.mod_lt n hs
  set q := n / s
  set r := n % s
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hr : r = 0
  · have hnb : numBlocks n s = q := by
      unfold numBlocks
      have hn : n = q * s := by rw [Nat.mul_comm]; omega
      rw [hn]
      have : q * s + s - 1 = q * s + (s - 1) := by omega
      rw [this, Nat.mul_comm q s, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hnb]
    have hterm : ∀ i ∈ Finset.range q, blockLen n s i = s := fun i hi => by
      have hiq : i < q := Finset.mem_range.mp hi
      have hge : s ≤ n - i * s := by
        have h1 : (i + 1) * s ≤ q * s := Nat.mul_le_mul_right s hiq
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hn : n = q * s := by rw [Nat.mul_comm]; omega
        omega
      exact Nat.min_eq_left hge
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Nat.mul_comm]; omega
  · have hnb : numBlocks n s = q + 1 := by
      unfold numBlocks
      have hn : n = s * q + r := by omega
      have h1 : n + s - 1 = s * (q + 1) + (r - 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hnb, Finset.sum_range_succ]
    have hterm : ∀ i ∈ Finset.range q, blockLen n s i = s := fun i hi => by
      have hiq : i < q := Finset.mem_range.mp hi
      have hge : s ≤ n - i * s := by
        have h1 : (i + 1) * s ≤ q * s := Nat.mul_le_mul_right s hiq
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hn : n = q * s + r := by rw [Nat.mul_comm]; omega
        omega
      exact Nat.min_eq_left hge
    have hlast : blockLen n s q = r := by
      unfold blockLen
      have hsub : n - q * s = r := by rw [Nat.mul_comm q s]; omega
      rw [hsub]; exact Nat.min_eq_right (le_of_lt hmod)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, hlast]
    rw [Nat.mul_comm]; omega

/-- Cell count of submatrix `p = (bi, bj)`. -/
@[expose] def subCells (n s : ℕ) (p : Fin (numBlocks n s) × Fin (numBlocks n s)) : ℕ :=
  blockLen n s p.1.val * blockLen n s p.2.val

/-- Product formula for the cell count of submatrix `(bi, bj)`. -/
theorem subCells_eq_mul (n s : ℕ) (bi bj : Fin (numBlocks n s)) :
    subCells n s (bi, bj) = blockLen n s bi.val * blockLen n s bj.val := rfl

/-- Number of 1-entries of `M` inside submatrix `p = (bi, bj)`. -/
def subWeight {n s : ℕ} (M : Fin n × Fin n → Bool)
    (p : Fin (numBlocks n s) × Fin (numBlocks n s)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n =>
    e.1.val / s = p.1.val ∧ e.2.val / s = p.2.val ∧ M e = true).card

/-- `weightMatrix M` equals the cardinality of `{e : Fin n × Fin n | M e = true}`. -/
theorem weightMatrix_eq_card_filter {n : ℕ} (M : Fin n × Fin n → Bool) :
    weightMatrix M = (Finset.univ.filter fun e : Fin n × Fin n => M e = true).card := by
  unfold weightMatrix
  rw [weightVec_eq_card_filter]
  let e := finProdFinEquiv.trans (finCongr (sq n).symm)
  have heq : (Finset.univ.filter fun i : Fin (n ^ 2) => matrixToVecEquiv n M i = true) =
      (Finset.univ.filter fun p : Fin n × Fin n => M p = true).map e.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro h
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      simpa [matrixToVecEquiv, e] using h
    · rintro ⟨p, hp, rfl⟩
      simpa [matrixToVecEquiv, e] using hp
  rw [heq, Finset.card_map]

private theorem sum_subCells {n s : ℕ} (hs : 0 < s) :
    ∑ p : Fin (numBlocks n s) × Fin (numBlocks n s), subCells n s p = n ^ 2 := by
  unfold subCells
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_blockLen hs, ← Finset.sum_mul, sum_blockLen hs, sq]

private theorem sum_subWeight {n s : ℕ} (hs : 0 < s) (M : Fin n × Fin n → Bool) :
    ∑ p : Fin (numBlocks n s) × Fin (numBlocks n s), subWeight (s := s) M p = weightMatrix M := by
  rw [weightMatrix_eq_card_filter]
  have hdiv_lt : ∀ i : Fin n, i.val / s < numBlocks n s := fun i => by
    unfold numBlocks
    exact (Nat.div_lt_iff_lt_mul hs).mpr (by
      have h1 : n ≤ ((n + s - 1) / s) * s := by
        have := Nat.div_add_mod (n + s - 1) s
        have := Nat.mod_lt (n + s - 1) hs
        rw [Nat.mul_comm]; omega
      omega)
  let f : Fin n × Fin n → Fin (numBlocks n s) × Fin (numBlocks n s) :=
    fun e => (⟨e.1.val / s, hdiv_lt e.1⟩, ⟨e.2.val / s, hdiv_lt e.2⟩)
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold subWeight
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.ext_iff, Fin.ext_iff]
  tauto

private theorem subWeight_le_subCells {n s : ℕ} (hs : 0 < s) (M : Fin n × Fin n → Bool)
    (p : Fin (numBlocks n s) × Fin (numBlocks n s)) :
    subWeight (s := s) M p ≤ subCells n s p := by
  unfold subWeight subCells
  have hcard : (Finset.univ.filter fun e : Fin n × Fin n =>
      e.1.val / s = p.1.val ∧ e.2.val / s = p.2.val ∧ M e = true).card ≤
      (Finset.univ.filter fun e : Fin n × Fin n =>
      e.1.val / s = p.1.val ∧ e.2.val / s = p.2.val).card :=
    Finset.card_le_card fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨he.1, he.2.1⟩
  refine hcard.trans ?_
  have hprod : (Finset.univ.filter fun e : Fin n × Fin n =>
      e.1.val / s = p.1.val ∧ e.2.val / s = p.2.val) =
      (Finset.univ.filter fun u : Fin n => u.val / s = p.1.val) ×ˢ
      (Finset.univ.filter fun v : Fin n => v.val / s = p.2.val) := by
    ext ⟨u, v⟩; simp
  rw [hprod, Finset.card_product]
  have h1d : ∀ b : ℕ, (Finset.univ.filter fun u : Fin n => u.val / s = b).card ≤
      blockLen n s b := by
    intro b
    let S := Finset.univ.filter fun u : Fin n => u.val / s = b
    have hinj : ∀ u ∈ S, u.val - b * s < blockLen n s b := fun u hu => by
      have hd : u.val / s = b := (Finset.mem_filter.mp hu).2
      have hdiv := Nat.div_add_mod u.val s
      have hmod := Nat.mod_lt u.val hs
      unfold blockLen
      rw [Nat.lt_min]
      have hmul : b * s = s * (u.val / s) := by rw [hd, Nat.mul_comm]
      have hdm : b * s + u.val % s = u.val := by rw [hmul]; exact hdiv
      have hlt_u : u.val < n := u.isLt
      exact ⟨by omega, by omega⟩
    have hle : S.card ≤ (Finset.range (blockLen n s b)).card := by
      refine Finset.card_le_card_of_injOn (fun u => u.val - b * s)
        (fun u hu => Finset.mem_range.mpr (hinj u hu)) ?_
      intro u₁ hu₁ u₂ hu₂ hEq
      have hd1 : u₁.val / s = b := (Finset.mem_filter.mp hu₁).2
      have hd2 : u₂.val / s = b := (Finset.mem_filter.mp hu₂).2
      have hm1 : b * s ≤ u₁.val := by rw [Nat.mul_comm, ← hd1]; exact Nat.mul_div_le u₁.val s
      have hm2 : b * s ≤ u₂.val := by rw [Nat.mul_comm, ← hd2]; exact Nat.mul_div_le u₂.val s
      have hsub : u₁.val - b * s + b * s = u₂.val - b * s + b * s := congrArg (· + b * s) hEq
      rw [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hm2] at hsub
      exact Fin.ext hsub
    simpa using hle
  exact Nat.mul_le_mul (h1d p.1.val) (h1d p.2.val)

private theorem clog_two_le_logb_add_one {c : ℕ} (hc : 1 ≤ c) :
    (Nat.clog 2 c : ℝ) ≤ Real.logb 2 (c : ℝ) + 1 := by
  by_cases hc1 : c = 1
  · subst hc1; simp
  · have hpos : 0 < Nat.clog 2 c := Nat.clog_pos (by decide) (by omega)
    have hlt : 2 ^ (Nat.clog 2 c - 1) < c := by
      by_contra hge
      have hle : c ≤ 2 ^ (Nat.clog 2 c - 1) := le_of_not_gt hge
      have := Nat.clog_le_of_le_pow hle
      omega
    have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 c - 1)) < (c : ℝ) := by exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hsub : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-- **Vandermonde submatrix compression bound**: the sum of exact combinatorial bit-lengths
`Nat.clog 2 ((r_p * c_p).choose k_p)` over all `numBlocks n s × numBlocks n s` submatrices is at
most `Real.logb 2 ((n ^ 2).choose m) + (numBlocks n s)^2`. -/
theorem submatrix_payload_bits_le {n s : ℕ} (hs : 0 < s) (M : Fin n × Fin n → Bool) :
    ((∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
        Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) : ℕ) : ℝ) ≤
      Real.logb 2 ((n ^ 2).choose (weightMatrix M) : ℝ) + (numBlocks n s : ℝ) ^ 2 := by
  have hch_pos : ∀ p : Fin (numBlocks n s) × Fin (numBlocks n s),
      1 ≤ (subCells n s p).choose (subWeight (s := s) M p) := fun p =>
    Nat.choose_pos (subWeight_le_subCells hs M p)
  have hsum_le : ((∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
      Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) : ℕ) : ℝ) ≤
      (∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
        Real.logb 2 (((subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ)) +
      (numBlocks n s : ℝ) ^ 2 := by
    push_cast
    calc ∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
          (Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) : ℝ)
        ≤ ∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
          (Real.logb 2 (((subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum fun p _ => clog_two_le_logb_add_one (hch_pos p)
      _ = (∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
            Real.logb 2 (((subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ)) +
          (Finset.univ : Finset (Fin (numBlocks n s) × Fin (numBlocks n s))).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by
          congr 1; simp [Fintype.card_prod, sq]
  have hlog_prod : ∀ (S : Finset (Fin (numBlocks n s) × Fin (numBlocks n s)))
      (f : Fin (numBlocks n s) × Fin (numBlocks n s) → ℕ),
      (∀ x ∈ S, 0 < f x) →
      ∑ x ∈ S, Real.logb 2 (f x : ℝ) = Real.logb 2 ((∏ x ∈ S, f x : ℕ) : ℝ) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Nat.cast_mul, Real.logb_mul]
      · rw [ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
      · exact_mod_cast (hf a (Finset.mem_insert_self a S)).ne'
      · have hpos : 0 < ∏ x ∈ S, f x :=
          Finset.prod_pos fun x hx => hf x (Finset.mem_insert_of_mem hx)
        exact_mod_cast hpos.ne'
  have hvand : ∏ p : Fin (numBlocks n s) × Fin (numBlocks n s),
      (subCells n s p).choose (subWeight (s := s) M p) ≤
      (n ^ 2).choose (weightMatrix M) := by
    have h := Nat.prod_choose_le_choose_sum Finset.univ (subCells n s) (subWeight (s := s) M)
    rwa [sum_subCells hs, sum_subWeight hs M] at h
  have hprod_pos : 0 < ∏ p : Fin (numBlocks n s) × Fin (numBlocks n s),
      (subCells n s p).choose (subWeight (s := s) M p) :=
    Finset.prod_pos fun p _ => hch_pos p
  have hprod_pos_r : (0 : ℝ) < ((∏ p : Fin (numBlocks n s) × Fin (numBlocks n s),
      (subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ) := by
    exact_mod_cast hprod_pos
  have hvand_r : ((∏ p : Fin (numBlocks n s) × Fin (numBlocks n s),
      (subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ) ≤
      (((n ^ 2).choose (weightMatrix M) : ℕ) : ℝ) := by
    exact_mod_cast hvand
  calc ((∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
          Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) : ℕ) : ℝ)
      ≤ (∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
          Real.logb 2 (((subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ)) +
        (numBlocks n s : ℝ) ^ 2 := hsum_le
    _ = Real.logb 2 ((∏ p : Fin (numBlocks n s) × Fin (numBlocks n s),
          (subCells n s p).choose (subWeight (s := s) M p) : ℕ) : ℝ) +
        (numBlocks n s : ℝ) ^ 2 := by
        rw [hlog_prod Finset.univ _ (fun p _ => hch_pos p)]
    _ ≤ Real.logb 2 ((n ^ 2).choose (weightMatrix M) : ℝ) + (numBlocks n s : ℝ) ^ 2 := by
        have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos_r hvand_r
        linarith

/-! ## Section 3: Complete Dynamic Uniform-Page Slab Bit-Space Bound (Theorem 3) -/

/-- Super-group size `G = (L + 1) ^ 5` of the uniform-page dynamic slab allocator. -/
@[expose] def slabGroupSize (L : ℕ) : ℕ := (L + 1) ^ 5

/-- Per-page entry floor `K = (L + 1) ^ 2` of the uniform-page dynamic slab allocator. -/
@[expose] def slabChunkCap (L : ℕ) : ℕ := (L + 1) ^ 2

/-- Uniform page size `P = K * s ^ 2` in bits. -/
@[expose] def slabPageBits (s L : ℕ) : ℕ := slabChunkCap L * s ^ 2

/-- Total bit footprint of the complete dynamic succinct dense graph representation of `M`
(uniform-page slab storage of all submatrix codes, per-submatrix handles + reverse owner pointers,
per-super-group chunk pointer tables, `2 * n` row/column chunked `ChoiceDict` summary vectors,
`n` degree counters, Phase-1 group pointer array `A`, and `s × s` lookup/transition tables). -/
@[expose] def denseGraphTotalBits (n s : ℕ) (M : Fin n × Fin n → Bool) : ℕ :=
  let L := Nat.log2 n
  let nb := numBlocks n s
  let nSub := nb ^ 2
  let G := slabGroupSize L
  let K := slabChunkCap L
  let P := slabPageBits s L
  let numSG := (nSub + G - 1) / G
  let payloadExact := ∑ p : Fin nb × Fin nb,
    Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p))
  let payloadSlabOverhead := nSub * (s ^ 2 / K + 1) + numSG * (s ^ 2 + 1) * P
  let handleBits := nSub * (Nat.clog 2 (s ^ 2 + 1) + 2 * Nat.clog 2 (G + 1))
  let ptrTableBits := numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2)
  let summaryBits := 2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1)
  let groupArrayBits := nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2)
  let tableBits := 2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * L + 4)
  payloadExact + payloadSlabOverhead + handleBits + ptrTableBits + summaryBits +
    groupArrayBits + tableBits

private theorem real_log_le_rpow_div {x β : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    Real.log x ≤ x ^ β / β := by
  have h1 : Real.log (x ^ β) ≤ x ^ β - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hβ]
  linarith

private theorem nat_log2_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_r
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h

private theorem logb_lt_nat_log2_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) < (Nat.log2 n + 1 : ℝ) := by
  have hlt : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hlt_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log2 n + 1) := by exact_mod_cast hlt
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn) hlt_r
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_add, Nat.cast_one] at h

private theorem poly6_le_pow_two_mul : ∀ k : ℕ, 15 ≤ k → (k + 1) ^ 6 ≤ 2 ^ (2 * k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h15 : 15 ≤ k
    · have h := ih h15
      have hcube : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by nlinarith [sq_nonneg k]
      have hsq : ((k + 2) ^ 3) ^ 2 ≤ (2 * (k + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hcube 2
      have hmul : (k + 2) ^ 6 ≤ 4 * (k + 1) ^ 6 := by
        calc (k + 2) ^ 6 = ((k + 2) ^ 3) ^ 2 := by ring
          _ ≤ (2 * (k + 1) ^ 3) ^ 2 := hsq
          _ = 4 * (k + 1) ^ 6 := by ring
      have h2 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      calc (k + 1 + 1) ^ 6 = (k + 2) ^ 6 := by ring
        _ ≤ 4 * (k + 1) ^ 6 := hmul
        _ ≤ 4 * 2 ^ (2 * k) := Nat.mul_le_mul_left 4 h
        _ = 2 ^ (2 * (k + 1)) := h2.symm
    · have hk15 : k = 14 := by omega
      subst hk15; norm_num

private theorem poly3_le_pow_two : ∀ k : ℕ, 15 ≤ k → (k + 1) ^ 3 ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h15 : 15 ≤ k
    · have h := ih h15
      have hcube : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by nlinarith [sq_nonneg k]
      calc (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
        _ ≤ 2 * (k + 1) ^ 3 := hcube
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 h
        _ = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
    · have hk15 : k = 14 := by omega
      subst hk15; norm_num

/-- **Theorem 3 (Repaired Space Bound, `main.tex` L779/L898)**:
For EVERY `δ ∈ (1 / 2, 1)`, there exist explicit constants `C > 0` and `n₀ ≥ 16` such that for all
`n ≥ n₀` and EVERY `n × n` adjacency matrix `M` with `m = weightMatrix M` edges (including the
dense regime `m = ⌊n^2 / (log_2 n)^{1 - δ}⌋₊`), setting `s = max 1 ⌊(log_2 n)^{1 - δ}⌋₊`, the
complete dynamic graph representation uses at most
`log_2 (Nat.choose (n ^ 2) m) + C * n ^ 2 / (log_2 n) ^ (1 - δ)` bits. -/
theorem theorem3_space_bound {δ : ℝ} (hδ1 : 1 / 2 < δ) (hδ2 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ n ≥ n₀, ∀ M : Fin n × Fin n → Bool,
        let s := max 1 ⌊(Real.logb 2 (n : ℝ)) ^ (1 - δ)⌋₊
        (denseGraphTotalBits n s M : ℝ) ≤
          Real.logb 2 ((n ^ 2).choose (weightMatrix M) : ℝ) +
            C * (n : ℝ) ^ 2 / (Real.logb 2 (n : ℝ)) ^ (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have hα : 0 < 2 * δ - 1 := by linarith
  let L₀ : ℕ :=
    max 16 (max (⌈(2 : ℝ) ^ (1 / (1 - δ))⌉₊ + 1) (⌈(2 : ℝ) ^ (1 / (2 * δ - 1))⌉₊ + 1))
  let n₀ : ℕ := 2 ^ L₀
  have hL0_16 : 16 ≤ L₀ := le_max_left _ _
  have hn0_16 : 16 ≤ n₀ := by
    have : 2 ^ 4 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let Klog : ℝ := 1 / ((1 - δ) * Real.log 2) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKlog_pos : 0 < Klog := by positivity
  let C : ℝ := 2000 * Klog + 2000
  refine ⟨C, by positivity, n₀, hn0_16, fun n hn M => ?_⟩
  dsimp only
  set x : ℝ := Real.logb 2 (n : ℝ)
  set y : ℝ := x ^ (1 - δ)
  set s : ℕ := max 1 ⌊y⌋₊
  set L : ℕ := Nat.log2 n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_ge_L0 : (L₀ : ℝ) ≤ x := by
    have hpow : (2 : ℝ) ^ L₀ ≤ (n : ℝ) := by exact_mod_cast hn
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have hx_ge_16 : (16 : ℝ) ≤ x := le_trans (by exact_mod_cast hL0_16) hx_ge_L0
  have hx_pos : 0 < x := by linarith
  have hL_le_x : (L : ℝ) ≤ x := nat_log2_le_logb hn1
  have hx_lt_L1 : x < (L : ℝ) + 1 := logb_lt_nat_log2_succ hn1
  have hL_ge_15 : 15 ≤ L := by
    have : (15 : ℝ) < (L : ℝ) := by linarith
    have : 15 < L := by exact_mod_cast this
    omega
  have hL1_le_2x : (L : ℝ) + 1 ≤ 2 * x := by linarith
  have hy_ge_2 : 2 ≤ y := by
    have h1 : (2 : ℝ) ^ (1 / (1 - δ)) ≤ x := by
      have hc : (2 : ℝ) ^ (1 / (1 - δ)) ≤ (⌈(2 : ℝ) ^ (1 / (1 - δ))⌉₊ : ℝ) := Nat.le_ceil _
      have hl : ⌈(2 : ℝ) ^ (1 / (1 - δ))⌉₊ + 1 ≤ L₀ :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hl' : (⌈(2 : ℝ) ^ (1 / (1 - δ))⌉₊ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hr := Real.rpow_le_rpow (by positivity) h1 (le_of_lt h1δ)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt h1δ),
      Real.rpow_one] at hr
  have hy_pos : 0 < y := by linarith
  have hy2_le : y ^ 2 ≤ x / 2 := by
    have h1 : (2 : ℝ) ^ (1 / (2 * δ - 1)) ≤ x := by
      have hc : (2 : ℝ) ^ (1 / (2 * δ - 1)) ≤ (⌈(2 : ℝ) ^ (1 / (2 * δ - 1))⌉₊ : ℝ) := Nat.le_ceil _
      have hl : ⌈(2 : ℝ) ^ (1 / (2 * δ - 1))⌉₊ + 1 ≤ L₀ :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hl' : (⌈(2 : ℝ) ^ (1 / (2 * δ - 1))⌉₊ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hr := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hα)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hα),
      Real.rpow_one] at hr
    have hmul : y ^ 2 * x ^ (2 * δ - 1) = x := by
      have hsq : y ^ 2 = x ^ (2 * (1 - δ)) := by
        rw [show (y ^ 2 : ℝ) = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (le_of_lt hx_pos)]
        congr 1; ring
      rw [hsq, ← Real.rpow_add hx_pos]
      have hexp : 2 * (1 - δ) + (2 * δ - 1) = 1 := by ring
      rw [hexp, Real.rpow_one]
    have h2 : y ^ 2 * 2 ≤ y ^ 2 * x ^ (2 * δ - 1) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg y)
    linarith
  have hfl_ge1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hs_eq : s = ⌊y⌋₊ := Nat.max_eq_right hfl_ge1
  have hs_le_y : (s : ℝ) ≤ y := by rw [hs_eq]; exact Nat.floor_le (le_of_lt hy_pos)
  have hy_le_2s : y ≤ 2 * (s : ℝ) := by
    have hlt := Nat.sub_one_lt_floor y
    rw [hs_eq]; linarith
  have hs_pos : 0 < s := by omega
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs2_le_half_x : (s : ℝ) ^ 2 ≤ x / 2 := by
    have hsq : (s : ℝ) ^ 2 ≤ y ^ 2 := by
      simpa only [sq] using mul_le_mul hs_le_y hs_le_y (le_of_lt hs_pos_r) (le_of_lt hy_pos)
    linarith
  have hs2_le_L1 : s ^ 2 ≤ L + 1 := by
    have : ((s ^ 2 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h2pow_x : (2 : ℝ) ^ x = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hL3_le_n_nat : (L + 1) ^ 3 ≤ n :=
    (poly3_le_pow_two L hL_ge_15).trans (Nat.log2_self_le (by omega))
  have hL1_le_n : (L : ℝ) + 1 ≤ (n : ℝ) / 4 := by
    have h4sq : 4 ≤ (L + 1) ^ 2 := by nlinarith
    have h4 : 4 * (L + 1) ≤ (L + 1) ^ 3 := by
      calc 4 * (L + 1) ≤ (L + 1) ^ 2 * (L + 1) := Nat.mul_le_mul_right (L + 1) h4sq
        _ = (L + 1) ^ 3 := by ring
    have : ((4 * (L + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4.trans hL3_le_n_nat
    push_cast at this; linarith
  have hs_le_n : (s : ℝ) ≤ (n : ℝ) / 4 := by
    have hs_le_s2 : s ≤ s ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right s hs_pos
    have : (s : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hs_le_s2.trans hs2_le_L1
    linarith
  set nb := numBlocks n s
  have hnb_le : (nb : ℝ) ≤ 2 * (n : ℝ) / (s : ℝ) := by
    have h1 : nb ≤ n / s + 1 := by
      unfold nb numBlocks
      have hle : n + s - 1 ≤ n + 1 * s := by omega
      calc (n + s - 1) / s ≤ (n + 1 * s) / s := Nat.div_le_div_right hle
        _ = n / s + 1 := Nat.add_mul_div_right n 1 hs_pos
    have h2 : ((n / s : ℕ) : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n s
    have hdiv : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := (le_div_iff₀ hs_pos_r).mpr h2
    have h1r : (nb : ℝ) ≤ ((n / s : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (s : ℝ) := (le_div_iff₀ hs_pos_r).mpr (by linarith)
    have h2eq : 2 * (n : ℝ) / (s : ℝ) = (n : ℝ) / (s : ℝ) + (n : ℝ) / (s : ℝ) := by ring
    linarith
  have hnb_le_y : (nb : ℝ) ≤ 4 * (n : ℝ) / y := by
    calc (nb : ℝ) ≤ 2 * (n : ℝ) / (s : ℝ) := hnb_le
      _ ≤ 2 * (n : ℝ) / (y / 2) := by gcongr; linarith
      _ = 4 * (n : ℝ) / y := by ring
  set T : ℝ := (n : ℝ) ^ 2 / y
  have hT_pos : 0 < T := by positivity
  have hnb2_le : (nb : ℝ) ^ 2 ≤ 16 * T / y := by
    have hsq : (nb : ℝ) ^ 2 ≤ (4 * (n : ℝ) / y) ^ 2 := by
      simpa only [sq] using mul_le_mul hnb_le_y hnb_le_y (Nat.cast_nonneg nb) (by positivity)
    calc (nb : ℝ) ^ 2 ≤ (4 * (n : ℝ) / y) ^ 2 := hsq
      _ = 16 * T / y := by simp only [T]; ring
  have hnb2_le_T : (nb : ℝ) ^ 2 ≤ 8 * T := by
    have : 16 * T / y ≤ 16 * T / 2 := by gcongr
    linarith
  have hpayload := submatrix_payload_bits_le hs_pos M
  have hlogL1_le : Real.logb 2 ((L : ℝ) + 1) ≤ 2 * Klog * y := by
    have h1 : Real.log ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ (1 - δ) / (1 - δ) :=
      real_log_le_rpow_div (by positivity) h1δ
    have h2 : ((L : ℝ) + 1) ^ (1 - δ) ≤ (2 * x) ^ (1 - δ) :=
      Real.rpow_le_rpow (by positivity) hL1_le_2x (le_of_lt h1δ)
    have h3 : (2 * x) ^ (1 - δ) = (2 : ℝ) ^ (1 - δ) * y :=
      Real.mul_rpow (by norm_num) (le_of_lt hx_pos)
    have h4 : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h5 : Real.logb 2 ((L : ℝ) + 1) = Real.log ((L : ℝ) + 1) / Real.log 2 := rfl
    rw [h5, div_le_iff₀ hlog2]
    have hK : 1 / ((1 - δ) * Real.log 2) ≤ Klog := by simp only [Klog]; linarith
    have hK' : 1 / (1 - δ) ≤ Klog * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hK (le_of_lt hlog2)
      have hcancel : 1 / ((1 - δ) * Real.log 2) * Real.log 2 = 1 / (1 - δ) := by
        field_simp [ne_of_gt h1δ, ne_of_gt hlog2]
      rwa [hcancel] at hmul
    calc Real.log ((L : ℝ) + 1)
        ≤ ((L : ℝ) + 1) ^ (1 - δ) / (1 - δ) := h1
      _ ≤ (2 * y) / (1 - δ) := by
          gcongr; calc ((L : ℝ) + 1) ^ (1 - δ) ≤ (2 * x) ^ (1 - δ) := h2
            _ = (2 : ℝ) ^ (1 - δ) * y := h3
            _ ≤ 2 * y := mul_le_mul_of_nonneg_right h4 (le_of_lt hy_pos)
      _ = 2 * (1 / (1 - δ)) * y := by ring
      _ ≤ 2 * (Klog * Real.log 2) * y := by
          have := mul_le_mul_of_nonneg_left hK' (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right this (le_of_lt hy_pos)
      _ = 2 * Klog * y * Real.log 2 := by ring
  have hy_le_x : y ≤ x := by
    calc y = x ^ (1 - δ) := rfl
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have hL5_le_T : ((L + 1 : ℕ) : ℝ) ^ 5 ≤ T := by
    have h6 : (L + 1) ^ 6 ≤ n ^ 2 := by
      calc (L + 1) ^ 6 ≤ 2 ^ (2 * L) := poly6_le_pow_two_mul L hL_ge_15
        _ = (2 ^ L) ^ 2 := by rw [Nat.mul_comm, pow_mul]
        _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) 2
    have h6r : ((L + 1 : ℕ) : ℝ) ^ 6 ≤ (n : ℝ) ^ 2 := by exact_mod_cast h6
    have hy_le_L1 : y ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    simp only [T]; rw [le_div_iff₀ hy_pos]
    calc ((L + 1 : ℕ) : ℝ) ^ 5 * y
        ≤ ((L + 1 : ℕ) : ℝ) ^ 5 * ((L + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hy_le_L1 (by positivity)
      _ = ((L + 1 : ℕ) : ℝ) ^ 6 := by ring
      _ ≤ (n : ℝ) ^ 2 := h6r
  unfold denseGraphTotalBits slabGroupSize slabChunkCap slabPageBits
  dsimp only
  set G := (L + 1) ^ 5
  set K := (L + 1) ^ 2
  set P := K * s ^ 2
  set numSG := (nb ^ 2 + G - 1) / G
  have hG_pos : 0 < G := by positivity
  have hK_pos : 0 < K := by positivity
  have hnumSG_le : (numSG : ℝ) ≤ (nb : ℝ) ^ 2 / (G : ℝ) + 1 := by
    have h1 : numSG ≤ nb ^ 2 / G + 1 := by
      unfold numSG
      have hle : nb ^ 2 + G - 1 ≤ nb ^ 2 + 1 * G := by omega
      calc (nb ^ 2 + G - 1) / G ≤ (nb ^ 2 + 1 * G) / G := Nat.div_le_div_right hle
        _ = nb ^ 2 / G + 1 := Nat.add_mul_div_right _ 1 hG_pos
    have h2 : ((nb ^ 2 / G : ℕ) : ℝ) ≤ (nb : ℝ) ^ 2 / (G : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (nb ^ 2) G
    have h1r : (numSG : ℝ) ≤ ((nb ^ 2 / G : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  -- Term 1b: slab overhead
  have ht1b : ((nb ^ 2 * (s ^ 2 / K + 1) + numSG * (s ^ 2 + 1) * P : ℕ) : ℝ) ≤ 40 * T := by
    have hsK : s ^ 2 / K = 0 := Nat.div_eq_of_lt (by
      have : L + 1 < (L + 1) ^ 2 := by nlinarith
      omega)
    rw [hsK, zero_add, mul_one]
    have hP_le : (P : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ 3 := by
      have : P ≤ (L + 1) ^ 3 := by
        calc K * s ^ 2 ≤ (L + 1) ^ 2 * (L + 1) := Nat.mul_le_mul_left _ hs2_le_L1
          _ = (L + 1) ^ 3 := by ring
      exact_mod_cast this
    have hs2p1 : ((s ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) := by
      have : s ^ 2 + 1 ≤ 2 * (L + 1) := by omega
      exact_mod_cast this
    have hG_r : (G : ℝ) = ((L + 1 : ℕ) : ℝ) ^ 5 := by exact_mod_cast rfl
    have hnum_P : (numSG : ℝ) * ((s ^ 2 + 1 : ℕ) : ℝ) * (P : ℝ) ≤ 20 * T := by
      have hmul1 : ((s ^ 2 + 1 : ℕ) : ℝ) * (P : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) ^ 4 := by
        calc ((s ^ 2 + 1 : ℕ) : ℝ) * (P : ℝ)
            ≤ (2 * ((L + 1 : ℕ) : ℝ)) * ((L + 1 : ℕ) : ℝ) ^ 3 :=
              mul_le_mul hs2p1 hP_le (by positivity) (by positivity)
          _ = 2 * ((L + 1 : ℕ) : ℝ) ^ 4 := by ring
      calc (numSG : ℝ) * ((s ^ 2 + 1 : ℕ) : ℝ) * (P : ℝ)
          = (numSG : ℝ) * (((s ^ 2 + 1 : ℕ) : ℝ) * (P : ℝ)) := by ring
        _ ≤ ((nb : ℝ) ^ 2 / (G : ℝ) + 1) * (2 * ((L + 1 : ℕ) : ℝ) ^ 4) :=
            mul_le_mul hnumSG_le hmul1 (by positivity) (by positivity)
        _ = 2 * (nb : ℝ) ^ 2 / ((L + 1 : ℕ) : ℝ) + 2 * ((L + 1 : ℕ) : ℝ) ^ 4 := by
            rw [hG_r]; field_simp
        _ ≤ 2 * (nb : ℝ) ^ 2 + 2 * ((L + 1 : ℕ) : ℝ) ^ 5 := by
            have hL1_ge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + 1)
            have h1 : 2 * (nb : ℝ) ^ 2 / ((L + 1 : ℕ) : ℝ) ≤ 2 * (nb : ℝ) ^ 2 :=
              div_le_self (by positivity) hL1_ge1
            have h2 : ((L + 1 : ℕ) : ℝ) ^ 4 ≤ ((L + 1 : ℕ) : ℝ) ^ 5 := by
              have : (L + 1) ^ 4 ≤ (L + 1) ^ 5 :=
                Nat.pow_le_pow_right (by omega) (by decide)
              exact_mod_cast this
            linarith only [h1, h2]
        _ ≤ 2 * (8 * T) + 2 * T := by linarith only [hnb2_le_T, hL5_le_T]
        _ ≤ 20 * T := by linarith only [hT_pos]
    push_cast at hnum_P ⊢; linarith only [hnb2_le_T, hnum_P, hT_pos]
  -- Term 2: handle bits
  have ht2 : ((nb ^ 2 * (Nat.clog 2 (s ^ 2 + 1) + 2 * Nat.clog 2 (G + 1)) : ℕ) : ℝ) ≤
      500 * Klog * T := by
    have hc1 : (Nat.clog 2 (s ^ 2 + 1) : ℝ) ≤ Real.logb 2 ((L : ℝ) + 1) + 2 := by
      have h1 : (Nat.clog 2 (s ^ 2 + 1) : ℝ) ≤ Real.logb 2 ((s ^ 2 + 1 : ℕ) : ℝ) + 1 :=
        clog_two_le_logb_add_one (by omega)
      have h2 : ((s ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) + 1) := by
        have : s ^ 2 + 1 ≤ 2 * (L + 1) := by omega
        exact_mod_cast this
      have h3 : Real.logb 2 ((s ^ 2 + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * ((L : ℝ) + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num)] at h3
      linarith only [h1, h3]
    have hc2 : (Nat.clog 2 (G + 1) : ℝ) ≤ 5 * Real.logb 2 ((L : ℝ) + 1) + 2 := by
      have h1 : (Nat.clog 2 (G + 1) : ℝ) ≤ Real.logb 2 ((G + 1 : ℕ) : ℝ) + 1 :=
        clog_two_le_logb_add_one (by omega)
      have h2 : ((G + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) + 1) ^ 5 := by
        have hG1 : 1 ≤ (L + 1) ^ 5 := Nat.one_le_pow 5 (L + 1) (Nat.succ_pos L)
        have : G + 1 ≤ 2 * (L + 1) ^ 5 := by unfold G; omega
        exact_mod_cast this
      have h3 : Real.logb 2 ((G + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * ((L : ℝ) + 1) ^ 5) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h3
      push_cast at h1 h3; linarith only [h1, h3]
    have hK1 : 1 ≤ Klog := le_add_of_nonneg_left (by positivity)
    have h6_le : (6 : ℝ) ≤ 6 * Klog * y := by
      have hky : 1 ≤ Klog * y := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ Klog * y := mul_le_mul hK1 (by linarith only [hy_ge_2])
              (by norm_num) (le_of_lt hKlog_pos)
      linarith only [hky]
    have hsum_c : (Nat.clog 2 (s ^ 2 + 1) : ℝ) + 2 * (Nat.clog 2 (G + 1) : ℝ) ≤ 28 * Klog * y := by
      linarith only [hc1, hc2, hlogL1_le, h6_le]
    push_cast
    calc (nb : ℝ) ^ 2 * ((Nat.clog 2 (s ^ 2 + 1) : ℝ) + 2 * (Nat.clog 2 (G + 1) : ℝ))
        ≤ (16 * T / y) * (28 * Klog * y) :=
          mul_le_mul hnb2_le hsum_c (by positivity) (by positivity)
      _ = 448 * Klog * T := by field_simp; ring
      _ ≤ 500 * Klog * T := by
          have hKT : 0 ≤ Klog * T := mul_nonneg (le_of_lt hKlog_pos) (le_of_lt hT_pos)
          linarith only [hKT]
  -- Term 3: super-group chunk pointer tables
  have ht3 : ((numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) : ℝ) ≤
      200 * T := by
    have hGK : (G + K - 1) / K + 1 ≤ 2 * (L + 1) ^ 3 := by
      have hG_eq : G = (L + 1) ^ 3 * K := by unfold G K; ring
      have h1 : (G + K - 1) / K ≤ (L + 1) ^ 3 + 1 := by
        have hle : G + K - 1 ≤ (L + 1) ^ 3 * K + 1 * K := by rw [hG_eq]; omega
        calc (G + K - 1) / K ≤ ((L + 1) ^ 3 * K + 1 * K) / K := Nat.div_le_div_right hle
          _ = (L + 1) ^ 3 + 1 := by rw [← Nat.add_mul, Nat.mul_div_cancel _ hK_pos]
      have : 2 ≤ (L + 1) ^ 3 := by
        have : 2 ≤ L + 1 := by omega
        calc 2 ≤ L + 1 := this
          _ = (L + 1) ^ 1 := (pow_one _).symm
          _ ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hfac : ((s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) ≤ 8 * (L + 1) ^ 5 := by
      have hs1 : s ^ 2 + 1 ≤ 2 * (L + 1) := by omega
      have h2L : 2 * L + 2 = 2 * (L + 1) := by omega
      calc (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2)
          ≤ (2 * (L + 1)) * (2 * (L + 1) ^ 3) * (2 * (L + 1)) := by
            rw [h2L]; exact Nat.mul_le_mul (Nat.mul_le_mul hs1 hGK) le_rfl
        _ = 8 * (L + 1) ^ 5 := by ring
    have hfac_r : (((s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) : ℝ) ≤ 8 * (G : ℝ) := by
      exact_mod_cast hfac
    have hrew : ((numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) : ℝ) =
        (numSG : ℝ) * (((s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hrew]
    calc (numSG : ℝ) * (((s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) : ℝ)
        ≤ ((nb : ℝ) ^ 2 / (G : ℝ) + 1) * (8 * (G : ℝ)) :=
          mul_le_mul hnumSG_le hfac_r (by positivity) (by positivity)
      _ = 8 * (nb : ℝ) ^ 2 + 8 * (G : ℝ) := by field_simp
      _ ≤ 8 * (8 * T) + 8 * T := by
          have hGT : (G : ℝ) ≤ T := by simpa [G] using hL5_le_T
          linarith only [hnb2_le_T, hGT]
      _ ≤ 200 * T := by linarith only [hT_pos]
  -- Term 4: summary ChoiceDicts + degree counters + Phase-1 group array A
  have ht4 : ((2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1) +
      nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) : ℕ) : ℝ) ≤ 200 * T := by
    have hnb_le_2L1 : nb ≤ 2 ^ (L + 1) := by
      have hnb_le_n : nb ≤ n := by
        unfold nb numBlocks
        have : n + s - 1 ≤ n * s + (s - 1) := by
          have : n ≤ n * s := Nat.le_mul_of_pos_right n hs_pos; omega
        calc (n + s - 1) / s ≤ (n * s + (s - 1)) / s := Nat.div_le_div_right this
          _ = n + (s - 1) / s := by rw [Nat.mul_comm, Nat.mul_add_div hs_pos]
          _ = n := by rw [Nat.div_eq_of_lt (by omega)]; omega
      have hlt : n < 2 ^ (L + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      omega
    have hcd := ChoiceDict.bitSize_le (Nat.succ_pos L) hnb_le_2L1
    have hcd_r : (ChoiceDict.bitSize nb (L + 1) : ℝ) ≤ 4 * (nb : ℝ) + 4 * ((L : ℝ) + 1) := by
      have h1 : (ChoiceDict.bitSize nb (L + 1) : ℝ) ≤
          (nb : ℝ) + (2 * ((L : ℝ) + 1) + 3) * (((nb / (L + 1) : ℕ) : ℝ) + 1) +
          (((L : ℝ) + 1) + 1) := by
        have h' : (ChoiceDict.bitSize nb (L + 1) : ℝ) ≤
            ((nb + (2 * (L + 1) + 3) * (nb / (L + 1) + 1) + ((L + 1) + 1) : ℕ) : ℝ) := by
          exact_mod_cast hcd
        push_cast at h'; exact h'
      have hdiv : ((nb / (L + 1) : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ (nb : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self nb (L + 1)
      have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hdiv' : ((nb / (L + 1) : ℕ) : ℝ) ≤ (nb : ℝ) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ hL1_pos]; simpa using hdiv
      have hL15 : (15 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_15
      have hmul : (2 * ((L : ℝ) + 1) + 3) * ((nb / (L + 1) : ℕ) : ℝ) ≤ 3 * (nb : ℝ) := by
        calc (2 * ((L : ℝ) + 1) + 3) * ((nb / (L + 1) : ℕ) : ℝ)
            ≤ (3 * ((L : ℝ) + 1)) * ((nb : ℝ) / ((L : ℝ) + 1)) :=
              mul_le_mul (by linarith only [hL15]) hdiv' (by positivity) (by positivity)
          _ = 3 * (nb : ℝ) := by field_simp
      linarith only [h1, hmul, hL15]
    have hnL1_le_T : (n : ℝ) * ((L : ℝ) + 1) ≤ T := by
      have hL2_le_n : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
        have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        exact_mod_cast h2.trans hL3_le_n_nat
      have hy_le_L1 : y ≤ (L : ℝ) + 1 := by linarith only [hy_le_x, hx_lt_L1]
      simp only [T]; rw [le_div_iff₀ hy_pos]
      calc (n : ℝ) * ((L : ℝ) + 1) * y
          ≤ (n : ℝ) * ((L : ℝ) + 1) * ((L : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hy_le_L1 (by positivity)
        _ = (n : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hL2_le_n (le_of_lt hn_pos)
        _ = (n : ℝ) ^ 2 := by ring
    have h2n_nb : (n : ℝ) * (nb : ℝ) ≤ 4 * T := by
      calc (n : ℝ) * (nb : ℝ)
          ≤ (n : ℝ) * (4 * (n : ℝ) / y) := mul_le_mul_of_nonneg_left hnb_le_y (le_of_lt hn_pos)
        _ = 4 * T := by simp only [T]; ring
    have hgrp : ((nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) : ℕ) : ℝ) ≤ 16 * T := by
      have h1 : (n + (L + 1) - 1) / (L + 1) ≤ n / (L + 1) + 1 := by
        have hle : n + (L + 1) - 1 ≤ n + 1 * (L + 1) := by omega
        calc (n + (L + 1) - 1) / (L + 1)
            ≤ (n + 1 * (L + 1)) / (L + 1) := Nat.div_le_div_right hle
          _ = n / (L + 1) + 1 := Nat.add_mul_div_right n 1 (Nat.succ_pos L)
      have hmul_le : ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) ≤ 4 * n := by
        have h2 : (n / (L + 1)) * (L + 1) ≤ n := Nat.div_mul_le_self n (L + 1)
        have hL_le_n : L + 1 ≤ n := by
          have : L + 1 ≤ (L + 1) ^ 3 := by
            simpa only [pow_one] using
              Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (by decide : 1 ≤ 3)
          exact this.trans hL3_le_n_nat
        calc ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2)
            ≤ (n / (L + 1) + 1) * (2 * (L + 1)) := Nat.mul_le_mul h1 (by omega)
          _ = 2 * ((n / (L + 1)) * (L + 1)) + 2 * (L + 1) := by ring
          _ ≤ 2 * n + 2 * n := by omega
          _ = 4 * n := by ring
      have hmul_r : ((nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) : ℕ) : ℝ) ≤
          (nb : ℝ) * (4 * (n : ℝ)) := by
        have : nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) =
            nb * (((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2)) := by ring
        rw [this]
        exact_mod_cast Nat.mul_le_mul_left nb hmul_le
      linarith only [hmul_r, h2n_nb]
    have hsum_part : ((2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1) : ℕ) : ℝ) ≤ 41 * T := by
      push_cast
      have h2cd := mul_le_mul_of_nonneg_left hcd_r (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
      linarith only [h2cd, h2n_nb, hnL1_le_T]
    have hsplit : ((2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1) +
        nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) : ℕ) : ℝ) =
        ((2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1) : ℕ) : ℝ) +
        ((nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hsplit]; linarith only [hsum_part, hgrp, hT_pos]
  -- Term 5: lookup and transition tables
  have ht5 : ((2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) ≤ 8 * T := by
    have h2s2 : ((2 ^ (s ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : ((2 ^ (s ^ 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((s : ℝ) ^ 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; rfl
      rw [h1, ← h2pow_x]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hs2_le_half_x, hx_pos])
    have hfac : ((s ^ 2 + 1) * (4 * L + 4) : ℕ) ≤ 8 * (L + 1) ^ 2 := by
      have hs1 : s ^ 2 + 1 ≤ 2 * (L + 1) := by omega
      calc (s ^ 2 + 1) * (4 * L + 4) ≤ (2 * (L + 1)) * (4 * (L + 1)) :=
            Nat.mul_le_mul hs1 (by omega)
        _ = 8 * (L + 1) ^ 2 := by ring
    have hL3_le_n : ((L + 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hL3_le_n_nat
    have hy_le_L1 : y ≤ ((L + 1 : ℕ) : ℝ) := by push_cast; linarith only [hy_le_x, hx_lt_L1]
    have h8 : (((s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) ≤ 8 * (n : ℝ) / y := by
      rw [le_div_iff₀ hy_pos]
      have hfac_r : (((s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) ≤ 8 * ((L + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hfac
      calc (((s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) * y
          ≤ (8 * ((L + 1 : ℕ) : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) :=
            mul_le_mul hfac_r hy_le_L1 (le_of_lt hy_pos) (by positivity)
        _ = 8 * ((L + 1 : ℕ) : ℝ) ^ 3 := by ring
        _ ≤ 8 * (n : ℝ) := by linarith only [hL3_le_n]
    have hrew : ((2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) =
        ((2 ^ (s ^ 2) : ℕ) : ℝ) * (((s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hrew]
    calc ((2 ^ (s ^ 2) : ℕ) : ℝ) * (((s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ)
        ≤ (n : ℝ) * (8 * (n : ℝ) / y) := mul_le_mul h2s2 h8 (by positivity) (by positivity)
      _ = 8 * T := by simp only [T]; ring
  have hsum_cast : ((∑ p : Fin nb × Fin nb,
      Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) +
      (nb ^ 2 * (s ^ 2 / K + 1) + numSG * (s ^ 2 + 1) * P) +
      nb ^ 2 * (Nat.clog 2 (s ^ 2 + 1) + 2 * Nat.clog 2 (G + 1)) +
      numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) +
      (2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1)) +
      nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) +
      2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) =
      ((∑ p : Fin nb × Fin nb,
        Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) : ℕ) : ℝ) +
      ((nb ^ 2 * (s ^ 2 / K + 1) + numSG * (s ^ 2 + 1) * P : ℕ) : ℝ) +
      ((nb ^ 2 * (Nat.clog 2 (s ^ 2 + 1) + 2 * Nat.clog 2 (G + 1)) : ℕ) : ℝ) +
      ((numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) : ℕ) : ℝ) +
      ((2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1) +
        nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) : ℕ) : ℝ) +
      ((2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) := by
    push_cast; ring
  have hrew_goal :
      ((∑ p : Fin (numBlocks n s) × Fin (numBlocks n s),
          Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) +
        (numBlocks n s ^ 2 * (s ^ 2 / K + 1) +
          numSG * (s ^ 2 + 1) * (slabChunkCap n.log2 * s ^ 2)) +
        numBlocks n s ^ 2 * (Nat.clog 2 (s ^ 2 + 1) + 2 * Nat.clog 2 (G + 1)) +
        numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * n.log2 + 2) +
        (2 * n * ChoiceDict.bitSize (numBlocks n s) (n.log2 + 1) + n * (n.log2 + 1)) +
        numBlocks n s * ((n + (n.log2 + 1) - 1) / (n.log2 + 1)) * (2 * n.log2 + 2) +
        2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * n.log2 + 4) : ℕ) : ℝ) =
      ((∑ p : Fin nb × Fin nb,
          Nat.clog 2 ((subCells n s p).choose (subWeight (s := s) M p)) +
        (nb ^ 2 * (s ^ 2 / K + 1) + numSG * (s ^ 2 + 1) * P) +
        nb ^ 2 * (Nat.clog 2 (s ^ 2 + 1) + 2 * Nat.clog 2 (G + 1)) +
        numSG * (s ^ 2 + 1) * ((G + K - 1) / K + 1) * (2 * L + 2) +
        (2 * n * ChoiceDict.bitSize nb (L + 1) + n * (L + 1)) +
        nb * ((n + (L + 1) - 1) / (L + 1)) * (2 * L + 2) +
        2 ^ (s ^ 2) * (s ^ 2 + 1) * (4 * L + 4) : ℕ) : ℝ) := by
    rfl
  rw [hrew_goal, hsum_cast]
  have hC_ge : 8 + 40 + 500 * Klog + 200 + 200 + 8 ≤ C := by
    simp only [C]; linarith only [hKlog_pos]
  have hCT : (8 + 40 + 500 * Klog + 200 + 200 + 8) * T ≤ C * T :=
    mul_le_mul_of_nonneg_right hC_ge (le_of_lt hT_pos)
  have hT_eq : C * (n : ℝ) ^ 2 / y = C * T := by simp only [T]; ring
  rw [hT_eq]
  linarith only [hpayload, hnb2_le_T, ht1b, ht2, ht3, ht4, ht5, hCT]

end Papers.arxiv_1803_09675
