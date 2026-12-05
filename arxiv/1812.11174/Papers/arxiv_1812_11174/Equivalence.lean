module

public import Papers.arxiv_1812_11174.BinaryPartition
public import Papers.arxiv_1812_11174.SternBrocotSum

/-!
# Equivalence of the Sixth Binary Partition Function and Stern–Brocot Partial Sums

Main theorem of Michael J. Collins and David Wilson, *Equivalence of OEIS A007729 and A174868*
(`EquivSeq.tex`, `arXiv:1812.11174v1`): the zero-prepended sixth binary partition sequence
$\hat{b}_k$ coincides with the partial sums $\sigma_k = \sum_{i=0}^k s_i$ of the Stern–Brocot
sequence $s_i$ (`sternBrocotSeq`), and hence $b_k = \sigma_{k+1}$ for all $k \in \mathbb{N}$
(establishing the equivalence of OEIS A007729 and OEIS A174868 aside from the initial zero term).

## Main declarations

- **Dyadic recurrence uniqueness (`Papers.arxiv_1812_11174`)**: `eq_of_dyadic_recurrence`.
- **Sequence equivalence (OEIS A007729 and OEIS A174868)**:
  `sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum`,
  `sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum_fun`,
  `sixthBinaryPartition_eq_sternBrocotPartialSum_succ`,
  `sixthBinaryPartition_eq_sum_sternBrocotSeq`,
  `sixthBinaryPartitionRaw_eq_sternBrocotPartialSum`,
  `sixthBinaryPartitionRaw_eq_sum_sternBrocotSeq`,
  `card_sixthBinaryPartitions_eq_sternBrocotPartialSum`,
  `card_sixthBinaryPartitions_two_mul_eq_sum_sternBrocotSeq`.
- **18-term prefix verification (`EquivSeq.tex` Abstract)**:
  `map_sternBrocotPartialSum_range_eighteen`, `map_sixthBinaryPartitionPrepended_range_eighteen`.

## Source correspondence

Corresponds to `EquivSeq.tex` (`lines 20–22, 45–50`):
- `line 50`: `eq_of_dyadic_recurrence`, `sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum`,
  `sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum_fun`.
- `lines 20–22`: `sixthBinaryPartition_eq_sternBrocotPartialSum_succ`,
  `sixthBinaryPartition_eq_sum_sternBrocotSeq`, `sixthBinaryPartitionRaw_eq_sternBrocotPartialSum`,
  `sixthBinaryPartitionRaw_eq_sum_sternBrocotSeq`,
  `card_sixthBinaryPartitions_eq_sternBrocotPartialSum`,
  `card_sixthBinaryPartitions_two_mul_eq_sum_sternBrocotSeq`,
  `map_sternBrocotPartialSum_range_eighteen`, `map_sixthBinaryPartitionPrepended_range_eighteen`.
-/

public section

open scoped Finset

namespace Papers.arxiv_1812_11174

/-! ### Uniqueness for the Two-Step Dyadic Recurrence -/

/-- Any two sequences valued in an additive commutative monoid `M` that agree at `0` and `1` and
satisfy `f (2 * k) = 2 • f k + f (k - 1)` and `f (2 * k + 1) = 2 • f k + f (k + 1)` for all
`k ≥ 1` are equal everywhere on `ℕ`. -/
theorem eq_of_dyadic_recurrence {M : Type*} [AddCommMonoid M] {f g : ℕ → M}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf_even : ∀ k, 1 ≤ k → f (2 * k) = 2 • f k + f (k - 1))
    (hg_even : ∀ k, 1 ≤ k → g (2 * k) = 2 • g k + g (k - 1))
    (hf_odd : ∀ k, 1 ≤ k → f (2 * k + 1) = 2 • f k + f (k + 1))
    (hg_odd : ∀ k, 1 ≤ k → g (2 * k + 1) = 2 • g k + g (k + 1)) (n : ℕ) :
    f n = g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    · rcases Nat.even_or_odd' (m + 2) with ⟨k, heven | hodd⟩
      · have hk1 : 1 ≤ k := by omega
        rw [heven, hf_even k hk1, hg_even k hk1, ih k (by omega), ih (k - 1) (by omega)]
      · have hk1 : 1 ≤ k := by omega
        rw [hodd, hf_odd k hk1, hg_odd k hk1, ih k (by omega), ih (k + 1) (by omega)]

/-! ### Equivalence of OEIS A007729 and OEIS A174868 -/

/-- Main identity `\hat{b}_k = \sigma_k`: the zero-prepended sixth binary partition sequence equals
the partial sums of the Stern–Brocot sequence for every `k : ℕ`. -/
theorem sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum (k : ℕ) :
    sixthBinaryPartitionPrepended k = sternBrocotPartialSum k := by
  refine eq_of_dyadic_recurrence ?_ ?_ ?_ ?_ ?_ ?_ k
  · rw [sixthBinaryPartitionPrepended_zero, sternBrocotPartialSum_zero]
  · rw [sixthBinaryPartitionPrepended_one, sternBrocotPartialSum_one]
  · intro m hm
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using sixthBinaryPartitionPrepended_two_mul hm
  · intro m hm
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using sternBrocotPartialSum_two_mul hm
  · intro m _
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using sixthBinaryPartitionPrepended_two_mul_add_one m
  · intro m _
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using sternBrocotPartialSum_two_mul_add_one m

/-- Function-level equality `sixthBinaryPartitionPrepended = sternBrocotPartialSum`. -/
theorem sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum_fun :
    sixthBinaryPartitionPrepended = sternBrocotPartialSum :=
  funext sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum

/-- Equivalence of OEIS A007729 and OEIS A174868 aside from the initial zero term: for every
`k : ℕ`, `b_k = \sigma_{k+1}`. -/
theorem sixthBinaryPartition_eq_sternBrocotPartialSum_succ (k : ℕ) :
    sixthBinaryPartition k = sternBrocotPartialSum (k + 1) := by
  rw [← sixthBinaryPartitionPrepended_succ]
  exact sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum (k + 1)

/-- Explicit sum identity `b_k = \sum_{i \le k + 1} s_i` for all `k : ℕ`. -/
theorem sixthBinaryPartition_eq_sum_sternBrocotSeq (k : ℕ) :
    sixthBinaryPartition k = ∑ i ∈ Finset.Iic (k + 1), sternBrocotSeq i := by
  rw [sixthBinaryPartition_eq_sternBrocotPartialSum_succ, sternBrocotPartialSum_def]

/-- Raw sixth binary partition identity `b'_n = \sigma_{\lfloor n / 2 \rfloor + 1}` for all
`n : ℕ`. -/
theorem sixthBinaryPartitionRaw_eq_sternBrocotPartialSum (n : ℕ) :
    sixthBinaryPartitionRaw n = sternBrocotPartialSum (n / 2 + 1) := by
  rw [sixthBinaryPartitionRaw_eq_div_two, sixthBinaryPartition_eq_sternBrocotPartialSum_succ]

/-- Explicit sum identity `b'_n = \sum_{i \le \lfloor n / 2 \rfloor + 1} s_i` for all `n : ℕ`. -/
theorem sixthBinaryPartitionRaw_eq_sum_sternBrocotSeq (n : ℕ) :
    sixthBinaryPartitionRaw n = ∑ i ∈ Finset.Iic (n / 2 + 1), sternBrocotSeq i := by
  rw [sixthBinaryPartitionRaw_eq_sternBrocotPartialSum, sternBrocotPartialSum_def]

/-- Partition-cardinality form of the main theorem: the number of partitions of `n` into powers of
two with multiplicity at most `5` equals `\sigma_{\lfloor n / 2 \rfloor + 1}`. -/
theorem card_sixthBinaryPartitions_eq_sternBrocotPartialSum (n : ℕ) :
    #(sixthBinaryPartitions n) = sternBrocotPartialSum (n / 2 + 1) := by
  rw [← sixthBinaryPartitionRaw_eq_card_sixthBinaryPartitions,
    sixthBinaryPartitionRaw_eq_sternBrocotPartialSum]

/-- Partition-cardinality identity at even arguments `2 * k`: the number of partitions of `2 * k`
into powers of two with multiplicity at most `5` equals `\sum_{i \le k + 1} s_i`. -/
theorem card_sixthBinaryPartitions_two_mul_eq_sum_sternBrocotSeq (k : ℕ) :
    #(sixthBinaryPartitions (2 * k)) = ∑ i ∈ Finset.Iic (k + 1), sternBrocotSeq i := by
  rw [card_sixthBinaryPartitions_eq_sternBrocotPartialSum, Nat.mul_div_right k (by decide),
    sternBrocotPartialSum_def]

/-! ### Initial 18-Term Prefix from the Abstract -/

/-- The first `18` values `(\sigma_0, \dots, \sigma_{17})` of `sternBrocotPartialSum` match the
table in the Abstract of `EquivSeq.tex`. -/
theorem map_sternBrocotPartialSum_range_eighteen :
    (List.range 18).map sternBrocotPartialSum =
      [0, 1, 2, 4, 5, 8, 10, 13, 14, 18, 21, 26, 28, 33, 36, 40, 41, 46] := by
  have h2 : sternBrocotPartialSum 2 = 2 := by simpa using sternBrocotPartialSum_two_mul_succ 0
  have h3 : sternBrocotPartialSum 3 = 4 := by
    simpa [h2] using sternBrocotPartialSum_two_mul_add_one 1
  have h4 : sternBrocotPartialSum 4 = 5 := by simpa [h2] using sternBrocotPartialSum_two_mul_succ 1
  have h5 : sternBrocotPartialSum 5 = 8 := by
    simpa [h2, h3] using sternBrocotPartialSum_two_mul_add_one 2
  have h6 : sternBrocotPartialSum 6 = 10 := by
    simpa [h2, h3] using sternBrocotPartialSum_two_mul_succ 2
  have h7 : sternBrocotPartialSum 7 = 13 := by
    simpa [h3, h4] using sternBrocotPartialSum_two_mul_add_one 3
  have h8 : sternBrocotPartialSum 8 = 14 := by
    simpa [h3, h4] using sternBrocotPartialSum_two_mul_succ 3
  have h9 : sternBrocotPartialSum 9 = 18 := by
    simpa [h4, h5] using sternBrocotPartialSum_two_mul_add_one 4
  have h10 : sternBrocotPartialSum 10 = 21 := by
    simpa [h4, h5] using sternBrocotPartialSum_two_mul_succ 4
  have h11 : sternBrocotPartialSum 11 = 26 := by
    simpa [h5, h6] using sternBrocotPartialSum_two_mul_add_one 5
  have h12 : sternBrocotPartialSum 12 = 28 := by
    simpa [h5, h6] using sternBrocotPartialSum_two_mul_succ 5
  have h13 : sternBrocotPartialSum 13 = 33 := by
    simpa [h6, h7] using sternBrocotPartialSum_two_mul_add_one 6
  have h14 : sternBrocotPartialSum 14 = 36 := by
    simpa [h6, h7] using sternBrocotPartialSum_two_mul_succ 6
  have h15 : sternBrocotPartialSum 15 = 40 := by
    simpa [h7, h8] using sternBrocotPartialSum_two_mul_add_one 7
  have h16 : sternBrocotPartialSum 16 = 41 := by
    simpa [h7, h8] using sternBrocotPartialSum_two_mul_succ 7
  have h17 : sternBrocotPartialSum 17 = 46 := by
    simpa [h8, h9] using sternBrocotPartialSum_two_mul_add_one 8
  have hr : List.range 18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := by
    decide
  simp [hr, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

/-- The first `18` values `(\hat{b}_0, \dots, \hat{b}_{17})` of `sixthBinaryPartitionPrepended`
match the table in the Abstract of `EquivSeq.tex`. -/
theorem map_sixthBinaryPartitionPrepended_range_eighteen :
    (List.range 18).map sixthBinaryPartitionPrepended =
      [0, 1, 2, 4, 5, 8, 10, 13, 14, 18, 21, 26, 28, 33, 36, 40, 41, 46] := by
  rw [sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum_fun]
  exact map_sternBrocotPartialSum_range_eighteen

end Papers.arxiv_1812_11174
