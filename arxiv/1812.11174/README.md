# Equivalence of OEIS A007729 and A174868

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael J. Collins and David Wilson, *Equivalence of OEIS A007729 and A174868* (`arXiv:1812.11174v1`).

## Formalization Notes

- **Boundary index conventions**: Recurrences in `EquivSeq.tex` involving $k - 1$ or $k - 2$ follow the standard combinatorial convention that partition counts at negative indices vanish ($b'_m = 0$ for $m < 0$). `BinaryPartition.lean` provides both the signed-index extension `sixthBinaryPartitionRawInt : ℤ → ℕ` (where $b'_{2k} = b'_k + b'_{k-1} + b'_{k-2}$ and its parity specializations hold for all $k \in \mathbb{Z}$) and natural-number recurrences on `ℕ` guarded by explicit index bounds (`2 ≤ k` or `1 ≤ k`) alongside shifted-index forms.
- **Summation index notation**: On line 55 of `EquivSeq.tex`, $\sigma_k = \sum_{0 \le i \le k} s_k$ writes $s_k$ for the summand $s_i$ over the bound index $0 \le i \le k$; `sternBrocotPartialSum` formalizes the partial sum $\sum_{0 \le i \le k} s_i$.

## Source & Attribution

- **Title**: *Equivalence of OEIS A007729 and A174868*
- **Authors**: Michael J. Collins and David Wilson
- **Source**: https://arxiv.org/abs/1812.11174 (`arXiv:1812.11174v1`, December 25, 2018)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors (2018) under the CC0 1.0 Universal Public Domain Dedication (no separate copyright notice supplied in the source).
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`) — https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind, per Section 4(b) of the CC0 1.0 Universal legal code (disclaimer of warranties).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1812_11174/*.lean`) and `README.md` are an AI-generated mathematical formalization adapted from `arXiv:1812.11174v1`. No endorsement by or affiliation with the original authors is implied.

## Scope & Verification Status

All compiled mathematical definitions, recurrences, intermediate identities, and main results of `arXiv:1812.11174v1` (`EquivSeq.tex`, lines 1–66) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or conditional/conjectural hypotheses are assumed.

## Mathematical Summary & Module Guide

The paper proves that the sixth binary partition sequence $b_k$ (OEIS A007729), where $b'_n$ counts representations $n = \sum_{i \ge 0} \varepsilon_i 2^i$ with $\varepsilon_i \in \{0, 1, 2, 3, 4, 5\}$ and $b_k = b'_{2k}$, agrees (aside from the initial zero term) with the partial sums $\sigma_k = \sum_{0 \le i \le k} s_i$ (OEIS A174868) of the Stern–Brocot sequence $s_i$ (OEIS A002487):

$$\hat{b}_k = \sigma_k \quad (k \ge 0), \qquad b_k = \sigma_{k+1} = \sum_{i=0}^{k+1} s_i \quad (k \ge 0).$$

| Source (`EquivSeq.tex`) | Module | Key Declarations (`Papers.arxiv_1812_11174`) |
|:--- |:--- |:--- |
| Lines 24–28: Sixth binary representations & partitions | `Papers/arxiv_1812_11174/BinaryPartition.lean` | `IsSixthBinaryRepr`, `sixthBinaryReprs`, `sixthBinaryPartitionRaw`, `sixthBinaryPartitions`, `sixthBinaryReprsEquivPartitions`, `sixthBinaryPartitionRaw_eq_card_sixthBinaryPartitions` |
| Lines 29–38: Bijections & recurrences for $b'_k$ | `Papers/arxiv_1812_11174/BinaryPartition.lean` | `sixthBinaryReprsEvenFiberEquiv`, `sixthBinaryReprsOddEquiv`, `sixthBinaryPartitionRaw_two_mul_add_one`, `sixthBinaryPartitionRawInt_two_mul`, `sixthBinaryPartitionRaw_two_mul`, `sixthBinaryPartitionRawInt_two_mul_of_even`, `sixthBinaryPartitionRawInt_two_mul_of_odd`, `sixthBinaryPartitionRaw_two_mul_of_even`, `sixthBinaryPartitionRaw_two_mul_of_odd` |
| Lines 40–49: Sequences $b_k$ (A007729) and $\hat{b}_k$ | `Papers/arxiv_1812_11174/BinaryPartition.lean` | `sixthBinaryPartition`, `sixthBinaryPartition_zero`, `sixthBinaryPartition_one`, `sixthBinaryPartition_two_mul`, `sixthBinaryPartition_two_mul_add_one`, `sixthBinaryPartitionPrepended`, `sixthBinaryPartitionPrepended_two_mul`, `sixthBinaryPartitionPrepended_two_mul_add_one` |
| Lines 50–62: Stern–Brocot sequence $s_k$ (A002487), partial sums $\sigma_k$ (A174868) & paired sums $\ell_j, \ell'_j$ | `Papers/arxiv_1812_11174/SternBrocotSum.lean` | `sternBrocotSeq`, `sternBrocotSeq_two_mul`, `sternBrocotSeq_two_mul_add_one`, `sternBrocotPartialSum`, `sternBrocotEvenPair`, `sternBrocotPartialSum_two_mul_eq_sum_evenPair`, `sternBrocotPartialSum_two_mul`, `sternBrocotOddPair`, `sternBrocotPartialSum_two_mul_add_one_eq_sum_oddPair`, `sternBrocotPartialSum_two_mul_add_one` |
| Lines 20–22, 50: Main equivalence & 18-term prefix | `Papers/arxiv_1812_11174/Equivalence.lean` | `eq_of_dyadic_recurrence`, `sixthBinaryPartitionPrepended_eq_sternBrocotPartialSum`, `sixthBinaryPartition_eq_sternBrocotPartialSum_succ`, `sixthBinaryPartition_eq_sum_sternBrocotSeq`, `card_sixthBinaryPartitions_eq_sternBrocotPartialSum`, `map_sternBrocotPartialSum_range_eighteen`, `map_sixthBinaryPartitionPrepended_range_eighteen` |
