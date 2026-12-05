# Fast and Longest Rollercoasters (`arXiv:1810.07422`)

Complete Lean 4 (`v4.36.0`) formalization of Paweł Gawrychowski, Florin Manea, and Radosław Serafin,
*Fast and Longest Rollercoasters* (`arXiv:1810.07422v1`). Every theorem, proposition, lemma,
observation, corollary, definition, algorithm, reconstruction procedure, and comparison-tree lower
bound in the paper is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) across 24 submodules exported via `Papers/arxiv_1810_07422.lean`.

## Source & Attribution

- **Title**: *Fast and Longest Rollercoasters*
- **Author(s)**: Paweł Gawrychowski, Florin Manea, Radosław Serafin
- **Copyright**: Copyright © 2018 Paweł Gawrychowski, Florin Manea, Radosław Serafin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.07422v1 (`arXiv:1810.07422v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Dependencies Reused

In addition to `Mathlib`, this formalization directly builds on `Cslib` and `CslibFrontier`:

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) for explicit
  worst-case operation-count bounds in Algorithms 1, 2, 3, SMAWK, Tiskin's oracle, and both
  Section 5 reconstruction procedures.
- `CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth`
  (`Cslib.Algorithms.Lean.MaxFlow.exists_isAntichain_and_chain_coloring`,
  `Cslib.Algorithms.Lean.MaxFlow.exists_isChain_and_antichain_coloring`) for Dilworth's and
  Mirsky's theorems (Theorem 2) and Fredman's partial-order Lemma 5.
- `Cslib.Algorithms.Lean.Query.FreeM`, `Cslib.Algorithms.Lean.Query.Sort.LEQuery`,
  `CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle`, and
  `CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs`
  (`Cslib.FreeM`, `Cslib.FreeM.exists_countQueries_ge_clog`, `Cslib.Query.LEQuery`,
  `Cslib.Query.LEQuery.keyOracle`, `Cslib.Query.LEQuery.queriedPairs`,
  `Cslib.Query.LEQuery.eval_eq_of_agree`) for the Section 6 comparison-tree lower bound (Lemma 6
  and Theorem 5).

## Module Overview

All declarations live in `namespace Papers.arxiv_1810_07422` and are re-exported by
`Papers/arxiv_1810_07422.lean`:

| Module | Contents |
| :--- | :--- |
| `Runs.lean` | Runs, direction sequences, `IsKRollercoaster`, duality, and run-gluing lemmas |
| `Defs.lean` | Subsequences, `lisRange`/`ldsRange`, `maxKRollercoasterLength`, `incLen`/`decLen`, Theorems 1–2, and Section 4 structural gluing / optimal last-run lemmas |
| `MaxQueue.lean` | Worst-case $O(1)$ real-time max-queue via Hood–Melville rotation (Lemma 2) |
| `PatienceLIS.lean` | Algorithm 1 (patience sorting with capped piles, range LIS, $k$-way merge sort) |
| `AlternatingDecomp.lean` | Alternating $k$-decomposition (Lemma 1), alternation bound (Proposition 1), and predecessor-part split lemma |
| `NK2Sweeps.lean` | DP table entries and cross-part sweep subroutine for Algorithm 2 |
| `NK2OppSweep.lean` | Opposite-direction pile sweep for Algorithm 2 |
| `NK2SameDirSweep.lean` | Same-direction pile sweep using `MaxQueue` for Algorithm 2 |
| `NK2Core.lean` | $k,i$-rollercoaster DP invariant (`DPTableValid`) and Section 5 $O(n)$ traceback (`recoverRollercoasterNK2`) |
| `NK2Phases.lean` | Sorted-part preparation, cross-part offsets, initialization, and intra-part DP loop |
| `RollercoasterNK2.lean` | Algorithm 2 (`rollercoasterNK2`) and end-to-end $O(nk^2)$ Theorem 3 + $O(n)$ recovery |
| `MongeDefs.lean` | Monge, anti-Monge, totally monotone, falling staircase matrices, Observations 1–2 |
| `MongeSMAWK.lean` | SMAWK algorithm, row maxima (Lemma 3), and falling staircase column maxima (Corollary 1) |
| `UnitMongeCore.lean` | Distribution matrices (Definition 1), permutation/sub-permutation matrices (Definition 2), min-plus product |
| `UnitMongeCompress.lean` | Coordinate compression, row/column splitting, and uncompression for sub-permutation matrices |
| `DominanceCount.lean` | Persistent segment-tree $O(n \log n)$ / $O(\log n)$-query dominance oracle |
| `UnitMongeMul.lean` | Tiskin's $O(n \log n)$ steady-ant / divide-and-conquer unit-Monge multiplication |
| `TiskinCombing.lean` | Seaweed combing merge and diagonal sub-permutation lifting for range LIS |
| `TiskinLIS.lean` | `lisMatrix`/`ldsMatrix`, anti-Monge property, and Tiskin Theorem 4.10 $O(n \log^2 n)$/$O(\log n)$ oracles |
| `RollercoasterNLog2Props.lean` | DP recurrences for `inc`/`dec`, bounded prefix characterization (Observation 3), step-matrix anti-Monge (Proposition 2), column-maxima reduction (Proposition 3) |
| `RollercoasterNLog2.lean` | Divide-and-conquer merge step (Lemma 4), Algorithm 3 (`computeRollercoasterNLog2`), and $O(n \log^2 n)$ Theorem 4 |
| `RollercoasterNLog2Recovery.lean` | Range LDS and Section 5 $O(n \log n)$ recovery (`recoverRollercoasterNLog2`, `findLongestRollercoasterNLog2`) |
| `LowerBoundFamily.lean` | Fredman's family $\Gamma$ (Proposition 4) and generalized block family $U(n, k)$ for all $4 \le k \le n/3$ (Proposition 5) |
| `LowerBound.lean` | Fredman's partial-order Lemma 5, leaf uniqueness Lemma 6, and $\Omega(n \log k)$ comparison lower bound Theorem 5 |

## Coverage Mapping Against the Paper

| Paper Item | Lean Declaration(s) (`Papers.arxiv_1810_07422.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (Erdős–Szekeres, Section 1) | `erdosSzekeres_theorem` | `Defs` |
| Theorem 2 (Dilworth, Section 1) | `dilworth_sequence_theorem`, `mirsky_sequence_theorem` | `Defs` |
| Algorithm 1 (Patience LIS, Section 2) | `patienceLISCap`, `patienceLISCap_spec`, `patienceLISRange`, `patienceLISRange_spec` | `PatienceLIS` |
| Lemma 1 (Alternating $k$-decomposition, Section 3) | `alternatingKDecomp`, `alternatingKDecomp_spec` | `AlternatingDecomp` |
| Proposition 1 (At most four runs per part, Section 3) | `prop_alternations_general`, `prop_alternations` | `AlternatingDecomp` |
| Restatable Lemma (Predecessor-part split, Section 3) | `lemma_split_inc`, `lemma_split_dec` | `AlternatingDecomp` |
| Algorithm 2 ($O(nk^2)$ DP algorithm, Section 3) | `rollercoasterNK2Table`, `rollercoasterNK2`, `rollercoasterNK2Table_spec` | `RollercoasterNK2` |
| Lemma 2 (Constant-time max-queue, Section 3) | `MaxQueue`, `MaxQueue.pushBack_spec`, `MaxQueue.popFront_spec`, `MaxQueue.getMax_spec` | `MaxQueue` |
| Theorem 3 ($O(nk^2)$-time algorithm, Section 3) | `rollercoaster_nk2_theorem` | `RollercoasterNK2` |
| Observation 1 (Row/column shift invariance, Section 4) | `obs_monge_row_col_shift` | `MongeDefs` |
| Observation 2 ($2 \times 2$ characterization of anti-Monge, Section 4) | `obs_antiMonge_iff_two_by_two` | `MongeDefs` |
| Lemma 3 (Reverse falling staircase row maxima, Section 4) | `smawk_spec`, `revFallingStaircase_rowMaxima_spec` | `MongeSMAWK` |
| Corollary 1 (Falling staircase column maxima, Section 4) | `fallingStaircase_colMaxima_spec` | `MongeSMAWK` |
| Restatable Lemma (Anti-Monge property of LIS/LDS matrix, Section 4) | `lisMatrix_isAntiMonge`, `ldsMatrix_isAntiMonge` | `TiskinLIS` |
| Definition 1 (Distribution matrix, Section 4) | `distributionMatrix`, `distributionMatrix_isMonge` | `UnitMongeCore` |
| Definition 2 (Permutation matrix, Section 4) | `IsPermutationMatrix`, `IsSubPermutationMatrix` | `UnitMongeCore` |
| Tiskin Theorem 4.10 (Section 4) | `tiskin_perm_matrix_exists`, `buildTiskinLISOracle_spec`, `buildTiskinLDSOracle_spec` | `TiskinLIS` |
| Restatable Lemma (Rollercoaster gluing, Section 4) | `rollercoaster_glue_inc`, `rollercoaster_glue_dec` | `Defs` |
| Restatable Lemma (Optimal last run is LIS/LDS, Section 4) | `longest_rollercoaster_last_run_is_lis`, `longest_rollercoaster_last_run_is_lds` | `Defs` |
| Restatable Proposition (DP recurrence for `inc`/`dec`, Section 4) | `prop_inc_recurrence`, `prop_dec_recurrence` | `RollercoasterNLog2Props` |
| Observation 3 (Bounded prefix equality, Section 4) | `obs_inc_bounded_eq`, `obs_dec_bounded_eq` | `RollercoasterNLog2Props` |
| Algorithm 3 ($O(n \log^2 n)$ divide-and-conquer, Section 4) | `computeNLog2Rec`, `computeNLog2Rec_spec`, `computeRollercoasterNLog2` | `RollercoasterNLog2` |
| Proposition 2 (Step matrix is falling staircase anti-Monge, Section 4) | `prop_incStepMatrix_fallingStaircaseAntiMonge`, `prop_decStepMatrix_fallingStaircaseAntiMonge` | `RollercoasterNLog2Props` |
| Proposition 3 (Reduction to column maxima, Section 4) | `prop_inc_split_colMax`, `prop_inc_split_colMax_none`, `prop_inc_split_colMax_some`, `prop_dec_split_colMax_none`, `prop_dec_split_colMax_some` | `RollercoasterNLog2Props` |
| Lemma 4 (Midpoint update complexity, Section 4) | `computeMidStep`, `computeMidStep_spec` | `RollercoasterNLog2` |
| Theorem 4 ($O(n \log^2 n)$-time algorithm, Section 4) | `rollercoaster_nlog2_theorem` | `RollercoasterNLog2` |
| Section 5 Recovery 1 ($O(n)$ traceback) | `recoverRollercoasterNK2`, `recoverRollercoasterNK2_spec`, `rollercoaster_nk2_theorem` | `NK2Core`, `RollercoasterNK2` |
| Section 5 Recovery 2 ($O(n \log n)$ reconstruction) | `recoverRollercoasterNLog2`, `recoverRollercoasterNLog2_spec`, `findLongestRollercoasterNLog2_spec` | `RollercoasterNLog2Recovery` |
| Proposition 4 (Unique partition of Fredman's family $\Gamma$, Section 6) | `prop_gamma_unique_split` | `LowerBoundFamily` |
| Proposition 5 (Unique partition of block family $U(n, k)$, Section 6) | `prop_U_unique_partition`, `uPerm_maxKRollercoasterLength` | `LowerBoundFamily` |
| Lemma 5 (Fredman's partial-order lemma, Section 6) | `fredman_lemma` | `LowerBound` |
| Lemma 6 (Unique $U$-permutation per comparison-tree leaf, Section 6) | `leaf_consistent_unique_U` | `LowerBound` |
| Theorem 5 ($\Omega(n \log k)$ comparison lower bound, Section 6) | `rollercoaster_comparison_lower_bound`, `rollercoaster_comparison_lower_bound_real` | `LowerBound` |

## Modeling Conventions

- **Indexing**: Input sequences of distinct elements are modeled as injective functions
  `S : Fin n → α` for any `[LinearOrder α]`. Subranges `S[l+1:r]` from the paper's 1-indexed
  notation correspond to 0-indexed half-open intervals `[l, r)` (`0 ≤ l ≤ r ≤ n`), and prefix
  indices `x ∈ {1, ..., n}` correspond to lengths of prefixes `[0, x)`.
- **Time complexity**: All algorithmic running-time bounds are formalized explicitly via
  `Cslib.Algorithms.Lean.TimeM ℕ`, where every elementary step (comparison, array access, queue
  operation, segment-tree step, or recursive call) is explicitly accounted for with `TimeM.tick`,
  yielding explicit constants for $O(nk^2)$, $O(n)$, $O(n \log^2 n)$, and $O(n \log n)$.
- **Lower-bound family $U(n, k)$**: In Section 6, the paper states Theorem 5 for all
  $4 \le k \le n / 3$ while describing the block construction for $(3k - 3) \mid n$. To prove
  Theorem 5 without any divisibility restriction, `LowerBoundFamily.lean` appends a strictly
  increasing tail of length `n % (3 * k - 3)` after `n / (3 * k - 3)` blocks of size `3 * k - 3`,
  preserving `ldsLength < k`, unique decreasing-partition decomposition (Proposition 5), and an
  explicit worst-case lower bound of `Nat.clog 2 (k ^ ((k - 3) * (n / (3 * k - 3))))` and
  `(1 / 18 : ℝ) * n * Real.logb 2 k` comparisons for every `4 ≤ k` and `3 * k ≤ n`.

## Formalization Notes

- **Axioms and completeness**: All 24 modules compile with zero `sorry`s and depend solely on
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Environment numbering**: In the source LaTeX, five auxiliary statements (predecessor-part split,
  anti-Monge property of the LIS/LDS matrix, rollercoaster gluing, optimal last-run
  characterization, and the DP recurrence for `inc`/`dec`) are written in `restatable` environments
  (four using a `lem` environment that shares the `theorem` counter). To keep references unambiguous
  and free of counter collisions, the tables above follow the primary `theorem`, `lemma`, and
  `proposition` numbering (Theorems 1–5, Lemmas 1–6, Propositions 1–5) and identify those five
  restatable statements by title.
