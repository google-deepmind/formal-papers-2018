# Longest Common Prefixes with $k$-Errors and Applications

This directory contains a complete, `sorry`-free Lean 4 formalization of *Longest Common Prefixes with $k$-Errors and Applications* (`arXiv:1801.04425v1`), proving every compiled theorem, claim, remark, and algorithmic complexity bound under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Longest Common Prefixes with $k$-Errors and Applications*
- **Author(s)**: Lorraine A. K. Ayad, Panagiotis Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis
- **Copyright**: Copyright © 2018 Lorraine A. K. Ayad, Panagiotis Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.04425 (`arXiv:1801.04425v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

All declarations live in `namespace Papers.arxiv_1801_04425` and build directly on canonical carriers from `Mathlib` and `CslibFrontier` (`Cslib.*` namespaces):

- `CslibFrontier.Algorithms.Lean.EditDistance.Basic` (`Cslib.Algorithms.Lean.EditDistance`: `EditOp`, `EditScript`, `Costs.unit`, `editDist`, `optScript`, `optScript_spec`) for unit-cost Levenshtein edit distance $d_E$.
- `CslibFrontier.Algorithms.Lean.SuffixArray.{Basic,Kasai}` (`Cslib.Algorithms.Lean.SuffixArray`: `IsSuffixArray`, `suffixArray`, `lcpArray`, `rankArray`) for suffix arrays, inverse suffix arrays, and LCP arrays.
- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`) for exact longest common prefixes.
- `CslibFrontier.DataStructure.OrderedSet.Basic` (`Cslib.DataStructure.OrderedSet`: `predecessor`, `least`) for predecessor/successor queries and LCP maximality over sorted bit-packed keys.
- `CslibFrontier.Probability.{IID,PMF.Event,PMF.Uniform,HashFamily.MultiplyShift}` (`Cslib.Probability`: `PMF.iid`, `multiplyShift`, `card_filter_multiplyShift_eq_le`) for uniform random strings and 2-universal hashing in the static $y$-fast trie.
- `CslibFrontier.Computability.WordRAM.{ListArray,Compile,SymbolicExec}` (`Cslib.WordRAM`: `Code`, `Data`, `Exec`, `ExecWithin`, `Block.HoldsList`) for verified $O(1)$ machine-level online query execution in the Genome Mappability data structure.
- `Mathlib` (`Real.logb`, `Nat.clog`, `hammingDist`, `Finset`, `Fintype`, `PMF`) for Hamming distance, logarithms, finite combinatorics, and discrete probability.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Section 2 stringology definitions ($d_H, d_E, \mathrm{SA}, \mathrm{iSA}, \mathrm{LCP}, \mathrm{PLCP}, \mathrm{lcp}_k, \mathrm{PLCP}_k, \mathrm{P}_k$), standing-regime equivalence, algebraic remarks, and Sections 4–6 problem specifications. |
| `PairBounds.lean` | Uniform random string probability space and Claim 1 pairwise tail bounds under Hamming and Levenshtein edit distance (overlapping and independent pairs). |
| `Expectations.lean` | Claim 2 binomial ratio bound, arbitrary polynomial decay $O(n^{-d})$ of long pairs, and Theorem 3 Parts (a) and (b) (Hamming and edit). |
| `BitPacking.lean` | Bit-packed fixed-length prefixes, XOR/MSB LCP formula, predecessor/successor LCP maximality, $O(k)$ exclusion redirection tables, and LSD radix sort. |
| `YFastTrie.lean` | Static $y$-fast trie with multiply-shift universal hashing, deterministic split-rank soundness, $O(\log\log n)$ expected query time, and $O(n)$ worst-case construction time and space. |
| `LandauVishkin.lean` | Landau–Vishkin $(2k+1)$-diagonal dynamic programming algorithm for exact $\mathrm{lcp}_k^{\mathrm{edit}}$ in $O(k^2)$ LCE queries, plus pruned $k$-substitution and $k$-edit balls with `p + del - ins` recovery. |
| `PackedIndex.lean` | Generic packed-prefix trie index, joint expectation over string and hash seed, and asymptotic complexity helpers. |
| `PLCPAlgorithm.lean` | Section 3.2 Hamming `PLCP with k-Errors` algorithm (`theorem_plcp_new_hamming`) and Theorem 1 comparison bound (`theorem_plcp_old_of_new`). |
| `PLCPEditAlgorithm.lean` | Section 3.3 Edit-distance `PLCP with k-Errors` algorithm (`theorem_plcp_new_edit`) and factorial remark (`theorem_plcp_new_remark_bound`). |
| `GenomeMappability.lean` | Section 4 Genome Mappability data structure (`theorem_gmDS_hamming`, `theorem_gmDS_edit`, `theorem_gmDS_edit_combined`) and verified $O(1)$ `Cslib.WordRAM` query execution (`gmQueryCode_exec`, `gmQueryProgram_executes`). |
| `LCSAlgorithm.lean` | Section 5 $\Lambda_{x,y}, \Lambda_{y,x}, \mathrm{Dist}_k, \mathrm{LCS}_k$ definitions, algorithms, deterministic exactness, and per-direction complexity bounds. |
| `LCSBounds.lean` | Section 5 average-case complexity proofs (`theorem_lcs_edit`, `theorem_lcs_hamming`). |
| `OverlapsAlgorithm.lean` | Section 6 string-partition model, prefix-indexed overlap algorithms, deterministic exactness, and disjoint-segment independent edit-LCP tail decay. |
| `OverlapsBounds.lean` | Section 6 average-case complexity proofs (`theorem_ove_edit`, `theorem_ove_hamming`). |
| `Witnesses.lean` | Concrete non-degenerate DNA-alphabet ($\sigma = 4$) witnesses for the standing parameter regime and all main problem specifications. |

## Correspondence with Source Paper

All references below correspond to the compiled text of `arXiv:1801.04425v1`:

| Source Paper Item | Lean Declaration(s) (`Papers.arxiv_1801_04425.*`) |
| :--- | :--- |
| Section 2 definitions & standing regime | `hammingListDist`, `levenshteinDist`, `suffixArray`, `rankArray`, `lcpArray`, `plcp`, `lcpHamming`, `lcpEdit`, `plcpHamming`, `plcpEdit`, `IsPlcpHammingSolution`, `IsPlcpEditSolution`, `standingRegime_iff` |
| Theorem 1 (Hamming PLCP comparison bound) | `theorem_plcp_old_of_new` |
| Theorem 2 — Hamming (Sections 3 & 3.2) | `solvePlcpHamming`, `solvePlcpHamming_spec`, `theorem_plcp_new_hamming` |
| Theorem 2 — Edit (Sections 3 & 3.3) | `solvePlcpEdit`, `solvePlcpEdit_spec`, `theorem_plcp_new_edit` |
| Theorem 3, Claim 1 (Sections 3.1 & 3.3) | `prob_lcpHamming_ge_le`, `prob_lcpEdit_ge_le`, `prob_lcpHamming_indep_ge_le`, `prob_lcpEdit_indep_ge_le` |
| Theorem 3, Claim 2 (Section 3.1) | `choose_ratio_le_three_halves` |
| Theorem 3, Part (a) (Section 3.1) | `theorem_cyril2_a_hamming`, `theorem_cyril2_a_edit` |
| Theorem 3, Part (b) (Section 3.1) | `theorem_cyril2_b_hamming`, `theorem_cyril2_b_edit`, `expected_longPairs_edit_decay` |
| Section 3.2 XOR/MSB LCP, pred/succ, $y$-fast trie | `lcpLen_eq_xor_msb`, `pred_or_succ_attains_max_xorLcp`, `StaticYFastTrie`, `yFastQuerySplit_spec`, `expected_yFastQuerySplit_cost_le`, `buildYFastTrie_buildSteps_and_space_le` |
| Section 3.2 Remark 1 on $(\alpha\sigma)^k / k! \le (\alpha\sigma)^{\alpha\sigma}$ | `remark_factorial_bound`, `theorem_plcp_new_remark_bound` |
| Section 3.2 Remark 2 on compressed trie query time | `remark_bille_query_bound` |
| Section 3.3 edit ball, redirection, Landau–Vishkin | `editBall`, `editBall_recovery_sound`, `editBall_complete`, `redirection_attains_max_outside`, `landauVishkinLcpEdit`, `landauVishkinLcpEdit_eq` |
| Section 4, Theorem 4 & Edit corollary | `mappabilityHamming_eq_zero_iff_plcpHamming_lt`, `mappabilityEdit_eq_zero_iff_plcpEdit_lt`, `buildGenomeMappabilityDS_spec`, `theorem_gmDS_hamming`, `theorem_gmDS_edit`, `theorem_gmDS_edit_combined`, `gmQueryCode_exec`, `gmQueryProgram_executes` |
| Section 5, Theorem 5 & Remark | `lambdaHamming_self`, `lambdaEdit_self`, `remark_lcs_hamming_iff`, `remark_lcs_edit_iff`, `solveLcsHamming_spec`, `solveLcsEdit_spec`, `theorem_lcs_hamming`, `theorem_lcs_edit` |
| Section 6, Theorem 6 | `solveOverlapsHamming_spec`, `solveOverlapsEdit_spec`, `prob_lcpEdit_disjoint_segments_ge_le`, `theorem_ove_hamming`, `theorem_ove_edit` |
| Concrete joint non-vacuity witnesses | `standingRegime_witness_dna`, `plcp_hamming_edit_witness`, `genomeMappability_witness`, `lcs_and_overlaps_witness` |

## Formalization Notes

- **Hybrid Word-RAM Cost Model**: Algorithm running times are formalized using a hybrid Word-RAM cost model tailored to each component:
  - *Instrumented query steps*: `StaticYFastTrie` queries (`YFastTrie.lean`) directly instrument actual hash-bucket collision-chain lengths and binary-search iterations over the multiply-shift hash family.
  - *Analytical RAM step formulas with proved functional implementations*: LSD radix sort (`radixSortSteps` in `BitPacking.lean`), static $y$-fast trie construction (`buildYFastTrie.buildSteps` in `YFastTrie.lean`), and $O(|\mathrm{excl}|)$ exclusion redirection tables (`buildRedirectTable.buildSteps` in `BitPacking.lean`) pair exact functional implementations with faithful analytical Word-RAM step counts. Rare fallback scans conservatively overcharge $O(n^2)$ or $O(n^2 k^2)$ steps, which are absorbed by the $O(n^{-4})$ long-pair decay bound.
  - *Machine-level `Cslib.WordRAM` execution*: Online genome-mappability queries (`GenomeMappability.lean`) are additionally compiled and verified on `Cslib.WordRAM` (`gmQueryCode_exec`, `gmQueryProgram_executes`), proving $O(1)$ ($\le 5$ machine steps) execution.
- **Non-Empty String Convention in Theorem 6**: In Section 6 (`OverlapsBounds.lean`), we make explicit the standard implicit convention that every string in the input collection is non-empty (`∀ l ∈ lens, 1 ≤ l`), ensuring that the number of strings is bounded by the total length $n$.
