# Computing Minimum Weight Cycles to Leverage Mispricings in Cryptocurrency Market Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, edge-weight transformations, minimum-weight
cycle reductions, witness-matrix algorithms, and complexity results from Francesco Bortolussi,
Zeger Hoogeboom, and Frank W. Takes, *Computing Minimum Weight Cycles to Leverage Mispricings in
Cryptocurrency Market Networks* (`arXiv:1807.05715`, 2018).

All formalized definitions and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no megatheorem axioms.
Sections 4 and 6 of the source preprint report empirical measurements on an external January 2018
cryptocurrency market snapshot not distributed with the arXiv source and are outside the scope of
formal proof; the theoretical claim stated in Section 6.4 (`main.tex:477`) is formally analyzed
and refuted in `WeightTransform.lean` (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Computing Minimum Weight Cycles to Leverage Mispricings in Cryptocurrency Market Networks*
- **Author(s)**: Francesco Bortolussi, Zeger Hoogeboom, Frank W. Takes
- **Copyright**: \Copyright{Francesco Bortolussi, Zeger Hoogeboom and Frank W. Takes}
- **Source**: https://arxiv.org/abs/1807.05715 (`arXiv:1807.05715v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_1807_05715/Defs.lean`: weighted loopless `MarketNetwork` (on Mathlib `Digraph`),
  directed walks and cycles (`IsValidWalk`, `IsCycle`), multiplicative return `cycleProduct`
  (`p(C)`), additive weight `cycleWeight` (`w(C)`), profitability `IsProfitableCycle`, literal and
  repaired spread formulas, the four-step weight transformation (`weightStep1`–`weightStep4`),
  canonical Step-2 scaling (`minInvWeight`, `canonicalScale`), and `toTropicalMatrix` bridging to
  `Cslib.Algorithms.ShortestPaths`.
- `Papers/arxiv_1807_05715/WeightTransform.lean`: exact analysis of bidirected spread factors
  (`main.tex:129-132`) and the four-step edge weight transformation (`main.tex:240-260`), including
  the exact identity `w^III(C) = |C| log k - log p(C)`, same-length order equivalence, sharp
  Step-4 ceiling bounds, sufficiency of large multipliers, and formal counterexamples for
  clarified discrepancies.
- `Papers/arxiv_1807_05715/MinWeightCycle.lean`: baseline modified Floyd–Warshall algorithm with
  diagonal initialized to `∞` (`main.tex:148-152`) and its exact `n^3 (c_add + c_mul)` query cost
  in `Cslib.Query.FreeM`, the repaired exact APSP minimum-cycle formula (`main.tex:161`), the
  two-hop distance-product characterization (`main.tex:321-323`), the undirected tripartite
  auxiliary graph `G'` (`main.tex:326-330`), the Roditty–Vassilevska Williams critical-edge
  lemma (`main.tex:320, 333-334`), and exact plus half-threshold min-triangle = min-cycle
  theorems.
- `Papers/arxiv_1807_05715/WitnessMatrix.lean`: witness and successor matrices (`main.tex:340-343`),
  Zwick's deterministic unique-witness bit-extraction algorithm in `⌈log₂ n⌉ + 1` steps
  (`main.tex:348-356`), randomized subset-isolation witness search (`main.tex:358-361`) with zero
  false positives, exact hypergeometric counting, universal `1 / 16` dyadic-scale isolation lower
  bound, and `n^2 (15 / 16)^s ≤ 1 / n` union bound, path reconstruction from both successor
  matrices and repeated-squaring midpoint witnesses, cycle backtracking and arbitrage recovery
  (`main.tex:344-345, 362-366`), the Alon–Galil–Margalit polynomial matrix-multiplication
  reduction (`main.tex:369`), and preprocessing/postprocessing complexity dominance
  (`main.tex:371`).
- `Papers/arxiv_1807_05715/Examples.lean`: concrete non-degenerate 3-currency (`BTC`, `ETH`, `USD`)
  and 4-node multi-market witnesses verifying joint non-vacuity and exercising the end-to-end
  pipeline.
- `Papers/arxiv_1807_05715.lean`: top-level public re-export module.

## Upstream Libraries Reused

- **`Mathlib`**: `Digraph`, `SimpleGraph`, `MinTropical` (`trop`, `untrop`), `Matrix`,
  `Polynomial`, `Real.log`, `Nat.ceil`, `Nat.clog`, `Finset.powersetCard`.
- **`Cslib`**: `Cslib.FreeM`, `Cslib.Query.ArithQuery`, `Cslib.Query.ArithQuery.weight`.
- **`CslibFrontier`**:
  - `Cslib.Foundations.Algebra.Tropical` (`MinTropical.add_le_left`, `add_le_right`, `add_eq_or`,
    `sum_le_of_mem`, `exists_sum_eq`).
  - `Cslib.Algorithms.ShortestPaths.Walk` (`walkWeight`, `NoNegCycle`, `IsShortestDistances`).
  - `Cslib.Algorithms.ShortestPaths.Power` (`withOneDiag`, `one_add_eq_withOneDiag`,
    `one_add_pow_apply_le`, `exists_walk_of_one_add_pow`, `isShortestDistances_one_add_pow`).
  - `Cslib.Algorithms.ShortestPaths.FloydWarshall` (`fwStep`).
  - `Cslib.Algorithms.Lean.Query.Arith.FloydWarshall` (`fwRound`, `cost_fwRound`, `eval_fwRound`).

## Source Correspondence

All declarations live in `namespace Papers.arxiv_1807_05715`.

| Source section / location (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §2 (`main.tex:121-127, 139`) | `MarketNetwork`, `IsCycle`, `cycleProduct`, `cycleWeight`, `IsProfitableCycle` | Weighted loopless graph, cycles, `p(C)`, `w(C)`, profitability `p(C) > 1` |
| §2 (`main.tex:131-132`) | `literal_spread_two_cycle_profitable`, `literal_spread_network_counterexample`, `repaired_spread_two_cycle_unprofitable` | Literal `1 / (w ε)` counterexample and repaired `ε / w` proof |
| §2 (`main.tex:148-152`) | `floydWarshallCycle`, `isMinCycleWeight_floydWarshallCycle`, `floydWarshallCycleQuery`, `cost_floydWarshallCycleQuery`, `isMinCycleWeight_floydWarshallCycleQuery` | Modified Floyd–Warshall baseline correctness and exact `n^3` query cost |
| §3 (`main.tex:161`) | `isMinCycleWeight_of_isShortestDistances`, `apsp_formula_literal_counterexample` | Repaired exact APSP cycle formula `min (D[v, u] + W[u, v])` and literal counterexample |
| §5.1 Step 1 (`main.tex:251`) | `weightStep1`, `invWalkProduct_eq_inv_cycleProduct`, `invWalkProduct_lt_one_iff`, `invWalkProduct_le_iff` | Reciprocal transformation reversing maximization to minimization |
| §5.1 Step 2 (`main.tex:252-253`) | `weightStep2`, `minInvWeight`, `canonicalScale`, `one_le_weightStep2`, `one_le_weightStep2_canonical`, `exists_edge_weightStep2_canonical_eq_one` | Shifting all edge weights to `[1, ∞)` |
| §5.1 Step 3 & §6.4 (`main.tex:254, 477`) | `weightStep3`, `weightStep3_nonneg`, `noNegCycle_weightStep3`, `cycleWeight_step3_eq`, `cycleWeight_step3_le_iff_of_same_length`, `cycleWeight_step3_eq_neg_log_of_scale_one`, `cycleWeight_step3_cross_length_counterexample` | Exact identity `w^III(C) = |C| log k - log p(C)`, equal-length equivalence, and cross-length bias counterexample |
| §5.1 Step 4 (`main.tex:255-260, 457`) | `weightStep4`, `weightStep4_antitone`, `cycleWeight_step4_lower_bound`, `cycleWeight_step4_upper_bound`, `cycleWeight_step4_preserves_strict_order_of_large_multiplier`, `rounding_example_10_24_10_34`, `weightStep4_injectivity_not_sufficient_counterexample` | Monotonicity, sharp ceiling bounds, large-`c` preservation, and injectivity counterexample |
| §5.2 (`main.tex:321-323`) | `two_hop_distance_product`, `distance_product_transpose_typo_counterexample` | Two-hop distance product and literal index-transposition counterexample |
| §5.2 (`main.tex:304-335`) | `tripartiteCycleGraph`, `IsTripartiteTriangle`, `triangleWeight`, `minTriangleWeight`, `triangle_corresponds_to_cycle`, `isMinCycleWeight_minTriangleWeight`, `exists_critical_edge`, `isMinCycleWeight_minTriangleWeight_of_half_exact` | Undirected tripartite graph `G'`, critical-edge lemma, exact and half-threshold min-triangle = min-cycle theorems |
| §5.3 (`main.tex:340-356`) | `IsWitness`, `IsWitnessMatrix`, `exists_isWitnessMatrix`, `IsSuccessorMatrix`, `restrictedDistProd`, `bitSet`, `uniqueWitnessVal`, `uniqueWitnessVal_eq_of_unique`, `uniqueWitnessVal_nonunique_counterexample` | Witness/successor matrices and deterministic unique-witness recovery in `⌈log₂ n⌉ + 1` steps |
| §5.3 (`main.tex:358-361`) | `uniqueWitnessOnSubset`, `verifiedWitnessStep`, `verifiedWitnessSearch`, `verifiedWitnessSearch_sound`, `verifiedWitnessSearch_complete_of_isolated`, `card_isolatingSubsets`, `exists_scale_isolation_prob_ge`, `randomized_witness_union_bound` | Verified randomized witness search, exact hypergeometric count, `1 / 16` scale bound, and `O(log n)` union bound |
| §5.3 (`main.tex:340-346, 362-366`) | `reconstructPath`, `reconstructPath_correct_of_pos`, `reconstructSquaringWalk`, `reconstructSquaringWalk_correct`, `reconstructCycleFromTriangle`, `reconstructCycleFromTriangle_spec` | Path and cycle backtracking plus original-rate profit recovery |
| §5.4 (`main.tex:368-371`) | `polyEncodeMatrix`, `polyEncodeMatrix_mul_spec`, `preprocessing_postprocessing_dominated` | Alon–Galil–Margalit polynomial matrix-multiplication reduction and complexity dominance |
| End-to-end witnesses | `cryptoArbitrageNetwork`, `cryptoArbitrageNetwork_spec`, `endToEndPipelineWitness` | Unconditional non-degenerate 3-currency and 4-node multi-market witnesses |

## Formalization Notes

During formalization of `arXiv:1807.05715`, five compiled statement discrepancies were identified
and clarified with formal counterexamples and sharp repairs under standard Lean axioms:

1. **Reverse-edge spread formula (`main.tex:131-132`, `arXiv:1807.05715`)**: Section 2 sets the
   reverse edge weight to `w(v, u) = 1 / (w(u, v) * ε)` with `0 < ε < 1` and concludes that going
   back and forth between two nodes never results in a profit. Under this literal formula,
   `w(u, v) * w(v, u) = 1 / ε > 1`, so every 2-cycle is strictly profitable
   (`literal_spread_two_cycle_profitable`, `literal_spread_network_counterexample`). The intended
   spread-discounted reverse rate is `w(v, u) = ε / w(u, v)`, which yields 2-cycle return
   `ε < 1` and eliminates profitable 2-cycles (`repaired_spread_two_cycle_unprofitable`).
2. **Cross-length shift bias of Step 2 scaling (`main.tex:252-254, 477`, `arXiv:1807.05715`)**:
   Multiplying every Step-1 weight by `k = 1 / min_w` before taking logarithms gives the exact
   additive weight `w^III(C) = |C| * log k - log p(C)` (`cycleWeight_step3_eq`). When `k = 1`
   (`cycleWeight_step3_eq_neg_log_of_scale_one`) or among cycles of equal length
   (`cycleWeight_step3_le_iff_of_same_length`), minimizing `w^III(C)` is strictly equivalent to
   maximizing `p(C)`. Whenever `k > 1`, however, longer cycles incur an additional penalty of
   `|C| * log k`. Consequently, the statement at `main.tex:477` that a negative profit on the
   minimum-weight cycle implies no profitable cycle exists does not hold in general:
   `cycleWeight_step3_cross_length_counterexample` constructs a 3-currency loopless network with
   canonical scaling factor `k = 10` containing a losing 2-cycle (`p = 9/10 < 1`) and a
   profitable 3-cycle (`p = 2 > 1`) where the losing 2-cycle has strictly smaller `w^III` weight
   and strictly smaller `w^IV` weight for every multiplier `c ≥ 1`.
3. **Ceiling rounding and edge-weight uniqueness (`main.tex:255-260, 457`, `arXiv:1807.05715`)**:
   Step 4 satisfies `c * w^III(C) ≤ w^IV(C) < c * w^III(C) + |C|` (`cycleWeight_step4_lower_bound`,
   `cycleWeight_step4_upper_bound`), so choosing `c` sufficiently large relative to the gap
   between distinct cycle weights preserves same-length cycle ordering
   (`cycleWeight_step4_preserves_strict_order_of_large_multiplier`). However, choosing `c` merely
   large enough to make all rounded edge weights pairwise distinct (100% unique transformed
   values, as described at `main.tex:257, 457`) does not suffice to preserve cycle-sum ordering,
   even for equal-length cycles (`weightStep4_injectivity_not_sufficient_counterexample`). Also,
   at any edge attaining `min_w`, `w^II = 1`, `w^III = 0`, and `w^IV = ⌈c * 0⌉ = 0`
   (`exists_edge_weightStep2_canonical_eq_one`), so repeated-squaring midpoint-witness
   backtracking (`reconstructSquaringWalk_correct`) is formalized alongside strictly-positive
   successor backtracking (`reconstructPath_correct_of_pos`) to handle zero-weight edges cleanly.
4. **APSP minimum-cycle identity (`main.tex:161`, `arXiv:1807.05715`)**: Section 3 states that
   given a matrix `D` with `d[u, v] ≤ D[u, v]`, the minimum weight cycle has weight
   `min_{u, v} (D[u, v] + w(u, v))`. On directed graphs, completing edge `(u, v)` to a cycle
   requires a shortest path from `v` back to `u`, i.e. `D[v, u] + w(u, v)`, and exact shortest
   distances `D = d` are needed so `D` does not strictly overestimate cycle lengths
   (`isMinCycleWeight_of_isShortestDistances`, `apsp_formula_literal_counterexample`).
5. **Distance-product and witness-section notation (`main.tex:322, 340, 360-361`, `arXiv:1807.05715`)**:
   The display equation at `main.tex:322` prints `min_k (a_{uk} + b_{vk})` with transposed second
   index rather than the standard `(min, +)` product `min_k (a_{uk} + b_{kv})` used in
   `main.tex:343` (`two_hop_distance_product`, `distance_product_transpose_typo_counterexample`).
   Minor local notational slips at `main.tex:340` (`i` for `u`), `main.tex:360` (`R_s` for `R_t`),
   and `main.tex:361` (`\star` for scalar weight addition `+`) are formalized with their standard
   intended meanings.
