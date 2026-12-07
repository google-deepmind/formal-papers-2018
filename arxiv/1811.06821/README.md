# Formalization of *Tangles are Decided by Weighted Vertex Sets* (`arXiv:1811.06821v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tangles are Decided by Weighted Vertex Sets*
- **Authors**: Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen
- **Copyright**: Copyright © 2018–2020 Christian Elbracht, Jay Lilian Kneip, and Maximilian Teegen, retained under CC BY 4.0.
- **Source**: https://arxiv.org/abs/1811.06821 (`arXiv:1811.06821v4`, source file `weighted-deciders-journal.tex`; published in *Advances in Combinatorics* 2020:9, DOI: `10.19086/aic.13691`, https://doi.org/10.19086/aic.13691)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1811_06821/`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from `arXiv:1811.06821v4` by translating and formalizing its mathematical definitions, open problem, lemmas, theorems, example, and remarks in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete Lean 4 formalization of `arXiv:1811.06821v4` (`weighted-deciders-journal.tex`, Sections 1–3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero unformalized sections.

Every mathematical statement in the paper is formalized directly on standard Mathlib graph (`SimpleGraph`, `Graph`), hypergraph (`Hypergraph`), matrix, and set-separation types:

1. **Section 1 — Introduction (Problem 1 and `{0, 1}`-weight equivalence)**:
   - `PaperLib.SimpleGraph.DecidesByMajority` and `PaperLib.SimpleGraph.DiestelMajorityVoteQuestion`: Diestel's open Problem 1 asking whether every `k`-tangle in a finite simple graph is decided by majority vote `|A ∩ X| < |B ∩ X|` for some vertex subset `X ⊆ V`.
   - `Papers.arxiv_1811_06821.exists_decidesByMajority_iff_exists_zero_one_weight`: equivalence on finite graphs between a majority-vote decider `X ⊆ V` and a `{0, 1}`-valued weight function `w : V → ℕ`.
   - `PaperLib.SimpleGraph.IsTangle.exists_decidesByMajority_of_completeGraph`, `Papers.arxiv_1811_06821.decidesByMajority_univ_of_isVertexConnected`, and `Papers.arxiv_1811_06821.exists_decidesByMajority_of_le_one`: unconditional majority-vote solvability for complete graphs, `k`-vertex-connected finite graphs, and tangles of order `k ≤ 1`.
2. **Section 2 — Weighted Deciders (Theorems 2 and 5, Lemmas 3 and 4, Hypergraph Remark)**:
   - **Lemma 3** (`PaperLib.SetSeparation.IsProfile.ncard_inter_sep_lt`, `PaperLib.SimpleGraph.IsTangle.ncard_inter_sep_lt`, `PaperLib.Hypergraph.IsTangle.ncard_inter_sep_lt`): maximal-separation cross-counting inequality for distinct maximal separations `(A, B)` and `(C, D)` of a `k`-profile or `k`-tangle,
     $$|A \cap (C \cap D)| + |C \cap (A \cap B)| < |B \cap (C \cap D)| + |D \cap (A \cap B)|.$$
   - **Lemma 4** (`PaperLib.Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg`, `PaperLib.Matrix.exists_tucker_skewSymmetric_real`): Tucker's skew-symmetric duality lemma for `Kᵀ = -K` (proved over arbitrary linearly ordered fields via Farkas duality and specialized to `Fin n → ℝ`).
   - **Theorem 5** (`Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isRegularProfile`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_finset_of_isRegularProfile`): every regular `k`-profile in a separation universe on a finite ground set `V` is decided by a weight function `w : V → ℕ`.
   - **Theorem 2** (`Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isTangle`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_finset_of_isTangle`): every `k`-tangle in a finite simple graph is decided by a weight function `w : V → ℕ`.
   - **Hypergraph tangle remark** (`Papers.arxiv_1811_06821.exists_nat_weight_decider_of_hypergraph_isTangle`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_hypergraph_isTangle_of_finite`): extension of Theorem 2 to `k`-tangles in hypergraphs with finite vertex set.
3. **Section 3 — Edge-Tangles (Theorems 6, 7, and 10, Lemma 8, Example 9, Real-Weight Remark)**:
   - **Lemma 8** (`Papers.arxiv_1811_06821.pairwise_cross_counting_lt`): cross-counting inequality for distinct maximal bipartitions of an `r`-profile in a finite pairwise weighting `(V, e)`.
   - **Theorem 7** (`Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isPairwiseProfile`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_finset_of_isPairwiseProfile`): every `r`-profile in a finite pairwise weighting `(V, e)` is decided by a vertex weight function `w : V → ℕ`.
   - **Theorem 6** (`Papers.arxiv_1811_06821.exists_nat_weight_decider_of_graph_isEdgeTangle`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_simpleGraph_isEdgeTangle`): every `k`-edge-tangle of a finite multigraph `G : Graph V E` (and in particular every finite simple graph) is decided by a vertex weight function `w : V → ℕ`.
   - **Example 9** (`Papers.arxiv_1811_06821.exampleHypergraph`, `Papers.arxiv_1811_06821.exampleHypergraph_edgeSet_ncard`, `Papers.arxiv_1811_06821.exampleHyperedge_ncard`, `Papers.arxiv_1811_06821.exampleHypergraph_regular`): the uniform `ℓ`-regular hypergraph on the `ℓ`-element subsets of `[k]` with `k` hyperedges of size `Nat.choose (k - 1) (l - 1)`.
   - **Theorem 10** (`Papers.arxiv_1811_06821.isHypergraphEdgeTangle_exampleEdgeTangle`, `Papers.arxiv_1811_06821.not_exists_nat_weight_decider_exampleEdgeTangle`, `Papers.arxiv_1811_06821.exists_isHypergraphEdgeTangle_not_exists_nat_weight_decider`): for `3 ≤ l` and `2 * l ≤ k` (hence `6 ≤ k`), `exampleHypergraph k l` has a `k`-edge-tangle admitting no `ℕ`-valued (and no nonnegative `ℝ`-valued) weighted decider.
   - **Real-weight remark** (`Papers.arxiv_1811_06821.not_exists_real_weight_decider_exampleEdgeTangle`): when `k = 2 * l` and `3 ≤ l`, the `k`-edge-tangle of Theorem 10 has no weighted decider even with arbitrary (possibly negative) real-valued weights `w : V → ℝ`.

## Module Mapping

| Source Section (`weighted-deciders-journal.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Problem 1, `{0, 1}`-weight equivalence, and Section 1–2 witnesses | `PaperLib/Combinatorics/SetFamily/SetSeparation/Profile.lean`, `Papers/arxiv_1811_06821/MajorityAndWitnesses.lean` | `PaperLib.SimpleGraph.DecidesByMajority`, `PaperLib.SimpleGraph.DiestelMajorityVoteQuestion`, `Papers.arxiv_1811_06821.exists_decidesByMajority_iff_exists_zero_one_weight`, `Papers.arxiv_1811_06821.pendantCoreGraph`, `Papers.arxiv_1811_06821.cliquePendantHypergraph` |
| Section 2: Separation universes, profiles, and Lemma 3 | `PaperLib/Combinatorics/SetFamily/SetSeparation/Basic.lean`, `PaperLib/Combinatorics/SetFamily/SetSeparation/Profile.lean` | `PaperLib.SetSeparation.IsUniverse`, `PaperLib.SetSeparation.IsProfile`, `PaperLib.SetSeparation.IsRegularProfile`, `PaperLib.SetSeparation.IsProfile.ncard_inter_sep_lt`, `PaperLib.SimpleGraph.IsTangle.ncard_inter_sep_lt`, `PaperLib.Hypergraph.IsTangle.ncard_inter_sep_lt` |
| Section 2: Lemma 4 (Tucker duality) | `PaperLib/Optimization/LinearProgramming/TuckerDuality.lean` | `PaperLib.Matrix.exists_nonneg_mulVec_nonneg_and_add_pos_of_transpose_eq_neg`, `PaperLib.Matrix.exists_tucker_skewSymmetric_real` |
| Section 2: Theorem 2, Theorem 5, and hypergraph vertex-tangle remark | `Papers/arxiv_1811_06821/WeightedDeciders.lean` | `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isRegularProfile`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isTangle`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_hypergraph_isTangle` |
| Section 3: Lemma 8, Theorem 7, Theorem 6, and multigraph/real-weighting witnesses | `Papers/arxiv_1811_06821/EdgeTangles.lean` | `Papers.arxiv_1811_06821.pairwise_cross_counting_lt`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_isPairwiseProfile`, `Papers.arxiv_1811_06821.exists_nat_weight_decider_of_graph_isEdgeTangle`, `Papers.arxiv_1811_06821.doubledK4Graph`, `Papers.arxiv_1811_06821.halfIntWeighting` |
| Section 3: Example 9, Theorem 10, and real-weight remark | `Papers/arxiv_1811_06821/HypergraphEdgeTangles.lean` | `Papers.arxiv_1811_06821.exampleHypergraph`, `Papers.arxiv_1811_06821.exampleEdgeTangle`, `Papers.arxiv_1811_06821.isHypergraphEdgeTangle_exampleEdgeTangle`, `Papers.arxiv_1811_06821.not_exists_nat_weight_decider_exampleEdgeTangle`, `Papers.arxiv_1811_06821.not_exists_real_weight_decider_exampleEdgeTangle` |

## Formalization Notes

- **Carrier types**: Vertex-tangles in Section 2 use Mathlib's `SimpleGraph V` and `Hypergraph V`. Multigraph edge-tangles in Theorem 6 use Mathlib's `Graph V E` (which natively permits parallel edges and loops), together with a specialization to `SimpleGraph V` via `Graph.ofSimpleGraph`.
- **Order parameters**: Following Mathlib cardinality conventions, integer tangle and profile orders `k` are parameterized by `k : ℕ` (for `k ≤ 0` no separation or edge cut has order `< k`, so the theorems hold vacuously). In Theorem 7, the threshold `r : ℝ` is unrestricted (covering all `r > 0`, and holding vacuously for `r ≤ 0`). In Theorem 10, the hypotheses `3 ≤ l` and `2 * l ≤ k` automatically entail `6 ≤ k`.
- **Minor typesetting slips in `weighted-deciders-journal.tex`**:
  - In the partial-order definition immediately following Theorem 5, the source text prints "$A \cup C$ and $B \supseteq D$" where "$A \subseteq C$ and $B \supseteq D$" is intended (matching the partial order used throughout Sections 2 and 3).
  - In the final sentence of the proof of Lemma 8, the source text refers to "adding" $\sum_{u \in A \cap C} \sum_{v \in B \cap D} e(u, v)$ to both sides, whereas subtracting that common term from both sides of $|(A \cap C, B \cup D)| < |(A \cup C, B \cap D)|$ yields the stated inequality. Both the statement of Lemma 8 and all downstream theorems are unaffected.
