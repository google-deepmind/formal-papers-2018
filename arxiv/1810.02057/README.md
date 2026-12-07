# Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tran Hung Cuong, Jen-Chih Yao, and Nguyen Dong Yen**, *Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem*, `arXiv:1810.02057v1` (2018).

## Formalization Notes

Statement discrepancies and arithmetic notes observed while formalizing `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`):

1. **Proposition 3 (, `CYY_p1_181004f.tex` lines 226–231; also referenced in Remark , line 390)**:
   - *Source statement*: "If $\bar{\mathbf{x}} = (\bar{\mathbf{x}}^1, \dots, \bar{\mathbf{x}}^k) \in \mathbb{R}^{n \times k}$ is a global solution of `(2)`, then the components of $\bar{\mathbf{x}}$ are pairwise distinct, i.e., $\bar{\mathbf{x}}^{j_1} \neq \bar{\mathbf{x}}^{j_2}$ whenever $j_2 \neq j_1$." In the proof (line 228), the inequality "$k \leq n$, one has $k - 1 < n$" is written in place of $k \leq |A|$ (or $k \leq m$ with pairwise distinct data points $\mathbf{a}^1, \dots, \mathbf{a}^m$) to deduce the pigeonhole step $|A[\bar{\mathbf{x}}^{j_0}]| \geq 2$.
   - *Counterexample without distinct data points*: When $m = k = 2$ and $\mathbf{a}^1 = \mathbf{a}^2 = (0, 0) \in \mathbb{R}^2$ (satisfying $1 \leq k \leq m$ and $k \leq n$), the constant tuple $\bar{\mathbf{x}} = ((0, 0), (0, 0))$ achieves $f(\bar{\mathbf{x}}) = 0$ and is therefore a global solution of `(2)`, yet $\bar{\mathbf{x}}^1 = \bar{\mathbf{x}}^2$. This is verified in `Papers.arxiv_1810_02057.counterexample_prop_distinct_components` (`BasicProperties.lean`).
   - *Formalized repair*: Proved under the sharp cardinality condition $k \leq |A|$ (`hasDistinctComponents_of_isGlobalSolution_of_le_card_image` and `nontriviality_of_global_solution_of_le_card_image`) as well as under $k \leq m$ with pairwise distinct data points (`hasDistinctComponents_of_isGlobalSolution` and `nontriviality_of_global_solution`).

2. **Example 1 (, items (b) and (d), `CYY_p1_181004f.tex` lines 287, 291, and 307)**:
   - *Source values*: For $A = \{(0, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$ ($m = 3$, $n = 2$, $k = 2$), item (b) reports $f(\mathbf{x}) = \frac{1}{3}$ at $\mathbf{x} = ((\frac{1}{3}, \frac{1}{3}), (2, 3))$, while item (d) (and the prose at line 307) reports $f(\mathbf{x}) = \frac{4}{9}$ at $\mathbf{x} = ((0, 0), (\frac{1}{2}, \frac{1}{2}))$. Note that Example 2 (, line 472) subsequently evaluates the permuted system $\bar{\mathbf{x}} = ((\frac{1}{2}, \frac{1}{2}), (0, 0))$ as $f(\bar{\mathbf{x}}) = \frac{1}{3}$.
   - *Exact values and counterexamples*: Direct evaluation gives
     $$f\big(\big((\tfrac{1}{3}, \tfrac{1}{3}), (2, 3)\big)\big) = \frac{1}{3}\Big(\frac{2}{9} + \frac{5}{9} + \frac{5}{9}\Big) = \frac{4}{9} \neq \frac{1}{3}$$
     and
     $$f\big(\big((0, 0), (\tfrac{1}{2}, \tfrac{1}{2})\big)\big) = \frac{1}{3}\Big(0 + \frac{1}{2} + \frac{1}{2}\Big) = \frac{1}{3} \neq \frac{4}{9}.$$
     These inequalities and exact values are verified in `Papers.arxiv_1810_02057.counterexample_kmeans_example_b_obj`, `Papers.arxiv_1810_02057.kmeans_example_b`, `Papers.arxiv_1810_02057.counterexample_kmeans_example_d_obj`, and `Papers.arxiv_1810_02057.kmeans_example_d` (`Examples.lean`). All qualitative optimality conclusions in Examples 2–4 remain unaffected.

## Source & Attribution

- **Title**: *Qualitative Properties of the Minimum Sum-of-Squares Clustering Problem*
- **Author(s)**: Tran Hung Cuong, Jen-Chih Yao, Nguyen Dong Yen
- **Copyright**: Copyright © 2018 Tran Hung Cuong, Jen-Chih Yao, Nguyen Dong Yen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.02057 (`arXiv:1810.02057v1`); arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, remark, and worked example in `CYY_p1_181004f.tex` (`arXiv:1810.02057v1`) is formalized in `namespace Papers.arxiv_1810_02057` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or external conjecture hypotheses.

Minor statement and arithmetic discrepancies in Proposition 3 and Example 1 are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`. Figure 1 (`Figure_1f.png`, illustrating item (e) of Example 1) shows the three circles centered at $\mathbf{a}^1, \mathbf{a}^2, \mathbf{a}^3$ passing through $\mathbf{x}^1 = (\frac{1}{3}, \frac{1}{3})$ with $\mathbf{x}^2 = (1 + \frac{\sqrt{5}}{3}, 0)$ on the boundary of the disk centered at $\mathbf{a}^2$; its geometric content—the boundary membership and tie-set configuration at $\mathbf{x} = ((\frac{1}{3}, \frac{1}{3}), (1 + \frac{\sqrt{5}}{3}, 0))$—is proved analytically in `Examples.lean` (`convergence_analysis_example_items`, `convergence_analysis_example_frontier`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1810_02057/Defs.lean` | Euclidean product norm bridges (`PiLp 1`, `PiLp 2`), mixed-integer (`msscPsi`, `IsBasicSolution`) and unconstrained (`msscObj`, `IsGlobalSolution`, `IsLocalSolution`, `IsNontrivialLocalSolution`) MSSC problems, attraction sets and natural clustering partitions bridged to `ProbabilityTheory.IsInGenVoronoiCell`, `ProbabilityTheory.clusterWCSS`, and `ProbabilityTheory.partitionWCSS`, data barycenter/radius sets, and the $k$-means operator (`kmeansStep`, `kmeansStopWith`, `msscObj_kmeansStep_le`). |
| `Papers/arxiv_1810_02057/DCCalculus.lean` | Hilbert-space DC minimization necessary condition (`clarkeGradSubdiff_subset_of_isLocalMin_sub`), subdifferential of finite pointwise maxima (`clarkeGradSubdiff_finset_sup'`), Moreau–Rockafellar sum and positive scalar rules on `VariationalAnalysis.clarkeGradSubdiff` / `TauCeti.subdifferential`, and local Lipschitz preservation lemmas on `VariationalAnalysis.IsLocallyLipschitzAt`. |
| `Papers/arxiv_1810_02057/BasicProperties.lean` | Section 2 results: equivalence between problems `(1)` and `(2)` (`equivalence_prop`), nonemptiness of natural clusters (`natural_clustering_property`), global existence, finiteness, and centroid formulas (`thm_basic_facts`, `thm_local_solutions`), distinctness of global solution components (`hasDistinctComponents_of_isGlobalSolution`, `counterexample_prop_distinct_components`), degenerate repeated-point examples (`rem_degenerate_case_two`, `rem_degenerate_case_four`), and containment in subset barycenters, the convex hull, and the data ball. |
| `Papers/arxiv_1810_02057/LocalOptimality.lean` | Section 3 results: DC representation $f = f^1 - f^2$ (`msscObj_eq_msscF1_sub_msscF2`), active index formula (`meaning_of_Ji`), subdifferential formulas on `PiLp 2`, global-to-nontrivial-local implication (`nontriviality_of_global_solution`), and necessary and sufficient conditions for nontrivial local optimality (`necessary_optimality_condition`, `sufficient_optimality_condition`). |
| `Papers/arxiv_1810_02057/Examples.lean` | Worked planar examples ($m = 3$, $n = 2$, $k = 2$): $k$-means runs (`kmeans_example_a`–`kmeans_example_e`), global vs. local-nonglobal solutions (`basic_example_solutions`), complete description, unboundedness, and non-closedness of nontrivial local solutions (`local_solutions_example_iff`, `local_solutions_example_unbounded_and_not_isClosed`), and boundary convergence analysis (`convergence_analysis_example_items`, `convergence_analysis_example_frontier`). |
| `Papers/arxiv_1810_02057/Stability.lean` | Section 4 stability properties: local Lipschitz continuity of the optimal value function (`isLocallyLipschitzAt_msscVal`, `lipschitz_property_of_v`), local upper Lipschitz property of the global solution map (`upper_lipschitz_property_of_v`, `upper_lipschitz_property_of_v_coords`), and the Aubin property of the local solution map (`aubin_property_of_F1`, `aubin_property_of_F1_coords`, `hasAubinPropertyAt_localSolutionSet`). |
| `Papers/arxiv_1810_02057.lean` | Top-level umbrella module re-exporting all six leaf modules. |
