# Spectral Bounds for Non-Uniform Hypergraphs Using Weighted Clique Expansion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ashwin Guha and Ambedkar Dukkipati, *"Spectral bounds for non-uniform hypergraphs using weighted clique expansion"* (`arXiv:1808.04553v1`, 2018-08-14).

## Formalization Notes

The notes below record statement discrepancies between the compiled LaTeX source (`fs_conf_05.tex`, `arXiv:1808.04553v1`) and the formalized Lean 4 theorems in `namespace Papers.arxiv_1808_04553`. Routine positivity, cardinality, non-emptiness, and totalized-denominator conditions made explicit during formalization are noted briefly in the module docstrings and omitted here.

### 1. Unadjusted Hypergraph Zhu-Degree Upper Bound (`fs_conf_05.tex`, Section 2, Line 203 & Theorem 2.8, Lines 216–242)

- **Source statement**: Line 203 states that the simple-graph Zhu bound (Theorem 2.6, in terms of combinatorial hyperedge degrees $d_i$ and average neighbor combinatorial degrees $m_i$) holds in the same form for $k$-uniform hypergraphs, and Theorem 2.8 (lines 216–218) states that multiplying the same expression by $\frac{k_{\max} - 1}{k_{\min} - 1}$ bounds $\lambda_n$ for general non-uniform hypergraphs.
- **Note**: In the proof of Theorem 2.8 (lines 221–237), substituting $f(i,j) = \delta_i + \delta_j$ into Lemma 2.7 (Theorem 2.3 of Dongmei Zhu, *Linear Algebra and its Applications* 432(11), 2010, pp. 2764–2772) yields sums over primal-graph neighbors $\ell \in N(i)$. Line 236 bounds $\sum_{\ell \in N(i)} (\delta_i + \delta_\ell)$ by $(k_{\max} - 1) d_i (d_i + m_i)$, which implicitly equates the primal-graph neighborhood size $|N(i)|$ with the hyperedge incidence degree $d_i$ and treats weighted clique adjacency counts $a_{ij}$ as unit weights. Both assumptions fail for hypergraphs of rank $\ge 3$ (a single $k$-edge contributes $k - 1$ primal-graph neighbors to a vertex, and multiple hyperedges may share a pair $\{i, j\}$). Consequently, neither the uniform claim (line 203) nor the $(k_{\max} - 1)/(k_{\min} - 1)$-scaled bound (Theorem 2.8) holds in general, even for connected hypergraphs with $k_{\min} \ge 2$.
- **Lean counterexamples** (`Papers/arxiv_1808_04553/ZhuCounterexamples.lean`, `Papers/arxiv_1808_04553/EdgeDegreeCounterexample.lean`):
  - `Papers.arxiv_1808_04553.not_claimedZhuBound_singleEdgeFour`: the connected `4`-uniform single-edge hypergraph `singleEdgeFour` on `Fin 4` satisfies `claimedZhuBound singleEdgeFour ≤ 2 < 4 ≤ cliqueLapMaxEigenvalue singleEdgeFour`.
  - `Papers.arxiv_1808_04553.not_claimedZhuBound_exampleTwoNine`: the connected `3`-uniform hypergraph `exampleTwoNine` from Example 2.9 on `Fin 5` satisfies `claimedZhuBound exampleTwoNine ≤ 4 < 8 < cliqueLapMaxEigenvalue exampleTwoNine` ($\lambda_n = 6 + \sqrt{5} \approx 8.236$).
  - `Papers.arxiv_1808_04553.not_claimedZhuBound_nonUniformZhuWitness`: the connected strictly non-uniform hypergraph `{{0, 1, 2, 3}, {0, 1, 2}}` on `Fin 4` (`minRank = 3`, `maxRank = 4`) satisfies `claimedZhuBound nonUniformZhuWitness = 9 / 2 < 7 ≤ cliqueLapMaxEigenvalue nonUniformZhuWitness`.
- **Repaired formalization** (`Papers/arxiv_1808_04553/ZhuBounds.lean`): Using the weighted-clique adjacency weights $a_{ij}$ and Laplacian degrees $\delta_i$ throughout gives the sharp weighted hypergraph Zhu lemma (`Papers.arxiv_1808_04553.cliqueLapMaxEigenvalue_le_weighted_zhu`) and theorem (`Papers.arxiv_1808_04553.cliqueLapMaxEigenvalue_le_weighted_zhu_lapDeg`), which improve $\max_{i \sim j}(\delta_i + \delta_j)$ (`Papers.arxiv_1808_04553.weighted_zhu_lapDeg_le_max_adj_cliqueLapDeg_add`) and specialize to Lemma 2.7 and Theorem 2.6 on simple graphs (`Papers.arxiv_1808_04553.simpleGraph_maxLapEigenvalue_le_zhu`, `Papers.arxiv_1808_04553.simpleGraph_maxLapEigenvalue_le_zhu_degree`).

### 2. Printed `k_{\max} - 1` Denominator in Max-Cut Upper Bound (`fs_conf_05.tex`, Section 3, Theorem 3.3, Line 296)

- **Source statement**: Theorem 3.3 states
  $$\mathrm{mc}(H) \le \frac{n \lambda_n}{4(k_{\max} - 1)}.$$
- **Note**: Substituting $|S|(n - |S|) \le n^2 / 4$ into the upper bound $|\partial S| \le \frac{\lambda_n |S|(n - |S|)}{n(k_{\min} - 1)}$ of Lemma 3.1 yields $k_{\min} - 1$ in the denominator rather than $k_{\max} - 1$. Because $(k_{\max} - 1)^{-1} < (k_{\min} - 1)^{-1}$ whenever $k_{\min} < k_{\max}$, the printed inequality with $k_{\max} - 1$ can fail on connected non-uniform hypergraphs.
- **Lean counterexamples** (`Papers/arxiv_1808_04553/ConnectivityExamples.lean`):
  - `Papers.arxiv_1808_04553.not_maxCut_le_maxRank_exampleConnHp`: the connected non-uniform hypergraph `exampleConnHp` from Example 3.5 (`Fin 6`, `minRank = 2`, `maxRank = 4`, $\lambda_n = 7$, $\mathrm{mc}(H') = 4$) satisfies $6 \cdot 7 / (4 \cdot (4 - 1)) = 7 / 2 < 4 = \mathrm{mc}(H')$.
  - `Papers.arxiv_1808_04553.not_maxCut_le_maxRank_fin_four`: the connected non-uniform hypergraph `{{0, 1}, {2, 3}, {0, 1, 2, 3}}` on `Fin 4` (`minRank = 2`, `maxRank = 4`, $\lambda_n = 6$, $\mathrm{mc}(H) = 3$) satisfies $4 \cdot 6 / (4 \cdot (4 - 1)) = 2 < 3 = \mathrm{mc}(H)$.
- **Repaired formalization** (`Papers/arxiv_1808_04553/ConnectivityBounds.lean`): `Papers.arxiv_1808_04553.maxCut_le` proves the sharp bound with `minRank H - 1` whenever `2 ≤ minRank H`, and `Papers.arxiv_1808_04553.isUniform_maxCut_le` records the `k`-uniform specialization where $k_{\min} = k_{\max} = k$.

## Source & Attribution

- **Title**: *Spectral bounds for non-uniform hypergraphs using weighted clique expansion*
- **Author(s)**: Ashwin Guha, Ambedkar Dukkipati
- **Copyright**: Copyright © 2018 Ashwin Guha, Ambedkar Dukkipati (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/1808.04553](https://arxiv.org/abs/1808.04553) (`arXiv:1808.04553v1`, published 2018-08-14; arXiv math.CO (2018); TeX source `fs_conf_05.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom profile**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero custom axioms, and zero external megatheorems or open-conjecture hypotheses.
- **TeX scope**: Covers Sections 1–4 of `fs_conf_05.tex` (`arXiv:1808.04553v1`, lines 1–469, up to `\end{document}`), with all declarations inside `namespace Papers.arxiv_1808_04553`. All hypergraphs depicted in the figures (`G_1`, `G_2`, `H`, `H'`) are defined explicitly in the TeX prose and formalized verbatim.
- **Statement repairs and counterexamples**: Two inequalities stated in the preprint—the unadjusted hypergraph Zhu-type degree bound (Section 2, line 203 and Theorem 2.8) and the `k_{\max} - 1` max-cut denominator (Section 3, Theorem 3.3)—do not hold as printed. Both are refuted by formal Lean counterexamples on connected hypergraphs and proved in their sharp amended forms; see `## Formalization Notes`. In Example 3.5 (line 321), a benign `8 * 6` denominator slip in place of `3^2 * 6` still evaluates to `2`, and both expressions are verified in `ConnectivityExamples.lean`.

## Section-to-Module Map

All declarations below reside in `namespace Papers.arxiv_1808_04553`.

| Source section | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Section 1 | [Defs.lean](Papers/arxiv_1808_04553/Defs.lean) | `minRank`, `cliqueAdjCount`, `cliqueAdjMatrix`, `cliqueLapDeg`, `cliqueLapDeg_eq_sum_card_sub_degree`, `isUniform_cliqueLapDeg_eq`, `minRank_sub_one_mul_degree_le_cliqueLapDeg`, `cliqueLapDeg_le_maxRank_sub_one_mul_degree`, `exists_degree_lt_and_cliqueLapDeg_gt`, `cliqueLapMatrix`, `dotProduct_cliqueLapMatrix_mulVec` |
| Section 1 | [SpectralConnectivity.lean](Papers/arxiv_1808_04553/SpectralConnectivity.lean) | `cliqueLapEigenvalues`, `cliqueLapMaxEigenvalue`, `cliqueLapSecondEigenvalue`, `cliqueLapEigenvalues_nonneg`, `cliqueLapEigenvalues_zero`, `cliqueLapSecondEigenvalue_pos_iff_isConnected` |
| Section 1 & Section 4 | [SimpleGraphBridge.lean](Papers/arxiv_1808_04553/SimpleGraphBridge.lean) | `simpleGraph_toHypergraph_cliqueAdjMatrix`, `simpleGraph_toHypergraph_cliqueLapDeg`, `simpleGraph_toHypergraph_cliqueLapMatrix`, `exampleIntroG1`, `exampleIntroG2`, `isEmpty_exampleIntroG1_iso_exampleIntroG2`, `exampleIntroG1_cliqueAdjMatrix_ne`, `singleEdgeFour`, `exists_nonIso_same_cliqueLapMatrix_distinct_ranks` |
| Section 2 (Prop. 2.1) | [CompleteUniformSpectrum.lean](Papers/arxiv_1808_04553/CompleteUniformSpectrum.lean) | `completeUniform`, `completeUniform_eq_tauCeti_complete`, `completeUniform_cliqueLapMatrix`, `completeUniform_cliqueLapMatrix_charpoly`, `completeUniform_cliqueLapEigenvalues`, `completeUniform_eigvec_zero`, `completeUniform_eigvec_pos` |
| Section 2 (Prop. 2.2 defs) | [MultipartiteBasic.lean](Papers/arxiv_1808_04553/MultipartiteBasic.lean) | `completeMultipartite`, `completeMultipartite_cliqueLapMatrix_eq_shiftedBlockEquitableMatrix`, `completeMultipartiteCoeff`, `completeMultipartitePoly`, `completeMultipartitePoly_monic`, `completeMultipartitePoly_natDegree` |
| Section 2 (Prop. 2.2 & `5`-partition) | [MultipartiteSpectrum.lean](Papers/arxiv_1808_04553/MultipartiteSpectrum.lean) | `completeMultipartitePoly_splits`, `completeMultipartite_cliqueLapMatrix_charpoly`, `completeMultipartite_cliqueLapMatrix_roots`, `completeMultipartite_cliqueLapMatrix_count_zero`, `completeMultipartite_five_poly_eq`, `completeMultipartite_five_roots` |
| Section 2 (Prop. 2.3) | [StarSpectrum.lean](Papers/arxiv_1808_04553/StarSpectrum.lean) | `starHypergraph`, `starHypergraph_card_vertices`, `starHypergraph_cliqueLapMatrix_charpoly`, `starHypergraph_cliqueLapEigenvalues`, `starHypergraph_eigvec_zero`, `starHypergraph_eigvec_order`, `starHypergraph_eigvec_one`, `starHypergraph_eigvec_k` |
| Section 2 (Props. 2.4–2.5) | [DegreeEigenBounds.lean](Papers/arxiv_1808_04553/DegreeEigenBounds.lean) | `cliqueLapMaxEigenvalue_le_two_mul_maxCliqueLapDeg`, `cliqueLapMaxEigenvalue_le_max_adj_cliqueLapDeg_add`, `max_adj_cliqueLapDeg_add_le_two_mul_maxCliqueLapDeg` |
| Section 2 (Thm. 2.6, Lem. 2.7, Thm. 2.8) | [ZhuBounds.lean](Papers/arxiv_1808_04553/ZhuBounds.lean) | `cliqueLapMaxEigenvalue_le_weighted_zhu`, `cliqueLapMaxEigenvalue_le_weighted_zhu_lapDeg`, `weighted_zhu_lapDeg_le_max_adj_cliqueLapDeg_add`, `simpleGraphAvgNeighborDegree`, `simpleGraph_maxLapEigenvalue_le_zhu`, `simpleGraph_maxLapEigenvalue_le_zhu_degree` |
| Section 2 (Line 203 & Thm. 2.8 counterexamples) | [ZhuCounterexamples.lean](Papers/arxiv_1808_04553/ZhuCounterexamples.lean) | `avgNeighborDegree`, `claimedZhuPairBound`, `claimedZhuBound`, `not_claimedZhuBound_singleEdgeFour`, `nonUniformZhuWitness`, `not_claimedZhuBound_nonUniformZhuWitness` |
| Section 2 (Ex. 2.9) | [EdgeDegreeCounterexample.lean](Papers/arxiv_1808_04553/EdgeDegreeCounterexample.lean) | `simpleGraph_maxLapEigenvalue_le_max_adj_degree_add`, `exampleTwoNine`, `exampleTwoNine_max_edge_degree_sum`, `exampleTwoNine_cliqueLapMatrix_charpoly`, `exampleTwoNine_cliqueLapMaxEigenvalue_eq`, `exampleTwoNine_max_edge_degree_sum_lt_cliqueLapMaxEigenvalue`, `not_claimedZhuBound_exampleTwoNine` |
| Section 3 (Fiedler Rayleigh) | [FiedlerRayleigh.lean](Papers/arxiv_1808_04553/FiedlerRayleigh.lean) | `cliqueLapSecondEigenvalue_mul_le_dotProduct`, `cliqueLap_rayleigh_fiedler_sandwich`, `cliqueLapSecondEigenvalue_eq_sInf_fiedler`, `cliqueLapMaxEigenvalue_eq_sSup_fiedler` |
| Section 3 (Lemma 3.1, Thms. 3.2–3.4) | [ConnectivityBounds.lean](Papers/arxiv_1808_04553/ConnectivityBounds.lean) | `edgeBoundary`, `edgeDensitySet`, `maxCut`, `isoperimetricNumber`, `edgeBoundary_card_lower_bound`, `edgeBoundary_card_upper_bound`, `edgeDensitySet_lower_bound`, `edgeDensitySet_upper_bound`, `maxCut_le`, `isUniform_maxCut_le`, `le_isoperimetricNumber` |
| Section 3 (Ex. 3.5) & Section 4 | [ConnectivityExamples.lean](Papers/arxiv_1808_04553/ConnectivityExamples.lean) | `exampleConnH`, `exampleConnH_boundaries`, `exampleConnHp`, `exampleConnHp_boundaries`, `not_maxCut_le_maxRank_exampleConnHp`, `not_maxCut_le_maxRank_fin_four`, `singleEdgeFour_edgeBoundary_ne_top` |

## Building

From the package root, run:

```bash
lake build
```
