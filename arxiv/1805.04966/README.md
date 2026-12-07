# On the $k$-Partition Dimension of Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alejandro Estrada-Moreno**, *On the $k$-partition dimension of graphs*, `arXiv:1805.04966v2` (2018).

## Formalization Notes

The notes below record two mathematical discrepancies encountered in the compiled LaTeX source `main.tex` of Alejandro Estrada-Moreno, *On the $k$-partition dimension of graphs* (`arXiv:1805.04966v2`), together with their verified Lean 4 counterexamples under standard Lean axioms inside `namespace Papers.arxiv_1805_04966`. All numbered theorems, propositions, and corollaries of `arXiv:1805.04966v2` hold as stated.

---

### 1. Figure 2 (`main.tex:405, 407-437`)

#### Source statement
Immediately after Equation (2) (`main.tex:401-403`),

$$\mathrm{pd}_k(T) \le \dim_k(T) + 1 = \sum_{w \in \mathcal{M}(T)} I_k(w) + 1,$$

`main.tex:405` states that this upper bound is achieved by the 10-vertex non-path tree $T$ shown in Figure 2, and the figure caption (`main.tex:435`) states that

$$\Pi = \bigl\{\{1\}, \{2\}, \{3, 4, 5, 6, 7, 8\}, \{9\}, \{10\}\bigr\}$$

is a $2$-partition basis of $T$ of cardinality $|\Pi| = 5 = \dim_2(T) + 1$.

#### Formalization analysis & counterexample (`Papers/arxiv_1805_04966/Fig2Tree.lean`)
In `Fig2Tree.lean`, the 10-vertex non-path tree `fig2Tree : SimpleGraph (Fin 10)` formalizes Figure 2 (using `0`-based indices `0, ..., 9` for the `1`-based vertex labels `1, ..., 10` of `main.tex:409-434`). We verify that:

- `fig2Tree` is a tree (`fig2Tree_isTree`) not isomorphic to any path graph (`not_iso_pathGraph_fig2Tree`), with $\varsigma(T) = 2$ (`globalVarsigma_fig2Tree`) and $\dim_2(T) = 4$ (`kMetricDim_fig2Tree_two`).
- The 5-part partition `fig2CaptionPartition` from the caption of Figure 2 is a valid $2$-partition generator (`fig2CaptionPartition_isKPartitionGenerator`).
- However, merging leaf $7$ (index `6`) with leaf $9$ (index `8`) and placing leaf $10$ (index `9`) into the central part gives the $4$-part partition

  $$\Pi' = \bigl\{\{1\}, \{2\}, \{7, 9\}, \{3, 4, 5, 6, 8, 10\}\bigr\}$$

  (`fig2WitnessPartition`), which is also a $2$-partition generator of $T$ (`fig2WitnessPartition_isKPartitionGenerator`), while every $2$-partition generator of $T$ has at least $4$ parts (`four_le_kPartitionDim_fig2Tree_two`).

Consequently, $\mathrm{pd}_2(T) = 4 < 5 = \dim_2(T) + 1$ (`kPartitionDim_fig2Tree_two`, `kPartitionDim_fig2Tree_two_lt`), and `fig2CaptionPartition` is not a $2$-partition basis (`not_isKPartitionBasis_fig2CaptionPartition`). Note that the subsequent remarks in `main.tex:446` and `main.tex:633` — stating that $\mathcal{I}_2(T) = 0$ on Figure 2 and that the upper bounds of Theorem 26 and Equation (2) coincide at $\dim_2(T) + 1 = 5$ — hold as written (`treeImprovedExcess_fig2Tree_two`). Moreover, the general inequality $\mathrm{pd}_k(G) \le \dim_k(G) + 1$ (Theorem 17) is sharp, for instance on path graphs $P_n$ ($n \ge 3$) at $k = 1$, where $\dim_1(P_n) = 1$ and $\mathrm{pd}_1(P_n) = 2 = \dim_1(P_n) + 1$ (`kMetricDim_pathGraph_one`, `kPartitionDim_pathGraph_one`).

---

### 2. Intermediate Sub-Claims in Cases 2 and 3 of the Proof of Theorem 26 (`main.tex:612-613`)

#### Source statement
Theorem 26 (`main.tex:554-558`) states that for every non-path tree $T$ and every $k \in \{1, \dots, \varsigma(T)\}$,

$$\mathrm{pd}_k(T) \le k\kappa + \mathcal{I}_k(T) + 1, \qquad \kappa = |\mathcal{M}(T)|.$$

Its proof (`main.tex:560-617`) constructs an explicit partition $\Pi$ of cardinality $k\kappa + \mathcal{I}_k(T) + 1$ (`main.tex:587-607`) and checks that $\Pi$ is a $k$-partition generator in four cases (`main.tex:610-615`):

- **Case 2 (`main.tex:612`)**: For $x \in A_{ij}^l$ and $y \in A_{i'j'}^{l'}$ with $i \ne i'$, the proof notes that $w_i$ or $w_{i'}$ distinguishes $x, y$, writes *"say $w_i$"*, and concludes that all $k$ vertex sets in $A_{i1} \cup A_{i2}$ distinguish $x, y$.
- **Case 3 (`main.tex:613`)**: For $x \in A_{ij}^l$ and $y \in C$ with $|C| \ge 2$, the proof asserts that *"there exists another vertex $w_j \in \mathcal{M}(T)$ different from $w_i$ such that $y$ belongs to the path from $w_j$ to $w_i$"*, and concludes that all $k$ vertex sets in $A_{j1} \cup A_{j2}$ distinguish $x, y$.

#### Formalization analysis & counterexamples (`Papers/arxiv_1805_04966/Fig3Tree.lean`, `TreeUpperBound.lean`)
Both the statement of Theorem 26 (`kPartitionDim_tree_le_improved` in `TreeUpperBound.lean`) and the partition $\Pi$ constructed in `main.tex:587-607` hold without change, while the two intermediate sub-claims in Cases 2 and 3 require choosing an exterior major vertex that is strictly closer to the branch or sector containing one of the two vertices:

1. **Case 2 orientation (`fig3Tree_case2_subclaim_counterexample` in `Fig3Tree.lean`)**: Knowing only $d(w_i, x) \ne d(w_i, y)$ is sufficient when $d(w_i, x) < d(w_i, y)$, whereas when $d(w_i, y) < d(w_i, x)$ a singleton part in $A_{i1} \cup A_{i2}$ along the $w_i$–$x$ branch can lie midway between $x$ and $y$. Specifically, on the 43-vertex tree `fig3Tree` of Figure 3 (`main.tex:448-550`) at $k = 6 = \varsigma(T)$, taking exterior major vertices $w_1 = 0$ and $w_2 = 1$ (`1` and `2` in Figure 3's `1`-based labels), $x = 7$ (`8` in `1`-based labels) on the terminal branch from $0$ to leaf $8$ (leaf `9` in `1`-based labels), and $y = 26$ (`27` in `1`-based labels) on the terminal branch from $1$ to leaf $27$ (leaf `28` in `1`-based labels), vertex $0$ distinguishes $x$ and $y$ ($d(0, 7) = 4 \ne 2 = d(0, 26)$), yet the first singleton part $\{4\} \in A_{1,2}$ (`{5}` in `1`-based labels) satisfies $d(7, \{4\}) = 3 = d(26, \{4\})$ (`fig3Tree_case2_subclaim_counterexample`). Because $x$ and $y$ belong to terminal branches of distinct exterior major vertices $w_i \ne w_{i'}$, `notMem_treeBranch_of_isMajorVertex` and `dist_of_mem_treeBranch_of_notMem` imply that at least one of $d(w_i, x) < d(w_i, y)$ or $d(w_{i'}, y) < d(w_{i'}, x)$ always holds, so either $A_{i1} \cup A_{i2}$ or $A_{i'1} \cup A_{i'2}$ distinguishes $x$ and $y$ on all $k$ parts.
2. **Case 3 interior-branch vertices (`fig2Tree_case3_subclaim_counterexample` in `Fig3Tree.lean`)**: When $T$ contains an interior major vertex outside $\mathcal{M}(T)$ with a leaf or subtree attached away from all vertices of $\mathcal{M}(T)$, a vertex $y \in C$ on that subtree need not lie on the unique path between $w_i$ and any $w_j \in \mathcal{M}(T) \setminus \{w_i\}$. Specifically, on `fig2Tree` at $k = 2 = \varsigma(T)$, $\mathcal{M}(T) = \{2, 7\}$ (`{3, 8}` in `1`-based labels), interior major vertex $5$ (`6` in `1`-based labels) has attached leaf $6 \in C$ (`7` in `1`-based labels) with $|C| \ge 2$, and for $w_1 = 2$ and $x = 0 \in A_{1,1}^1$, leaf $6$ does not lie on the unique path between $7$ and $2$ (`fig2Tree_case3_subclaim_counterexample`). In `TreeUpperBound.lean`, Case 3 establishes $k$-separation on the unchanged partition $\Pi$ by using $A_{i1} \cup A_{i2}$ whenever $d(w_i, x) < d(w_i, y)$, and — when $d(w_i, y) \le d(w_i, x)$ — by choosing an exterior major vertex $w' \in \mathcal{M}(T) \setminus \{w_i\}$ inside the child sector of $w_i$ containing $y$ (or another exterior major vertex when $\mathrm{ter}(w_i) = 2$, via `exists_child_exteriorMajor_of_notMem_branches` and `exists_other_exteriorMajor_of_ter_eq_two`), which satisfies $d(w', y) < d(w', x)$ so all $k$ parts of $A_{w',1} \cup A_{w',2}$ distinguish $x$ and $y$.

## Source & Attribution

- **Title**: *On the $k$-partition dimension of graphs*
- **Author(s)**: Alejandro Estrada-Moreno
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1805.04966 (`arXiv:1805.04966v2`, `arXiv:1805.04966`); arXiv math.CO (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, proposition, theorem, corollary, complexity claim, and concrete figure benchmark in `main.tex` (`arXiv:1805.04966v2`) is formalized inside `namespace Papers.arxiv_1805_04966` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Zero megatheorems and zero open-conjecture or unproved preprint hypotheses are used.

Two source discrepancies encountered during formalization are documented with compiling counterexamples in `## Formalization Notes`:

1. **Figure 2 (`main.tex:405, 435`)**: For the 10-vertex tree $T$ of Figure 2 (`fig2Tree`), $\dim_2(T) = 4$ (`kMetricDim_fig2Tree_two`) and the caption's 5-part partition is a $2$-partition generator (`fig2CaptionPartition_isKPartitionGenerator`), whereas a 4-part $2$-partition generator exists, yielding $\mathrm{pd}_2(T) = 4 < 5 = \dim_2(T) + 1$ (`kPartitionDim_fig2Tree_two`, `not_isKPartitionBasis_fig2CaptionPartition`).
2. **Proof of Theorem 26 (`main.tex:612-613`)**: Both the theorem statement $\mathrm{pd}_k(T) \le k\kappa + \mathcal{I}_k(T) + 1$ (`kPartitionDim_tree_le_improved`) and the partition $\Pi$ constructed in `main.tex:587-607` hold unchanged, while two intermediate sub-claims in Cases 2 and 3 require selecting an exterior major vertex oriented toward the closer vertex (`fig3Tree_case2_subclaim_counterexample`, `fig2Tree_case3_subclaim_counterexample`).

## Canonical Carriers & Shared Foundations

All graph-theoretic statements are formulated on `SimpleGraph V` from `Mathlib`, reusing shared upstream definitions and theorems:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.IsTree`, `SimpleGraph.dist`, `SimpleGraph.edist`, `SimpleGraph.cliqueNum`, Cartesian product `G □ H` (`SimpleGraph.boxProd`), `completeGraph`, `SimpleGraph.deleteEdges`, `Setoid.IsPartition`, `Finset.orderIsoOfFin`, and `Nat.dist`.
- **`TauCeti`**: `pathGraph` (`TauCeti.Combinatorics.SimpleGraph.PathGraph`) and `cycleGraph` (`TauCeti.Combinatorics.SimpleGraph.CycleGraph`).
- **`PaperLib`**:
  - `SimpleGraph.metricDim`, `SimpleGraph.faultTolerantMetricDim`, `SimpleGraph.IsTwin`, and `twinSwapIso` (`PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric`), bridging `metricDim` and `faultTolerantMetricDim` to `kMetricDim G 1` and `kMetricDim G 2` via `kMetricDim_one_eq` and `kMetricDim_two_eq`.
  - `SimpleGraph.join` (`PaperLib.Combinatorics.StructuralDecomposition.Modular`) for constructing fan graphs `fanGraph`.
  - `AdjListGraph`, `adjListBfs`, `adjListBfs_dist_eq`, and `adjListBfs_steps_le` (`PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam`) for the verified $O(n^3)$ and $O(n)$ algorithms.
  - `IsTree.uniquePath`, `IsTree.sector`, `IsTree.IsChild`, `IsTree.treeParent`, and `IsTree.childrenFinset` (`PaperLib.Combinatorics.SimpleGraph.RootedTree`).
  - `wheelGraph` and `starGraph` (`PaperLib.Combinatorics.VertexSpan.Metric`).
  - Bounded-degree path/cycle structure characterizations (`PaperLib.Combinatorics.SimpleGraph.GraphBurning`, `PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1805_04966/Defs.lean` | Distinguishing sets $\mathcal{D}_G(x,y)$, $\mathfrak{d}(G)$, $\mathfrak{d}^*(G)$, $k$-metric and $k$-partition generators/bases/dimensions/dimensionality, Eq. (1), Section 2 remarks, Proposition 1, and Corollary 2. |
| `Papers/arxiv_1805_04966/DimensionalityBasic.lean` | Theorems 3, 5, and 6, Remark 4, Proposition 7, $O(n^3)$ all-pairs BFS computation of $\mathfrak{d}(G)$ and $\mathfrak{d}^*(G)$, exterior-major-vertex definitions ($\mathcal{M}(G)$, $l(w)$, $\varsigma(w)$, $\varsigma(G)$), and fan graphs $F_{1,n}$. |
| `Papers/arxiv_1805_04966/Dimensionality.lean` | Theorem 8 ($\mathfrak{d}(G) = n - 1 \iff$ path or odd cycle), Proposition 9 ($\mathfrak{d}(C_{2m}) = 2m - 2$), Proposition 10 ($\mathfrak{d}(G \square H) \ge 3$), and Theorem 11 ($\mathfrak{d}(G) \le n - \omega(G) + 1$). |
| `Papers/arxiv_1805_04966/ExteriorMajor.lean` | Figure 1 (`fig1Graph`), Theorem 12 ($\mathfrak{d}(G) \le \varsigma(G)$), Theorem 13 ($\mathfrak{d}(T) = \varsigma(T)$ for non-path trees), and verified $O(n)$ computation of $\varsigma(T)$ on finite trees. |
| `Papers/arxiv_1805_04966/PartitionBounds.lean` | Theorems 14, 15, 16, 17, 18, and 20, Proposition 19, Corollary 21, Propositions 22 and 23, and extremal examples $K_n$, $C_{2k+1}$, $W_{1,5}$, $K_n - e$, $P_n$, and $F_{1,4}$. |
| `Papers/arxiv_1805_04966/PathPartitions.lean` | Proposition 24 ($\mathrm{pd}_k(P_n) = k + 1$), $\mathrm{pd}_1(G) = 2 \iff G \cong P_n$, and sharpness comparisons on $P_n$, $C_n$, $K_n$, and $K_{1,n}$. |
| `Papers/arxiv_1805_04966/Fig2Tree.lean` | 10-vertex Figure 2 tree (`fig2Tree`), proving $\dim_2(T) = 4$ and $\mathrm{pd}_2(T) = 4 < 5$. |
| `Papers/arxiv_1805_04966/TreeBranches.lean` | Terminal-branch geometry (`treeBranch`) and midpoint separation on non-path trees. |
| `Papers/arxiv_1805_04966/TreeMetricDim.lean` | Theorem 25 ($\dim_k(T) = \sum_{w \in \mathcal{M}(T)} I_k(w)$), verified $O(n)$ algorithm for $\dim_k(T)$, and Eq. (2) ($\mathrm{pd}_k(T) \le \dim_k(T) + 1$). |
| `Papers/arxiv_1805_04966/TreeImprovedExcess.lean` | Maximum terminal degree $\tau(T)$, level partition $\mathcal{M}_1(T), \dots, \mathcal{M}_r(T)$, excess $\mathcal{I}_k(T)$, telescoping supremum identity, comparison with $\dim_k(T)$, and evaluations at $k = 1, 2, 3$. |
| `Papers/arxiv_1805_04966/TreePartitionParts.lean` | Terminal-branch partition pieces `partPiece`, set-distance separation lemmas, and the $k = 1$ tree bound $\mathrm{pd}_1(T) \le \kappa + \tau - 1$. |
| `Papers/arxiv_1805_04966/TreeUpperBound.lean` | Theorem 26 ($\mathrm{pd}_k(T) \le k\kappa + \mathcal{I}_k(T) + 1$) and Corollaries 27 and 28 ($k = 2, 3$). |
| `Papers/arxiv_1805_04966/Fig3Tree.lean` | 43-vertex Figure 3 tree (`fig3Tree`, $\mathcal{I}_6(T) = 12$, $\mathrm{pd}_6(T) \le 31 < 41 = \dim_6(T) + 1$) and Case 2 / Case 3 sub-claim counterexamples. |

## Paper-to-Lean Correspondence

In `main.tex:28-35`, all theorem-like environments (`remark`, `theorem`, `proposition`, `corollary`) share the single `remark` counter, yielding Proposition 1 through Corollary 28.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1805_04966` |
|:--- |:--- |
| Section 2 defs & Eq. (1) (`main.tex:82`) | `IsKMetricGenerator`, `kMetricDim`, `IsKMetricBasis`, `IsKMetricDimensional`, `setEDist`, `setDist`, `IsKPartitionGenerator`, `kPartitionDim`, `IsKPartitionBasis`, `IsKPartitionDimensional`, `isKPartitionGenerator_iff_same_part_of_le_two`, `isKPartitionGenerator_iff_part_cases` |
| Section 3 defs & twin remark (`main.tex:100-103`) | `distinguishingSet`, `minDistinguishingCard`, `maxDistinguishingCard`, `isTwin_iff_distinguishingSet_eq_pair` |
| Proposition 1 (`main.tex:105-107`) | `exists_mem_distinguishingSet_of_setEDist_ne` |
| Corollary 2 (`main.tex:113-115`) | `distinguishingSet_inter_nonempty_of_setEDist_ne`, `card_distinguishingParts_ge` |
| Theorem 3 (`main.tex:119-121`) & $O(n^3)$ $\mathfrak{d}(G)$ | `isKPartitionDimensional_iff_eq_minDistinguishingCard`, `isKPartitionDimensional_minDistinguishingCard`, `computableMinDistinguishingCard_eq`, `computableDistinguishingSteps_le` |
| Remark 4 (`main.tex:136-138`) | `minDistinguishingCard_bounds`, `minDistinguishingCard_eq_card_iff_iso_completeGraph_two` |
| Theorem 5 (`main.tex:142-144`) | `isKMetricDimensional_iff_eq_minDistinguishingCard` |
| Theorem 6 (`main.tex:148-150`) | `isKPartitionDimensional_iff_isKMetricDimensional` |
| Proposition 7 (`main.tex:154-156`) | `minDistinguishingCard_eq_two_iff_exists_isTwin` |
| Theorem 8 (`main.tex:158-160`) | `minDistinguishingCard_eq_card_sub_one_iff` |
| Proposition 9 (`main.tex:162-164`) | `minDistinguishingCard_cycleGraph_of_even` |
| Proposition 10 (`main.tex:173-175`) | `three_le_minDistinguishingCard_boxProd` |
| Theorem 11 (`main.tex:179-181`) | `minDistinguishingCard_le_card_sub_cliqueNum_add_one` |
| Exterior major defs & Figure 1 (`main.tex:203-265`) | `IsMajorVertex`, `IsTerminalOf`, `terminalVertices`, `terminalDegree`, `IsExteriorMajorVertex`, `exteriorMajorSet`, `minTerminalDist`, `localVarsigma`, `globalVarsigma`, `fig1Graph`, `exteriorMajorSet_fig1Graph`, `globalVarsigma_fig1Graph` |
| Theorem 12 (`main.tex:270-272`) | `minDistinguishingCard_le_globalVarsigma` |
| Theorem 13 (`main.tex:276-278`) & $O(n)$ $\varsigma(T)$ | `minDistinguishingCard_eq_globalVarsigma_of_isTree`, `computableTreeVarsigma_eq`, `computableTreeVarsigmaSteps_le` |
| Theorem 14 (`main.tex:285-287`) & $\mathrm{pd}_1(G) = 2$ | `two_le_kPartitionDim_one`, `le_kPartitionDim_of_le`, `kPartitionDim_mono`, `trivialInequality`, `kPartitionDim_one_eq_two_iff_iso_pathGraph` |
| Theorem 15 (`main.tex:291-293`) | `kPartitionDim_eq_self_iff` |
| Theorem 16 (`main.tex:303-305`) | `kPartitionDim_one_le_kMetricDim_one_add_one` |
| Theorem 17 (`main.tex:309-315`) & $k=1$ families | `kPartitionDim_le_kMetricDim_add_one`, `kPartitionDim_le_kMetricDim_of_eq`, `kPartitionDim_pathGraph_one`, `kPartitionDim_cycleGraph_one`, `kPartitionDim_completeGraph_one`, `kPartitionDim_starGraph_one` |
| Theorem 18 (`main.tex:322-324`) | `kMetricDim_le_card_sub_minDistinguishingCard_add` |
| Proposition 19 (`main.tex:329-333`) | `kPartitionDim_le_card_sub_minDistinguishingCard_add_one`, `eq_sub_one_or_eq_of_kPartitionDim_eq_card` |
| $O(n^3)$ $\mathfrak{d}^*(G)$ & Theorem 20 (`main.tex:337-340`) | `computableMaxDistinguishingCard_eq`, `kPartitionDim_eq_card_of_maxDistinguishingCard_le`, `kPartitionDim_eq_card_iff_maxDistinguishingCard_le_of_le_two` |
| Corollary 21 (`main.tex:347-349`) & examples | `kPartitionDim_eq_card_of_min_eq_max`, `kPartitionDim_completeGraph_two`, `kPartitionDim_cycleGraph_odd_sub_one`, `kPartitionDim_cycleGraph_odd`, `kPartitionDim_wheelGraph_five_three`, `kPartitionDim_wheelGraph_five_four`, `kPartitionDim_completeGraph_deleteEdge_two`, `kPartitionDim_pathGraph_sub_one`, `kPartitionDim_fanGraph_four_three` |
| Proposition 22 (`main.tex:355-357`) | `kPartitionDim_one_eq_card_iff` |
| Proposition 23 (`main.tex:359-362`) | `kPartitionDim_two_eq_card_iff` |
| Proposition 24 (`main.tex:373-376`) & $P_2$ | `kPartitionDim_pathGraph_eq_add_one`, `kPartitionDim_pathGraph_two_one` |
| Theorem 25 (`main.tex:395-397`), $O(n)$ $\dim_k(T)$, & Eq. (2) | `treeTermWeight`, `kMetricDim_tree`, `computableTreeKMetricDim_eq`, `computableTreeKMetricDimSteps_le`, `kMetricDim_tree_lt_card`, `kPartitionDim_tree_le_kMetricDim_add_one`, `kPartitionDim_tree_le_sum_add_one` |
| Figure 2 (`main.tex:405-437`) & $K_{1,n}$ | `fig2Tree`, `kMetricDim_fig2Tree_two`, `kPartitionDim_fig2Tree_two`, `not_isKPartitionBasis_fig2CaptionPartition`, `kMetricDim_starGraph_two`, `kPartitionDim_starGraph_two` |
| Excess $\mathcal{I}_k(T)$ & Figure 3 (`main.tex:448-550`) | `maxTerminalDegree`, `levelValues`, `levelPart`, `levelPartition`, `ncard_levelPart_eq_one_iff`, `levelMaxTerminal`, `treeImprovedExcess`, `treeImprovedExcess_eq_sum_sup`, `mul_card_add_treeImprovedExcess_le_sum_treeTermWeight`, `fig3Tree`, `treeImprovedExcess_fig3Tree_six`, `kMetricDim_fig3Tree_six`, `kPartitionDim_fig3Tree_six_le`, `kPartitionDim_fig3Tree_six_lt` |
| Theorem 26 (`main.tex:554-558`) | `kPartitionDim_tree_le_improved` |
| Corollaries 27 & 28 (`main.tex:621-631`) | `kPartitionDim_tree_two_le`, `kPartitionDim_tree_three_le` |

## Verification

From the repository root, build and verify this formalization with:

```bash
lake build --no-ansi -q Papers
lake exe runLinter --no-build Papers.arxiv_1805_04966.Fig3Tree
lake exe module-system Papers.arxiv_1805_04966.Fig3Tree
lake exe axioms --module Papers.arxiv_1805_04966.Fig3Tree
```
