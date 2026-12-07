# Counting Trees in a Graph (`arXiv:1803.03749v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anton Petrunin's expository and research note *Counting trees in a graph* (*Сколько деревьев в графе*, `arXiv:1803.03749v1`, *Kvant*, 2018, no. 9, pp. 9--13).

## Source & Attribution

- **Title**: *Counting trees in a graph* (*Сколько деревьев в графе*)
- **Author(s)**: Anton Petrunin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.03749 (`arXiv:1803.03749v1`); DOI: https://doi.org/10.4213/kvant20180902; *Kvant*, 2018, no. 9, 9--13
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, worked benchmark, exercise, proposition, and theorem across Sections 1--7 of `trees.tex` (`arXiv:1803.03749v1`) is formalized in Lean 4 inside `namespace Papers.arxiv_1803_03749` on canonical multigraph, simple graph, matrix, polynomial, and electrical-network types under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

## Module Structure

- `Papers/arxiv_1803_03749/SpanningTrees.lean` (Sections 1--2):
  - Multigraph isomorphism invariance (`Iso.spanningTreeCount_eq`), disconnected vanishing, and unit count on trees (`spanningTreeCount_eq_one_of_isTree`).
  - Petrunin's 4-vertex, 6-edge airline multigraph (`airlineGraph`), its vertex degrees `(1, 4, 4, 3)` counting loops twice (`airlineGraph_degree`), and its five spanning trees (`airlineGraph_spanningTreeCount`).
  - Cycle deletion criterion (`connected_deleteEdges_singleton_iff_exists_isCycle`), Exercise 1 on leaves in finite trees (`exists_vertex_degree_eq_one_of_isTree`), Exercise 2 on edge count (`ncard_edgeSet_add_one_eq_ncard_vertexSet_of_isTree`), first Betti number invariance (`ncard_sdiff_spanningTree_eq_cyclomaticNumber`), and Exercise 3 on bridge splitting (`spanningTreeCount_eq_mul_of_isBridge`).
  - Deletion--contraction identity `(*)` (`spanningTreeCount_deletion_contraction`), loop and leaf deletion invariance (`spanningTreeCount_delete_loop`, `spanningTreeCount_delete_leaf`), and the double-pendant reduction (`spanningTreeCount_attachDoublePendant`).
- `Papers/arxiv_1803_03749/Fans.lean` (Section 3, Part 1):
  - Fan multigraphs $\Theta_n$ (`fanGraph`) and varied fans $\Theta'_n$ (`fanDoubleGraph`), coupled deletion--contraction recurrences $a_{n+1} = a'_n + a_n$ and $a'_{n+1} = a_{n+1} + a'_n$.
  - Closed-form evaluation $a_n = F_{2n}$ (`spanningTreeCount_fanGraph_eq_fib`), three-term recurrence $a_{n+2} + a_n = 3 a_{n+1}$ (`spanningTreeCount_fanGraph_three_term`), and the real Binet formula (`spanningTreeCount_fanGraph_binet`).
  - Exercise 1 on zigzag graphs $\Delta_n$ (`zigzagGraph`), proving $\tau(\Delta_n) = \tau(\Theta_n) = F_{2n}$ (`spanningTreeCount_zigzagGraph_eq_fanGraph`, `spanningTreeCount_zigzagGraph_eq_fib`).
- `Papers/arxiv_1803_03749/LaddersWheels.lean` (Section 3, Part 2):
  - Ladder graphs $\Lambda_n, \Lambda'_n, \Lambda''_n$ (`ladderGraph`, `ladderCapGraph`, `ladderDoubleTopGraph`), Exercise 2 recurrence $b_{n+2} + b_n = 4 b_{n+1}$ (`spanningTreeCount_ladderGraph_three_term`), and initial values `1, 4, 15, 56, 209, 780, 2911` (`spanningTreeCount_ladderGraph_initial_values`).
  - Wheel graphs $\Phi_n$ (`wheelGraph`), Petrunin's difference-sum relation $c_{n+1} - a_{n+1} = c_n + a_n$ (`spanningTreeCount_wheelGraph_sub_fanGraph`), Advanced Exercise four-term recurrence $c_{n+3} = 4 c_{n+2} - 4 c_{n+1} + c_n$ (`spanningTreeCount_wheelGraph_four_term`), and closed forms in terms of Lucas and Fibonacci numbers $c_n = L_{2n} - 2 = F_{2n+1} + F_{2n-1} - 2$ (`spanningTreeCount_wheelGraph_eq_lucas`, `spanningTreeCount_wheelGraph_eq_fib`).
- `Papers/arxiv_1803_03749/KirchhoffMatrix.lean` (Section 4):
  - Adjacency matrix $A_\Gamma$ (`multigraphAdjMatrix`), Kirchhoff Laplacian $A'$ (`kirchhoffLaplacian`), Kirchhoff minor $K_\Gamma$ (`kirchhoffMinor`), and explicit evaluation `det K = 5` on `airlineGraph` (`det_kirchhoffMinor_airlineGraph`).
  - Unique zero-sum extension (`existsUnique_zeroSum_extension`), canonical multigraph reconstruction (`reconstructGraph`), Petrunin's four characterizing properties and Property (5) uniqueness (`isKirchhoffTreeCount_unique`), and Kirchhoff's Matrix--Tree Theorem `(**)` (`spanningTreeCount_eq_det_kirchhoffMinor`).
- `Papers/arxiv_1803_03749/Determinants.lean` (Section 5):
  - Petrunin's three determinant axioms (`IsDeterminantFunction`), row-swap sign reversal (`det_swap_of_isDeterminantFunction`), uniqueness over fields (`isDeterminantFunction_unique`), row-0 cofactor identity (`det_eq_det_sub_single_add_det_submatrix`), explicit $3 \times 3$ formula (`det_fin_three_formula`), closed-form determinant $(c + 1 - m)(c + 1)^{m - 1}$ of $(c + 1) I_m - J_m$ (`det_laplacianMinorModel`), and the $4 \times 4$ benchmark `5 ^ 3` (`det_benchmark_four_by_four`).
- `Papers/arxiv_1803_03749/CayleyAndBipartite.lean` (Section 6 & Section 7 Prüfer-code remark):
  - Complete multigraph $\Pi_n$ (`completeMultigraph`), Cayley's formula $\tau(\Pi_n) = n^{n-2}$ (`spanningTreeCount_completeMultigraph`), and connection to labeled simple trees and Prüfer codes (`spanningTreeCount_completeMultigraph_of_pruferCode`).
  - Complete bipartite multigraph $\Pi_{m,n}$ (`completeBipartiteMultigraph`), Section 6 Exercise $\tau(\Pi_{m,n}) = m^{n-1} n^{m-1}$ (`spanningTreeCount_completeBipartiteMultigraph`), and the $\Pi_{4,3}$ benchmark `432` (`spanningTreeCount_completeBipartiteMultigraph_four_three`).
- `Papers/arxiv_1803_03749/ElectricalCurrent.lean` (Section 7, Part 1):
  - Three-way spanning-tree partition $\tau(\Gamma) = \tau_+ + \tau_- + \tau_0$ (`spanningTreeCount_eq_pos_add_neg_add_zero`), Petrunin's current formula $I_\rho = \frac{\tau_+ - \tau_-}{\tau(\Gamma)} I$ (`treeCurrent`), bijection with $(a, b)$-separating spanning 2-forests, direct verification of Kirchhoff's current and voltage laws (`kirchhoff_current_law`, `kirchhoff_voltage_law_walk`), and agreement with unit-resistor Ohm currents (`totalTreeCurrent_eq_ohmCurrent`).
- `Papers/arxiv_1803_03749/ChromaticPolynomial.lean` (Section 7, Part 2):
  - Multigraph proper $k$-colorings (`ProperColoring`, `coloringCount`), deletion--minus--contraction formula $\chi(\Gamma, k) = \chi(\Gamma \setminus \rho, k) - \chi(\Gamma / \rho, k)$ (`coloringCount_eq_deleteEdges_sub_contractEdges`), Section 7 Exercise on existence and uniqueness of the integer chromatic polynomial (`existsUnique_chromaticPolynomial`, `multigraphChromaticPolynomial`), and agreement with `SimpleGraph.chromaticPolynomial` on loopless multigraphs (`multigraphChromaticPolynomial_eq_toSimpleGraph`).

## Building

```bash
lake build Papers_arxiv_1803_03749
```
