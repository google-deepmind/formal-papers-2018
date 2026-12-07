# Benchmarking Treewidth as a Practical Component of Tensor-Network--Based Quantum Simulation (`arXiv:1807.04599`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations of Eugene F. Dumitrescu, Allison L. Fisher, Timothy D. Goodrich, Travis S. Humble, Blair D. Sullivan, and Andrew L. Wright, *Benchmarking treewidth as a practical component of tensor-network--based quantum simulation* (`arXiv:1807.04599`, DOI `10.1371/journal.pone.0207827`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Benchmarking treewidth as a practical component of tensor-network--based quantum simulation*
- **Author(s)**: Eugene F. Dumitrescu, Allison L. Fisher, Timothy D. Goodrich, Travis S. Humble, Blair D. Sullivan, Andrew L. Wright
- **Copyright**: Copyright © 2018 Eugene F. Dumitrescu, Allison L. Fisher, Timothy D. Goodrich, Travis S. Humble, Blair D. Sullivan, Andrew L. Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.04599 (`arXiv:1807.04599v1`); DOI: https://doi.org/10.1371/journal.pone.0207827
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers every mathematical definition, theorem, and structural claim in the paper's compiled LaTeX source (`main.tex`, `arXiv:1807.04599`):

- **Section *Background* (`main.tex:360-406`)**: graph notation (`r`-regularity, neighborhoods, line graphs `L(G)`), operational step-by-step edge contraction sequences and contraction complexity `cc(G)`, tree decompositions and treewidth `tw(G)`, elimination orderings and iterated fill-in graphs `G_π`, Bodlaender's elimination-ordering characterization of treewidth, the Markov–Shi theorem `cc(G) = tw(L(G))`, and the bidirectional conversions between contraction sequences and tree decompositions of `L(G)`.
- **Structural invariance and algebraic contraction semantics (`main.tex:365-366, 462, 543`)**: graph-isomorphism invariance of contraction complexity, subgraph monotonicity, exact contraction complexities on trees, regular graphs, `P₃`, `K₂`, `K₃`, `C₄`, `K₄`, and `K₅`, and an explicit bridge to `Cslib.Circuits.Frontier.TensorNetwork` verifying that sequential contraction along `σ` tracks intermediate tensor ranks by `mergedDegree G σ i` and reproduces the exact global tensor contraction `N.contraction`.
- **Empirical and software sections (`main.tex:417-673`)**: the paper's remaining sections describe the MERA and QAOA dataset generators, the Docker/Python `ConSequences` benchmarking suite, and empirical runtime experiments comparing `netcon`, `freetdi`, `meiji-e`, `QuickBB`, `qTorch`, and `LIQUi|>`; those sections contain experimental software evaluations rather than additional formal theorems and are outside the scope of theorem proving.

## Module Architecture

- `Papers/arxiv_1807_04599.lean` — root re-export module for `Papers.arxiv_1807_04599`.
- `Papers/arxiv_1807_04599/Defs.lean` — recalls `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`, and `SimpleGraph.lineGraph`; proves the path-closure characterization of tree decompositions (`isTreeDecomposition_iff_pathClosure`); defines iterated fill-in graphs (`elimStep`, `fillInStage`, `fillInGraph`, `higherNeighbors`, `elimWidth`, `minElimWidth`) and step-by-step edge contraction (`ContractionState`, `contractEdgeStep`, `contractionStateAfter`, `mergedVertex`, `mergedIncidentEdges`, `mergedDegree`, `contractionSeqComplexity`, `contractionComplexity`).
- `Papers/arxiv_1807_04599/Elimination.lean` — proves the Rose–Tarjan–Lueker fill-in walk characterization (`fillInStage_adj_iff_exists_walk`, `fillInGraph_adj_iff_exists_walk`), perfect elimination and chordality of `fillInGraph`, clique-number equality `cliqueNum_fillInGraph_sub_one_eq_elimWidth`, Bodlaender's characterization (`hasTreewidthLe_iff_hasElimWidthLe`, `treewidth_eq_minElimWidth`), and the minimum-degree lower bound `minDegree_le_treewidth`.
- `Papers/arxiv_1807_04599/MarkovShi.lean` — proves operational state invariants (`contractionStateAfter_remaining`, `contractionStateAfter_cluster`), the exact step-by-step bijection between open incident edges of each merged vertex and higher-numbered fill-in neighbors in `L(G)` (`mergedDegree_eq_card_higherNeighbors`, `contractionSeqComplexity_eq_elimWidth`), the Markov–Shi theorem (`contractionComplexity_eq_treewidth_lineGraph`), constructive conversions (`hasTreewidthLe_lineGraph_of_contractionSequence`, `exists_contractionSequence_of_treeDecomposition`), isomorphism invariance (`Iso.contractionComplexity_eq`), subgraph monotonicity (`contractionComplexity_mono`), and sequential contraction soundness over `Cslib.Circuits.Frontier.TensorNetwork` (`componentTensor_zero_singleton`, `componentTensor_mergedVertex_congr`, `componentTensor_step_disjoint`, `componentTensor_step_loop`, `prod_componentTensor_eq_contraction`, `componentTensor_final_cluster_eq_contraction`).
- `Papers/arxiv_1807_04599/Examples.lean` — proves exact contraction complexities for trees (`IsTree.contractionComplexity_eq`), regular-graph line-graph regularity and lower bounds (`IsRegularOfDegree.lineGraph_isRegularOfDegree`, `IsRegularOfDegree.two_mul_sub_one_le_contractionComplexity`), benchmark graphs (`contractionComplexity_bot`, `contractionComplexity_completeGraph_two`, `contractionComplexity_pathGraph_three`, `contractionComplexity_completeGraph_three`, `contractionComplexity_cycleGraph_four`, `contractionComplexity_completeGraph_four`, `contractionComplexity_completeGraph_five`), formalization-note separation witnesses (`simpleContractDegree_completeGraph_three_lt`, `simpleContractDegree_completeGraph_four_lt`, `exists_cutSeqComplexity_lt_treewidth_lineGraph_completeGraph_five`), and a non-degenerate `K₄` Boolean tensor-network witness (`nonvacuity_k4_tensorNetwork`).

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph.lineGraph` (`Mathlib.Combinatorics.SimpleGraph.LineGraph`), `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.Iso`.
- **`PaperLib`**: `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.IsTreeDecompositionOfWidthLe`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth`, `SimpleGraph.treewidth_le_iff_exists_isChordal_supergraph`, `SimpleGraph.IsChordal.treewidth_eq_cliqueNum_sub_one`, `SimpleGraph.IsMinor.treewidth_le`, `SimpleGraph.treewidth_cycleGraph_four` (`PaperLib.Combinatorics.GraphMinor.Treewidth`); `SimpleGraph.IsChordal`, `SimpleGraph.IsPerfectElimination`, `SimpleGraph.IsChordal.exists_isPerfectElimination` (`PaperLib.Combinatorics.SimpleGraph.Chordal.{Defs,Elimination}`); `SimpleGraph.IsTree.treewidth_lineGraph` (`PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree`).
- **`CslibFrontier`**: `Cslib.Circuits.Frontier.TensorNetwork` and `TensorNetwork.contraction` (`CslibFrontier.Computability.Circuit.Frontier.TensorNetwork`).

## Statement Mapping (`main.tex` ↔ Lean 4)

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_1807_04599` |
| :--- | :--- |
| Graph notation & `r`-regularity (`main.tex:362-363`) | `SimpleGraph.IsRegularOfDegree`, `IsRegularOfDegree.lineGraph_isRegularOfDegree`, `IsRegularOfDegree.two_mul_sub_one_le_contractionComplexity` |
| Edge contraction & tensor network (`main.tex:365-366`) | `ContractionState`, `contractEdgeStep`, `contractionStateAfter`, `mergedVertex`, `mergedIncidentEdges`, `mergedDegree`, `MatchesSimpleGraph`, `componentTensor`, `componentTensor_step_disjoint`, `componentTensor_step_loop`, `prod_componentTensor_eq_contraction` |
| Definition: Contraction Complexity `cc` (`main.tex:373-376`) | `contractionSeqComplexity`, `HasContractionComplexityLe`, `contractionComplexity` |
| Definition: Treewidth `tw` (`main.tex:380-389`) | `IsTreeDecomposition`, `isTreeDecomposition_iff_pathClosure`, `treeDecompositionWidth`, `IsTreeDecompositionOfWidthLe`, `HasTreewidthLe`, `treewidth` |
| Definition: Line graph `L(G)` (`main.tex:391-392`) | `lineGraph` (`SimpleGraph.lineGraph`) |
| Theorem (Markov and Shi 2008): `cc(G) = tw(L(G))` (`main.tex:395-397`) | `contractionComplexity_eq_treewidth_lineGraph`, `hasContractionComplexityLe_iff_hasTreewidthLe` |
| Elimination ordering & fill-in graph `G_π` (`main.tex:399-402`) | `elimStep`, `fillInStage`, `fillInGraph`, `higherNeighbors`, `elimWidth`, `minElimWidth`, `fillInGraph_adj_iff_exists_walk`, `isChordal_fillInGraph` |
| Elimination characterization of treewidth (`main.tex:403`) | `hasTreewidthLe_iff_hasElimWidthLe`, `treewidth_le_iff_exists_elimWidth_le`, `treewidth_eq_minElimWidth` |
| Step-by-step correspondence & bidirectional conversion (`main.tex:403-406`) | `mergedDegree_eq_card_higherNeighbors`, `contractionSeqComplexity_eq_elimWidth`, `hasTreewidthLe_lineGraph_of_contractionSequence`, `exists_contractionSequence_of_treeDecomposition` |
| Isomorphism invariance (`main.tex:543`) | `Iso.contractionComplexity_eq` |

## Formalization Notes

Three expositional conventions in `main.tex` (`arXiv:1807.04599`) must be disambiguated when formalizing the Markov–Shi theorem `cc(G) = tw(L(G))` (`main.tex:395-397`):

1. **Multigraph edge-index contraction vs. simple-graph neighborhood contraction (`main.tex:366, 374, 395-397`)**:
   In the informal background, `main.tex:366` illustrates contracting an edge `{u, v}` by replacing `u, v` with a vertex of simple-graph neighborhood `(N(u) ∪ N(v)) \ {u, v}`, which collapses parallel edges into a single edge. In a tensor network, however, contracting the index `e = {u, v}` merges the tensors `u` and `v` while retaining all remaining open indices incident to `u` or `v` (including parallel edges and any remaining edges between vertices already in the same merged cluster), so the merged tensor's open-index set updates via `(I(A) ∪ I(B)) \ {e}` (`openIncidentEdges_union_sdiff`, `mergedIncidentEdges_eq_union_sdiff`). Under this tensor-index (multigraph) contraction semantics, `contractionComplexity_eq_treewidth_lineGraph` holds unconditionally for every finite simple graph `G`. By contrast, collapsing parallel edges via literal simple-graph neighborhood contraction strictly undercounts `tw(L(G))` already on `K₃` and `K₄`, as verified by the compiling witness theorems `Papers.arxiv_1807_04599.simpleContractDegree_completeGraph_three_lt` (simple merged degree `1 < 2 = tw(L(K₃))`) and `Papers.arxiv_1807_04599.simpleContractDegree_completeGraph_four_lt` (simple merged degree `2 < 4 = tw(L(K₄))`).

2. **Retaining vs. automatically discarding self-loops (`main.tex:374, 395-397, 462`)**:
   `main.tex:462` notes that some contraction-sequence formats automatically discard self-loops formed during contraction, whereas the Markov–Shi identity `cc(G) = tw(L(G))` counts every remaining uncontracted edge incident to the merged cluster (including edges whose two endpoints already lie in the same cluster, which still contribute open indices until contracted via a self-loop trace `componentTensor_step_loop`). Even when parallel edges between distinct clusters are preserved, discarding self-loops (`cutSeqComplexity`) strictly undercounts `tw(L(G))` starting at `K₅`: the compiling witness theorem `Papers.arxiv_1807_04599.exists_cutSeqComplexity_lt_treewidth_lineGraph_completeGraph_five` constructs an explicit ordering of `E(K₅)` with cut-only complexity at most `6`, whereas `contractionComplexity_completeGraph_five` proves `tw(L(K₅)) = 7`.

3. **Iterated fill-in update (`main.tex:401-402`)**:
   The informal description of the fill-in graph `G_π` ("iterating over `v_i` from `i = 1` to `n` and adding edges to make the neighbors of `v_i` in `G[v_i, ..., v_n]` a clique") follows the standard imperative elimination convention (Bodlaender 1998) in which each step updates the current graph in place so fill-in edges added at earlier steps `j < i` participate when eliminating `v_i`. This is formalized directly by `fillInStage` and `fillInGraph`, yielding `isChordal_fillInGraph` and `treewidth_eq_minElimWidth`.
