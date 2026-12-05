# Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient

Lean 4 formalization of *Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient* (`arXiv:1810.01726`) by Surender Baswana, Shiv Kumar Gupta, and Ayush Tulsyan. All definitions, algorithms, correctness proofs, step-complexity bounds, and non-vacuity witnesses are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient*
- **Author(s)**: Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan
- **Copyright**: Copyright © 2018 Surender Baswana, Shiv Kumar Gupta, Ayush Tulsyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.01726 (`arXiv:1810.01726v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes every compiled definition, remark, lemma, and theorem of `arXiv:1810.01726` in `namespace Papers.arxiv_1810_01726`, built directly on canonical `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsTree.IsAncestor`, and `SimpleGraph.IsDFSTreeAt` carriers from `Mathlib` and `PaperLib.Combinatorics.SimpleGraph.{RootedTree,DFSTree}`.

Every algorithm in the paper — binary search, fractional cascading, ancestor-array construction, `ReducedAL`, `Reroot`, fault-split shallow tree updating, mixed batch-update DFS, and two-copy overlapped periodic rebuilding — is modeled as an explicit step-counted function paired with proofs of both structural graph correctness and worst-case step complexity. For the fully dynamic bound in Section 6 (Theorem 3), the algebraic simplification in the proof requires a density condition to drop the additive $O(n \log^2 n)$ term; we prove the counterexample under standard Lean axioms and formalize both the sharp unconditional bound and the exact $O(\sqrt{mn \log n})$ regime (see [Formalization Notes](#formalization-notes)).

## Formalized Results

| Source item (`arXiv:1810.01726`) | Lean declaration(s) in `Papers.arxiv_1810_01726` | Summary |
| :--- | :--- | :--- |
| Section 2.1, Super-root augmentation | `augmentGraph`, `augmentGraph_connected`, `augmentGraph_dfs_component_eq_reachable`, `augmentGraph_dfs_component_isDFSTreeAt` | Adjoins dummy super-root `none` connected to all vertices; child subtrees of a DFS tree rooted at `none` are DFS trees of each connected component. |
| Section 2.2, Heavy-Light Decomposition | `HeavyLightDecomp`, `exists_heavyLightDecomp`, `HeavyLightDecomp.shallowTree_dist_le_log` | Partition of rooted tree into solid paths and dashed edges with $\le \lfloor \log_2 n \rfloor$ dashed edges on any root-to-leaf path. |
| **Lemma 1** (Section 2.3), Fractional Cascading | `FractionalCascading`, `buildFC`, `queryFCLower`, `queryFCUpper`, `fractional_cascading_lemma` | Total augmented entries $\le 2m$, space $\le 6m + n$, build time $\le 13m + n$, and predecessor/successor range queries across $k+1$ arrays in $\le \lfloor \log_2(2m) \rfloor + 3k + 2$ steps. |
| **Definition 1** (Section 3) & heavy-first `dfn` | `HeavyLightDecomp.shallowTree`, `HeavyLightDecomp.shallowTree_isTree`, `HeavyLightDecomp.dfnVal`, `HeavyLightDecomp.dfn_subtree_iff`, `HeavyLightDecomp.dfn_solidPath_iff` | Shallow tree $S$ collapsing solid paths into super-vertices of depth $\le \lfloor \log_2 n \rfloor$, with consecutive heavy-first `dfn` intervals for subtrees and solid paths. |
| **Lemma 2** (Section 3) | `shallow_anc_des_lemma` | Every $G$-edge incident to $v \in \mu$ goes to a vertex in an ancestor or descendant node of $\mu$ in $S$. |
| **Remark 1** (Section 4.1.1), Untraversed segment | `untraversed_part_moving_down`, `untraversed_part_moving_up` | Moving down leaves the untraversed prefix as an ancestor path; moving up leaves the untraversed suffix inside the contiguous descendant `dfn` interval. |
| **Definition 2** & **Theorem 1** (Section 4.1.1) | `ancestorDfnArray`, `buildAncestorArrays`, `queryDSolid`, `queryDGeneral`, `theorem_D`, `buildCascadedD_bounds` | `D(u)` stores `G`-adjacent `T`-ancestors sorted by `dfn` and root distance, occupies exactly $m$ words, builds in $n + 2m$ steps, and answers $Q(u, (p_s, p_e))$ in $O(\log n)$ steps. |
| Sections 4.1–4.3, `ReducedAL` & `Reroot` correctness | `computeReducedAL`, `rerootExec`, `rerootTree`, `rerootExec_isDFSTreeAt` | Explicit step-counted `ReducedAL` and `Reroot` (Algorithm 1) producing a valid DFS tree rooted at any target vertex. |
| **Lemma 3** (Section 4.2) | `rerootFullTree`, `lemma_reroot` | Without fractional cascading, `D` occupies $m$ words, builds in $n + 2m$ steps, and reroots $T$ at any $r'$ in $\le 3 n (\lfloor \log_2 n \rfloor + 2)^3$ steps. |
| **Lemma 4** (Section 4.2.1) | `ShallowPathDecomp`, `lemma_reroot2` | With fractional cascading on any height-$d$ shallow path decomposition, $(D, \mathrm{fc})$ uses $\le 7m + n$ words, builds in $\le 15m + 2n$ steps, and reroots in $\le 10 n d (\lfloor \log_2 n \rfloor + 2)$ steps. |
| **Theorem 2** (Section 5) | `FaultSet`, `splitShallowDecomp`, `faultTolerantDFSTree`, `faultTolerantDFSForest`, `theorem_k_fault` | Preprocesses $(G, T)$ in $\le 15m + 2n$ steps and $\le 7m + n$ words; under any $k$ vertex/edge faults with max path fault count $k' \le k$, reports a DFS tree of connected $G \setminus F$ in $\le 14 n (k' + \lfloor \log_2 n \rfloor + 1)(\lfloor \log_2 n \rfloor + 2)$ steps and a super-root DFS forest of arbitrary $G \setminus F$ in $\le 16 n (k' + \lfloor \log_2 n \rfloor + 1)(\lfloor \log_2 n \rfloor + 2) + 1$ steps. |
| Section 6, Mixed batch-update DFS | `DynGraph`, `GraphUpdate`, `applyUpdates`, `staticDFS`, `buildDynamicBase`, `batchUpdateDFS`, `batchUpdateDFS_spec` | Handles mixed batches $U$ of vertex/edge insertions and deletions (`|U| ≤ 2(N + 1)`) in $\le 12 (N + 1) (\lfloor \log_2(N + 1) \rfloor + 2)^2 + 16 |U| (N + 1) (\lfloor \log_2(N + 1) \rfloor + 2)$ steps. |
| **Lemma 5** (Section 6; Lemma 6.1 in Baswana et al. 2016) | `BatchDataStructure`, `OverlappedState`, `overlappedStep`, `overlappedRun`, `lemma_overlapped_periodic_rebuilding` | Two-copy overlapped periodic rebuilding converting an $(f, g, h)$ batch structure (`g ≥ 1`, `f / g ≤ n`) into an online algorithm with worst-case update time $\le 4 \lfloor \sqrt{fg} \rfloor + h + 2$. |
| **Theorem 3** (Section 6; see Formalization Notes) | `dynamic_substitution_counterexample`, `dynamicDFSRun`, `theorem_dynamic_dfs_overlapped`, `theorem_dynamic_dfs_unconditional`, `theorem_dynamic_dfs_dense` | Counterexample to the uniform simplification in Section 6; sharp unconditional $O(\min(M + N, \sqrt{(M + N) N \log N} + N \log^2 N))$ worst-case update bound; exact $O(\sqrt{M' N \log N})$ bound whenever $M' \ge (N + 1)(\log_2(N + 1) + 2)^3$ or $N - 1 \le M' \le (N + 1)(\log_2(N + 1) + 2)$ ($N \ge 2$). |

## Module Structure

- `Papers/arxiv_1810_01726.lean`: top-level public umbrella re-exporting all submodules.
- `Papers/arxiv_1810_01726/BinarySearch.lean`: step-counted binary lower/upper bound search on sorted arrays.
- `Papers/arxiv_1810_01726/FractionalCascading.lean`: fractional cascading construction, storage/time bounds, and range queries (Lemma 1).
- `Papers/arxiv_1810_01726/ShallowTree.lean`: super-root augmentation, parent-map trees, heavy-light decomposition, shallow tree `S` (Definition 1), and Lemma 2.
- `Papers/arxiv_1810_01726/HeavyFirstDfn.lean`: heavy-first `dfn` bijection, subtree and solid-path intervals, and lowest common ancestors.
- `Papers/arxiv_1810_01726/AncestorQuery.lean`: untraversed-part remark (Remark 1), `D(u)` (Definition 2), Theorem 1, and fractionally cascaded batch descendant queries.
- `Papers/arxiv_1810_01726/ShallowDecomp.lean`: unified shallow path decomposition interface for full and fault-split trees.
- `Papers/arxiv_1810_01726/ReducedAL.lean`: `ReducedAL` (Processing Ancestors and Processing Descendants) and chain-attachment state transitions.
- `Papers/arxiv_1810_01726/RerootDefs.lean`: `rerootGo`, `rerootExec`, `rerootTree`, step budget potential, and structural invariant `RerootInv`.
- `Papers/arxiv_1810_01726/Reroot.lean`: proof of DFS tree correctness (`rerootExec_isDFSTreeAt`) and step-budget invariant (`rerootExec_log_spec`).
- `Papers/arxiv_1810_01726/RerootAnalysis.lean`: amortized step bounds with and without fractional cascading (Lemma 3 and Lemma 4).
- `Papers/arxiv_1810_01726/FaultTolerant.lean`: fault-split shallow path decomposition and Theorem 2 (both connected tree and disconnected forest).
- `Papers/arxiv_1810_01726/BatchDynamicDFS.lean`: dynamic graphs, static linear-time super-root DFS, and mixed batch-update DFS.
- `Papers/arxiv_1810_01726/DynamicDFS.lean`: overlapped periodic rebuilding (Lemma 5), Section 6 counterexample, and repaired Theorem 3.
- `Papers/arxiv_1810_01726/Witnesses.lean`: concrete non-degenerate joint-hypothesis witnesses on a cyclic 6-vertex graph and a mixed online update sequence.

## Upstream Dependencies

This formalization builds directly on `Mathlib` and the following `PaperLib` modules:
- `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.IsTree.IsAncestor`, `IsChild`, `uniquePath`, `treeParent`, `vertexLength`).
- `PaperLib.Combinatorics.SimpleGraph.DFSTree` (`SimpleGraph.IsDFSTreeAt`, `isDFSTreeAt_iff_no_cross_edges`, `isDFSTreeAt_subsingleton`).

## Formalization Notes

### Algebraic substitution in Section 6 (Theorem 3, `arXiv:1810.01726`)

In Section 6 of `arXiv:1810.01726`, after recalling Lemma 5 (Lemma 6.1 of Baswana et al., 2016) with worst-case update time $O(\sqrt{fg} + h)$, the text substitutes $f = m$, $g = n \log n$, and $h = n \log^2 n$ and simplifies $O(\sqrt{fg} + h)$ to $O(\sqrt{mn \log n})$ in Theorem 3.

This simplification does not hold uniformly across all connected undirected graphs with $n \ge 2$ vertices and $n - 1 \le m \le n(n - 1)/2$ edges: when $m = n$, the additive term $h = n \log_2^2 n$ exceeds $\sqrt{mn \log_2 n} = n \sqrt{\log_2 n}$ by a factor of $(\log_2 n)^{3/2} \to \infty$ as $n \to \infty$.

- **Disproof under standard Lean axioms:** `Papers.arxiv_1810_01726.dynamic_substitution_counterexample` proves that no constant $C \in \mathbb{R}$ satisfies
  $$\sqrt{m n \log_2 n} + n (\log_2 n)^2 \le C \sqrt{m n \log_2 n}$$
  for all $n, m \in \mathbb{N}$ with $2 \le n$ and $n - 1 \le m \le n(n - 1)/2$ (evaluated at $m = n = 2^k$ for $k > \max(\max(C, 0)^2, 4)$).
- **Sharp unconditional repair:** `Papers.arxiv_1810_01726.theorem_dynamic_dfs_overlapped` establishes the exact overlapped-rebuilding bound $O(\sqrt{(M + N) N \log N} + N \log^2 N)$ unconditionally, and `Papers.arxiv_1810_01726.theorem_dynamic_dfs_unconditional` combines it with linear-time static DFS to achieve $O(\min(M + N, \sqrt{(M + N) N \log N} + N \log^2 N))$ worst-case time per update with $O(M + N)$ space and preprocessing.
- **Exact $O(\sqrt{m n \log n})$ regime:** `Papers.arxiv_1810_01726.theorem_dynamic_dfs_dense` recovers the stated $O(\sqrt{M' N \log N})$ worst-case update bound whenever either $M' \ge (N + 1)(\lfloor \log_2(N + 1) \rfloor + 2)^3$ (where $n \log^2 n \le \sqrt{m n \log n}$) or $N \ge 2$ and $N - 1 \le M' \le (N + 1)(\lfloor \log_2(N + 1) \rfloor + 2)$ (where linear-time static DFS already runs in $O(\sqrt{m n \log n})$), leaving only the intermediate sparsity band $n \log n \ll m \ll n \log^3 n$ where the additive $O(n \log^2 n)$ term dominates.
- **Joint non-vacuity:** `Papers.arxiv_1810_01726.witness_dynamic_dfs` instantiates the dynamic driver and `theorem_dynamic_dfs_dense` on a concrete 6-vertex cyclic dynamic graph with a 4-operation mixed insertion/deletion sequence.
