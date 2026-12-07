# Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments (`arXiv:1804.07143`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory and integer linear programming (ILP) formulations in Markus Chimani, Ivo Hedtke, and Tilo Wiedera, *"Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments"* (`arXiv:1804.07143`, `main.tex`).

## Source & Attribution

- **Title**: *Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments*
- **Author(s)**: Markus Chimani, Ivo Hedtke, Tilo Wiedera
- **Copyright**: \Copyright{Markus Chimani, Ivo Hedtke, and Tilo Wiedera}
- **Source**: https://arxiv.org/abs/1804.07143 (`arXiv:1804.07143v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, planarity characterizations, ILP models, optional symmetry-breaking refinements, and unified Maximum Planar Subgraph (MPS) equivalence results in Sections 1–5 (`main.tex:253–847`) are formalized unconditionally under standard Lean axioms in `namespace Papers.arxiv_1804_07143`. Section 6 (*Experimental Evaluation*, `main.tex:848–1088`) and the per-section *Algorithm engineering and preliminary benchmarks* paragraphs report empirical C++/SCIP/CPLEX/Clasp solver benchmarks and are outside mathematical formalization scope. Three subtle formulation details in the compiled source text are documented with compiling counterexamples and repaired equivalences in [Formalization Notes](#formalization-notes) below.

## Module Architecture & 1:1 Source Mapping

All declarations live in `Papers/arxiv_1804_07143/*.lean` under `namespace Papers.arxiv_1804_07143`.

| Source Item (`main.tex`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| §1–§2.2 MPS objective, skewness, non-planar core, Euler edge bound (`main.tex:254–260, 341–352`) | `Defs.lean` | `IsBinary`, `subgraphOf`, `edgeSelectorOf`, `edgeWeightSum`, `subgraphWeight`, `maxPlanarSubgraphWeight`, `skewness`, `skewness_add_maxPlanarEdges`, `IsNonPlanarCore`, `euler_edge_bound` |
| §2.3 Kuratowski's Theorem (Theorem 1, `main.tex:356–358`) | `Defs.lean` | `kuratowski_theorem` (recalls `PaperLib`'s `SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar`) |
| §2.3 Kuratowski subdivision ILP (`main.tex:359–361`) | `Defs.lean` | `IsExactSubdivisionOf`, `IsKuratowskiSubdivision`, `KuratowskiILPFeasible`, `kuratowskiILP_iff_isTopologicallyPlanar`, `kuratowskiILP_maxWeight_eq` |
| §3 Facial Walks ILP `(1a)–(1l)` (`main.tex:382–438`) | `FacialWalks.lean` | `FacialWalksCore`, `FacialWalksAtLeastThreeFaces`, `FacialWalksFacesDesc`, `exists_planarRotation_of_connected_isTopologicallyPlanar`, `facialWalks_sound_of_connected`, `facialWalks_complete_of_connected`, `facialWalks_iff_connected_isTopologicallyPlanar` |
| §3 Degree-3 vertex reduction (`main.tex:439–456`) | `FacialWalksDeg3.lean` | `FacialWalksDeg3At`, `facialWalks_deg3_iff` |
| §4 Poset realizers, Dushnik–Miller dimension, Schnyder's Lemma 2.1 (Lemma 1, `main.tex:469–493`) | `SchnyderTheory.lean` | `IsRealizer`, `HasOrderDimLE`, `orderDim`, `incidenceLt`, `graphDim`, `IsSchnyderOrders`, `schnyder_lemma_2_1`, `isTopologicallyPlanar_of_graphDim_le_three` |
| §4 Schnyder's Theorem (Theorem 2, `main.tex:478–480`) | `SchnyderSplice.lean`, `SchnyderNecessity.lean` | `IsOuterSchnyder`, `graphDim_le_three_of_isTopologicallyPlanar`, `schnyder_theorem` |
| §4 Schnyder Orders ILP `(2a)–(2f)`, intersection & triangle/adjacent symmetry breaking (`main.tex:495–527`) | `SchnyderILP.lean` | `SchnyderILPCore`, `SchnyderILPIntersect`, `SchnyderILPTriangleSymBreak`, `SchnyderILPAdjacentSymBreak`, `schnyderILP_intersect_of_minDeg_two`, `schnyderILP_adjacent_conflict`, `schnyderILP_iff_isTopologicallyPlanar`, `schnyderILP_with_intersect_iff_isTopologicallyPlanar`, `schnyderILP_symBreak_triangle_iff_isTopologicallyPlanar`, `schnyderILP_symBreak_adjacent_iff_isTopologicallyPlanar` |
| §5 Trémaux trees, `T`-alike / `T`-opposite (`P1`–`P3`) (Definition 1, `main.tex:544–571`) | `LeftRightTheory.lean` | `IsTremauxTree`, `exists_isTremauxTree`, `TreeLt`, `treeMeet`, `tremauxSrc`, `tremauxTgt`, `IsTAlike`, `IsTOppositeP2`, `IsTOppositeP3`, `IsTOpposite`, `IsValidLRColoring`, `LiteralP3`, `literal_P3_impossible` |
| §5 de Fraysseix–Rosenstiehl planarity theorem (Theorem 3, `main.tex:573–576`) | `LeftRightContraction.lean`, `LeftRightReduction.lean`, `LeftRightOrder.lean`, `LeftRightTour.lean`, `LeftRightEmbedding.lean` | `exists_lrColoring_of_isTopologicallyPlanar`, `isTopologicallyPlanar_of_lrColoring`, `fraysseix_rosenstiehl_theorem` |
| §5 Left-Right Edge Coloring ILP `(3a)–(3q)` & DFS uniqueness (`main.tex:578–684, 810–821`) | `LeftRightTreeILP.lean`, `LeftRightILP.lean` | `LRCTreeCore`, `LRCRootInDeg`, `LRCBlueSymBreak`, `LRCDFS`, `lrcC1`, `lrcCF`, `lrcR`, `lrcP1`, `lrcP2`, `lrcP3`, `LRCColoringConstraints`, `lrcC1_nonpos`, `lrcC1_eq_zero_iff`, `lrcCF_nonpos`, `lrcCF_eq_zero_iff`, `lrcP1_le_zero`, `lrcP1_eq_zero_iff`, `lrcP2_le_zero`, `lrcP2_eq_zero_iff`, `lrcP3_le_zero`, `lrcP3_eq_zero_iff`, `lrc_tree_ilp_iff_isTremauxTree`, `exists_dfs_isTremauxTree`, `lrc_dfs_unique`, `lrcILP_full_iff_connected_isTopologicallyPlanar`, `lrcILP_iff_connected_isTopologicallyPlanar` |
| Unified equivalence of all 4 MPS ILP models (`main.tex:339–684`) | `LeftRightILP.lean` | `connected_of_maxPlanarSubgraphWeight`, `mps_models_equivalent` |
| Counterexamples & unconditional joint-hypothesis witnesses | `Counterexamples.lean`, `Witnesses.lean` | `facialWalks_disconnected_counterexample`, `lrc_literal_P3_counterexample`, `lrc_without_indeg_k33_counterexample`, `witness_K5_core_and_mps`, `witness_K33_core_and_mps`, `witness_K4_deg3` |

## Upstream Declarations Reused

The formalization directly builds on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:

- **`PaperLib`**:
  - `SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.IsKuratowskiPlanar`, `SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar`, `SimpleGraph.IsTopologicallyPlanar.ncard_edgeSet_add_six_le` (`PaperLib.Topology.JordanCurve.PlanarGraph.Basic`, `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`)
  - `SimpleGraph.IsTopologicalMinor` (`PaperLib.Combinatorics.GraphMinor.Subdivision.Basic`)
  - `SimpleGraph.PlanarRotation`, `PlanarMap`, `NearTriangulation`, `SphereTriangulation`, combinatorial Wagner/Kuratowski decompositions, rooted trees, and ribbon-graph contraction (`PaperLib.Combinatorics.StructuralDecomposition.{PlanarRotation,PlanarMap,PlanarMapChord,NearTriangulation,PlanarTwoSum,GrotzschSurgery,ThomassenPlanarMap,CombinatorialWagner,KuratowskiSeparators}`, `PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation`, `PaperLib.Combinatorics.RibbonGraph.Contraction`, `PaperLib.Combinatorics.SimpleGraph.RootedTree`)
- **`TauCeti`**:
  - `SimpleGraph.IsVertexConnected` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`)
  - `TauCeti.orbitCount`, `TauCeti.dartEulerChar`, `TauCeti.deleteInvolution`, swap-factorization and chord-diagram/ribbon-graph lemmas (`TauCeti.GroupTheory.Perm.OrbitCount.{Basic,FinRotate}`, `TauCeti.GroupTheory.Perm.SwapFactors`, `TauCeti.Algebra.GroupAction.OrbitRelQuotient`, `TauCeti.Combinatorics.{ChordDiagram,RibbonGraph.Contraction,SimpleGraph.Acyclic}`)
- **`Mathlib`**:
  - `SimpleGraph`, `SimpleGraph.Dart`, `SimpleGraph.Walk`, `SimpleGraph.IsTree`, `SimpleGraph.Connected`, `SimpleGraph.completeGraph`, `SimpleGraph.completeBipartiteGraph`, `Equiv.Perm`, `Finset`, `Fintype`, `finsum`

## Formalization Notes

Three points in the compiled preprint (`arXiv:1804.07143`, `main.tex`) require an explicit side condition or correction relative to the printed equations. In each case, a concrete counterexample on an `IsNonPlanarCore` graph (biconnected, non-planar, minimum degree at least 3) is formally proved in `Counterexamples.lean` under standard Lean axioms, alongside the repaired equivalence theorem.

### 1. Facial Walks ILP `(1a)–(1l)` requires connectivity of the selected subgraph (`main.tex:415–426`)

Section 3 states the Facial Walks ILP `(1a)–(1l)` without an explicit connectivity constraint on the selected subgraph `H = subgraphOf G s`, relying on Euler's relation `(1a)` (`n + f = 2 + m`) for genus-0 embeddings. However, Euler's formula `n - m + f = 2` can also be satisfied by a *disconnected* non-planar subgraph whose components have compensating Euler characteristics (e.g., a torus embedding of `K_5` with `5 - 10 + 5 = 0` disjoint from a planar `K_3` with `3 - 3 + 2 = 2`, giving `8 - 13 + 7 = 2`).

- **Counterexample (`Papers.arxiv_1804_07143.facialWalks_disconnected_counterexample`)**: On the 8-vertex `IsNonPlanarCore` graph `fwCounterexampleG = (K_5 ⊔ K_3) + {(0,5), (1,6), (2,7)}` with strictly positive edge weights `fwCounterexampleW` (weight `10` on `K_5`, weight `1` on `K_3` and the three bridges), the disconnected non-planar subgraph `K_5 ⊔ K_3` (5 toroidal 4-cycle faces on `K_5`, 2 triangular faces on `K_3`) satisfies all of `FacialWalksCore` `(1a), (1d)–(1l)`, `FacialWalksAtLeastThreeFaces` `(1b)`, and `FacialWalksFacesDesc` `(1c)`, and achieves total weight `103`, strictly exceeding `maxPlanarSubgraphWeight fwCounterexampleG fwCounterexampleW ≤ 96`.
- **Repair**: Adding `(subgraphOf G s).Connected` yields exact soundness and completeness (`Papers.arxiv_1804_07143.facialWalks_sound_of_connected`, `Papers.arxiv_1804_07143.facialWalks_complete_of_connected`, `Papers.arxiv_1804_07143.facialWalks_iff_connected_isTopologicallyPlanar`), which suffices for MPS optimality across all nonnegative edge weights `w : E(G) → ℕ` (`Papers.arxiv_1804_07143.mps_models_equivalent`), and every optimal planar subgraph is connected whenever edge weights are strictly positive (`Papers.arxiv_1804_07143.connected_of_maxPlanarSubgraphWeight`).

### 2. Printed P3 prose definition repeats `γ` instead of `δ` (`main.tex:566–569`)

In Definition 1 (*T-alike and T-opposite relations*, item P3, `main.tex:566–569`), the printed condition reads
`src γ = src δ ≺ src α = src β ≺ tgt α ∧ tgt β ≺ tgt α ∧ tgt γ` and `tgt α ∧ tgt β ≺ tgt β ∧ tgt γ`,
omitting `δ` from the second meet. Because tree ancestors of `tgt γ` are linearly ordered, `tgt α ∧ tgt γ` and `tgt β ∧ tgt γ` are comparable, making the simultaneous strict inequalities `tgt α ∧ tgt β ≺ tgt α ∧ tgt γ` and `tgt α ∧ tgt β ≺ tgt β ∧ tgt γ` impossible (`Papers.arxiv_1804_07143.literal_P3_impossible`). Both Figure 1(c) (`main.tex:796`) and the paper's own ILP term `P³` (`main.tex:643–649`) use the intended symmetric meet `tgt β ∧ tgt δ`.

- **Counterexample (`Papers.arxiv_1804_07143.lrc_literal_P3_counterexample`)**: On the 6-vertex `IsNonPlanarCore` graph `p3CounterexampleG = K_{3,3} + (0, 1)` with the concrete Trémaux tree `p3CounterexampleT` (`0–1–3–2` with leaves `4, 5` attached to `2`), every cotree edge has source in `{0, 1}`, so `IsTOppositeP2` and `LiteralP3` are both vacuous and the constant coloring `fun _ ↦ false` satisfies P1, P2, and `LiteralP3`. Under the intended condition `IsTOppositeP3` (using `tgt β ∧ tgt δ`), no valid Left-Right coloring exists because `p3CounterexampleG` is non-planar.
- **Repair**: Formalizing P3 with `tgt β ∧ tgt δ` (`IsTOppositeP3`, matching Figure 1(c) and `P³` in `main.tex:643–649`) yields the exact de Fraysseix–Rosenstiehl planarity characterization (`Papers.arxiv_1804_07143.fraysseix_rosenstiehl_theorem`).

### 3. Left-Right Coloring tree constraints require root/non-root in-degree constraints `(3l)–(3m)` (`main.tex:602, 604–612, 620–627`)

In Section 5, equations `(3l)–(3m)` (`main.tex:626–627`, setting the in-degree of the chosen root to `0` and of every non-root vertex to `1`) are marked with the optional symmetry-breaking symbol `⋆`, and the prose (`main.tex:602`) states that `(3a)–(3i)` alone already enforce a tree. Without `(3l)–(3m)`, however, a vertex can have in-degree `≥ 2` in `t`, creating an undirected cycle (or disconnected forest) that is still a DAG consistent with the partial order `ℓ` and that renders the cotree-coloring constraints vacuous. (We also note two minor typesetting slips in the surrounding display equations: `main.tex:612` writes `ℓ_{ė} + ℓ_{e̊}` for `ℓ_{uv} + ℓ_{vu}`, and `main.tex:626` writes `t_{wv}` for `t_{wr}` in the root in-degree sum; both intended meanings are unambiguous from the text.)

- **Counterexample (`Papers.arxiv_1804_07143.lrc_without_indeg_k33_counterexample`)**: On `K_{3,3}` (`k33Fin6`, which is `IsNonPlanarCore`), selecting all 9 edges (`s ≡ 1`) with directed tree arcs `{0→5, 1→5, 2→5, 3→2, 4→2}` (5 arcs, no directed cycle, vertex `5` has in-degree 3 and vertex `2` has in-degree 2), linear order `0 ≺ 3 ≺ 1 ≺ 4 ≺ 2 ≺ 5`, and `rCol ≡ 0` satisfies all of `LRCTreeCore` `(3a)–(3i)`, `LRCBlueSymBreak` `(3j)–(3k)`, and `LRCColoringConstraints` `(3o)–(3q)`, even though `subgraphOf k33Fin6 s = k33Fin6` is non-planar.
- **Repair**: Including `LRCRootInDeg` (`(3l)–(3m)`) as part of the tree specification makes the directed arc set an arborescence (rooted spanning Trémaux tree), yielding exact soundness and completeness (`Papers.arxiv_1804_07143.lrc_tree_ilp_iff_isTremauxTree`, `Papers.arxiv_1804_07143.lrcILP_full_iff_connected_isTopologicallyPlanar`, `Papers.arxiv_1804_07143.lrcILP_iff_connected_isTopologicallyPlanar`).
