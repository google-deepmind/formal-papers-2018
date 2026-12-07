# Two Kinds of Generalized Connectivity of Dual Cubes (`arXiv:1803.10414v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Two kinds of generalized connectivity of dual cubes* by Shu-Li Zhao,
Rong-Xia Hao, and Eddie Cheng (`arXiv:1803.10414v1`), proved under standard Lean axioms inside
`namespace Papers.arxiv_1803_10414`.

## Formalization Notes

None.

All numbered definitions, lemmas, theorems, and corollaries in
`dualcubes.tex` (`arXiv:1803.10414v1`) hold as stated under
standard Lean axioms. In Theorem  (`cκ_{r+1}(D_n) = r n - r (r + 1) / 2 + 1` for
`n ≥ 2` and `1 ≤ r ≤ n - 1`), the cited Angjeli–Cheng–Liptak fault-tolerance theorem assumes `n ≥ 3`; the base case `n = 2`, `r = 1` (`cκ_2(D_2) = 2`) holds directly
via the graph isomorphism `D_2 ≃g C_8` (`dualCubeTwoIsoCycleGraphEight`).

## Source & Attribution

- **Title**: *Two kinds of generalized connectivity of dual cubes*
- **Author(s)**: Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.10414 (`arXiv:1803.10414v1`); arXiv math.CO (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:1803.10414v1` (`dualcubes.tex`).
- **Concluding remark**: Section 5 (`Concluding remarks`) mentions as a future-work conjecture that
  $\kappa_r(D_n) = n - 1$ for $5 \le r \le n$; no theorem in the paper assumes or proves that
  statement.

## Canonical Carriers & Shared Prerequisite Modules

All statements are formulated directly on canonical `SimpleGraph` carriers from `Mathlib`,
`TauCeti`, and `PaperLib`:

- `SimpleGraph.dualCubeGraph`, `SimpleGraph.DualCubeVertex`, `SimpleGraph.dualCubeCluster`,
  `SimpleGraph.dualCubeClusterIso`, `SimpleGraph.dualCubeOutside`, `SimpleGraph.dualCubeClassSwapIso`
  (`PaperLib.Combinatorics.SimpleGraph.DualCube.Basic`)
- `SimpleGraph.dualCubeGraph_angjeli_cheng_liptak`, `SimpleGraph.componentConnectivity_le_dualCubeGraph`,
  `SimpleGraph.componentConnectivity_dualCubeGraph_two_two`
  (`PaperLib.Combinatorics.SimpleGraph.DualCube.FaultTolerance`)
- `SimpleGraph.IsInternallyDisjointSteinerFamily`, `SimpleGraph.localGeneralizedConnectivity`,
  `SimpleGraph.generalizedConnectivity`, `SimpleGraph.IsComponentCut`,
  `SimpleGraph.componentConnectivity`
  (`PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity`)
- `SimpleGraph.hypercubeGraph`, `SimpleGraph.vertexConnectivity_hypercubeGraph`,
  `SimpleGraph.generalizedConnectivity_hypercubeGraph_four`
  (`PaperLib.Combinatorics.SimpleGraph.HypercubeConnectivity.{Basic,Lift,Orbits}`)
- `SimpleGraph.IsVertexConnected.exists_fan` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan`)

## Module Map & Theorem Inventory (`namespace Papers.arxiv_1803_10414`)

| Source item (`dualcubes.tex`) | Module | Lean declaration(s) | Mathematical statement |
|:--- |:--- |:--- |:--- |
| Lemma 1(1)–(2) | `Prelims.lean` | `lem1_outside_ne`, `lem1_unique_crossEdge` | Distinct vertices in a cluster have distinct outside neighbors in distinct clusters; unique cross edge between opposite-class clusters |
| Lemma 2 | `Prelims.lean` | `lem2_vertexConnectivity_hypercubeGraph` | $\kappa(Q_n) = n$ |
| Theorem 1 | `Prelims.lean` | `lem3_generalizedConnectivity_hypercubeGraph_four` | $\kappa_4(Q_n) = n - 1$ for $n \ge 2$ |
| Lemma 3 | `Prelims.lean` | `lem4_generalizedConnectivity_sub_one_of_regular` | If $G$ is $r$-regular and $\kappa_k(G) = r - 1$ ($k \ge 4$), then $\kappa_{k-1}(G) = r - 1$ |
| Lemma 4 | `Prelims.lean` | `lem5_generalizedConnectivity_le_degree_sub_one` | Adjacent degree-$d$ vertices force $\kappa_k(G) \le d - 1$ ($3 \le k \le \lvert V(G)\rvert$) |
| Lemma 5 | `Prelims.lean` | `lem6_fan`, `exists_fan_mem`, `exists_fan_mem_indexed` | $k$-Fan Lemma in finite $k$-vertex-connected graphs |
| Theorem 2 | `Prelims.lean` | `lem8_connected_induce_biUnion_dualCubeCluster` | Any nonempty union of class-$0$ and class-$1$ clusters induces a connected subgraph of $D_n$ |
| Routing & avoidance helpers | `ClusterPaths.lean`, `SupportAvoidance.lean`, `SubclusterTrees.lean` | `exists_internallyDisjoint_paths_in_cluster`, `exists_fan_in_cluster_indexed`, `exists_equiv_matching_images`, `exists_distinct_mem_support_notMem_two`, `exists_subcluster_trees_three` | Cluster path/fan routing, bipartite support-vertex avoidance, and 3-terminal subcluster Steiner trees |
| Theorem 3 | `ClustersTwo.lean` | `thm_two_clusters_steiner` | Four distinct vertices in two clusters of $D_n$ ($n \ge 4$) admit $n - 1$ internally disjoint Steiner trees |
| Theorem 4 | `ClustersThree.lean` | `thm_three_clusters_steiner` | Four distinct vertices in three clusters of $D_n$ ($n \ge 4$) admit $n - 1$ internally disjoint Steiner trees |
| Theorem 5 | `ClustersFour.lean` | `thm_four_clusters_steiner` | Four distinct vertices in four clusters of $D_n$ ($n \ge 4$) admit $n - 1$ internally disjoint Steiner trees |
| Theorem 6 | `MainTheorems.lean` | `thm1_generalizedConnectivity_dualCube_four` | $\kappa_4(D_n) = n - 1$ for $n \ge 4$ |
| Corollary 1 | `MainTheorems.lean` | `cor1_generalizedConnectivity_dualCube_three` | $\kappa_3(D_n) = n - 1$ for $n \ge 4$ |
| Lemma 6 | `Prelims.lean` | `lem9_hypercube_commonNeighbors` | Distinct vertices of $Q_n$ with a common neighbor share exactly two common neighbors |
| Theorem 7 | `Prelims.lean` | `lem10_angjeli_cheng_liptak` | Angjeli–Cheng–Liptak linear fault-tolerance bound and sharpness witness on $D_n$ ($n \ge 3$, $1 \le k \le n - 1$) |
| Theorem 8 | `MainTheorems.lean` | `thm2_componentConnectivity_dualCube` | $c\kappa_{r+1}(D_n) = rn - \frac{r(r+1)}{2} + 1$ for $n \ge 2$ and $1 \le r \le n - 1$ |
| Concrete $D_4$ witness | `MainTheorems.lean` | `dualCube_four_main_witness` | Simultaneous verification on $D_4$ ($128$ vertices, $4$-regular) of $\kappa_4(D_4) = \kappa_3(D_4) = 3$ and $c\kappa_{2,3,4}(D_4) = 4, 6, 7$ |
