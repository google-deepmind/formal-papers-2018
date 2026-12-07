# The $g$-Good-Neighbour Diagnosability of Hierarchical Cubic Networks (`arXiv:1812.00004v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shu-Li Zhao and Rong-Xia Hao, *"The $g$-good neighbour diagnosability of
hierarchical cubic networks"* (`arXiv:1812.00004v1`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a statement discrepancy noted during the Lean 4 formalization of Shu-Li Zhao
and Rong-Xia Hao, *"The $g$-good neighbour diagnosability of hierarchical cubic networks"*,
`arXiv:1812.00004v1` (`diagnosability.tex`).

### 1. Boundary Dimension $n = 2, g = 1$ in Theorems 5 and 6 ($\mathrm{MM}^*$ Model)

- **Compiled source location (`arXiv:1812.00004v1`)**:
  Section 4, Theorem 5 (, `diagnosability.tex`, lines 334–336, with proof on lines
  338–491) and Theorem 6 (, `diagnosability.tex`, lines 495–497); also summarized in
  the Abstract (lines 57–58) and Section 1 (lines 83–84).
- **Note**:
  Theorems 5 and 6 state the $\mathrm{MM}^*$ lower bound and equality
  $$t_g(\mathrm{HCN}_n) = 2^g (n + 2 - g) - 1$$
  for $n \ge 2$ and $1 \le g \le n - 1$. Within the proof of Claim 1 of Theorem 5 (the subcase
  $g = 1$), two inequalities explicitly require $n \ge 3$:
  1. Line 406: $2^{2n} > 3n + 3 + \frac{2n(n+1)}{n-1}$ (at $n = 2$, the left-hand side is $16$ and
     the right-hand side is $21$).
  2. Line 468 (when $|W| = 1$): $3n - 1 > 2n + 1$ (at $n = 2$, both sides equal $5$, so no
     contradiction arises).

  At the unique $n = 2$ parameter $(n, g) = (2, 1)$, the formula $2^1(2 + 2 - 1) - 1$ evaluates to
  $5$, whereas $\mathrm{HCN}_2$ is not $1$-good-neighbor $5$-diagnosable under the $\mathrm{MM}^*$
  comparison model; its exact $1$-good-neighbor $\mathrm{MM}^*$ diagnosability is $4$.
- **Counterexample on $\mathrm{HCN}_2$ (`MMStarDiagnosability.lean`)**:
  Write the four $2$-bit strings as $00, 01, 10, 11 \in \{0, 1\}^2$. On the $16$-vertex, $3$-regular
  hierarchical cubic network $\mathrm{HCN}_2$, consider the two $5$-vertex subsets
  $$F_1 = \{(00, 00), (00, 01), (01, 00), (10, 00), (11, 00)\}, \qquad
    F_2 = \{(00, 00), (00, 10), (01, 00), (10, 00), (11, 00)\}.$$
  Both $F_1$ and $F_2$ satisfy all standing and local hypotheses at $n = 2, g = 1, t = 5$:
  1. $F_1 \ne F_2$ and $|F_1| = |F_2| = 5 = 2^1(2 + 2 - 1) - 1$.
  2. Every vertex outside $F_1$ has at least one neighbor outside $F_1$, and every vertex outside
     $F_2$ has at least one neighbor outside $F_2$: specifically, $w = (00, 11) \notin F_1 \cup F_2$
     is adjacent inside $00 Q_2$ to $(00, 10) \notin F_1$ and $(00, 01) \notin F_2$, while the nine
     remaining fault-free vertices in $01 Q_2$, $10 Q_2$, and $11 Q_2$ induce three vertex-disjoint
     paths $P_3$.
  3. Under the $\mathrm{MM}^*$ model, $(F_1, F_2)$ is indistinguishable: $F_1 \setminus F_2 =
     \{(00, 01)\}$ and $F_2 \setminus F_1 = \{(00, 10)\}$ each have size $1$ (ruling out two-fault
     comparison conditions), no vertex in $V(\mathrm{HCN}_2) \setminus (F_1 \cup F_2 \cup \{w\})$ is
     adjacent to $F_1 \triangle F_2$, and $w = (00, 11)$ is isolated in
     $V(\mathrm{HCN}_2) \setminus (F_1 \cup F_2)$ since its third neighbor is
     $(11, 00) \in F_1 \cap F_2$.

  In Lean, this counterexample and the exact boundary value are proved in
  `Papers/arxiv_1812_00004/MMStarDiagnosability.lean`:
  - `Papers.arxiv_1812_00004.hcnTwoCounterexample_properties`
  - `Papers.arxiv_1812_00004.not_isGoodNeighborDiagnosableMM_hcnGraph_two_one_five`
  - `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_two_one_ne_five`
  - `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_two_one`
    (`goodNeighborDiagnosabilityMM (hcnGraph 2) 1 = 4`)
- **Sharp amended statements (`MMStarDiagnosability.lean`)**:
  - For all $n \ge 3$ and $1 \le g \le n - 1$, Theorem 5 and Theorem 6 hold exactly as proved in
    Section 4:
    `Papers.arxiv_1812_00004.le_goodNeighborDiagnosabilityMM_hcnGraph` and
    `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph`.
  - Across the full parameter range $n \ge 2$ and $1 \le g \le n - 1$, the exact $\mathrm{MM}^*$
    $g$-good-neighbor diagnosability is given by
    `Papers.arxiv_1812_00004.goodNeighborDiagnosabilityMM_hcnGraph_all`:
    $$t_g(\mathrm{HCN}_n) = \begin{cases} 4, & \text{if } n = 2 \text{ (and } g = 1\text{)}, \\
    2^g (n + 2 - g) - 1, & \text{if } n \ge 3 \text{ and } 1 \le g \le n - 1. \end{cases}$$

## Source & Attribution

- **Title**: *The $g$-good neighbour diagnosability of hierarchical cubic networks*
- **Author(s)**: Shu-Li Zhao, Rong-Xia Hao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1812.00004 (`arXiv:1812.00004v1`); arXiv math.CO (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Let $\mathrm{HCN}_n$ denote the $n$-dimensional hierarchical cubic network on vertex set
$\{0, 1\}^n \times \{0, 1\}^n$, constructed from $2^n$ disjoint $n$-dimensional hypercubes
$\{x Q_n : x \in \{0, 1\}^n\}$ together with the crossing-edge matching sending $(x, y)$ to $(y, x)$
when $x \ne y$ and to $(\overline{x}, \overline{y})$ when $x = y$. A vertex subset $F$ of a graph
$G$ is a *$g$-good-neighbor faulty set* if every fault-free vertex $v \notin F$ retains at least $g$
fault-free neighbors in $G - F$, and $t_g(G)$ is the largest $t$ such that any two distinct
$g$-good-neighbor faulty sets of size at most $t$ are distinguishable under a given system-level
diagnosis model.

Every definition, structural property, cited hypercube and $\mathrm{HCN}_n$ connectivity
prerequisite, and main diagnosability theorem of `arXiv:1812.00004v1` is proved from first
principles under standard Lean axioms:

- **Preparata–Metze–Chien (`PMC`) model (Section 3)**:
  For all $n \ge 2$ and $1 \le g \le n - 1$,
  $$t_g^{\mathrm{PMC}}(\mathrm{HCN}_n) = 2^g (n + 2 - g) - 1.$$
- **Maeng–Malek ($\mathrm{MM}^*$) comparison model (Section 4 and boundary evaluation)**:
  The upper bound $t_g^{\mathrm{MM}^*}(\mathrm{HCN}_n) \le 2^g (n + 2 - g) - 1$ holds for all
  $n \ge 2$ and $1 \le g \le n - 1$. For all $n \ge 3$ and $1 \le g \le n - 1$, equality holds:
  $$t_g^{\mathrm{MM}^*}(\mathrm{HCN}_n) = 2^g (n + 2 - g) - 1.$$
  At the boundary dimension $n = 2, g = 1$ (where the proof of Theorem 5 in `arXiv:1812.00004v1`
  invokes $n \ge 3$ at lines 406 and 468), $2^1(2 + 2 - 1) - 1 = 5$ is not achieved; the
  formalization constructs an explicit indistinguishable pair of $5$-vertex $1$-good-neighbor faulty
  sets in $\mathrm{HCN}_2$ and proves the exact value $t_1^{\mathrm{MM}^*}(\mathrm{HCN}_2) = 4$
  (see `## Formalization Notes`).

## Module Structure

All declarations reside in `namespace Papers.arxiv_1812_00004` and are re-exported by
`Papers/arxiv_1812_00004.lean`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1812_00004/DiagnosisModels.lean` | Sections 1–4 | `IsGoodNeighborFaultSet`, `IsRgVertexCut`, `rgVertexConnectivity`, directed-edge `PMC` syndromes (`PMCSyndrome`, `IsConsistentPMC`, `IsDistinguishablePMC`, `isDistinguishablePMC_iff`), two-neighbor comparator `MM*` syndromes (`MMStarQuery`, `MMStarSyndrome`, `IsConsistentMM`, `IsDistinguishableMM`, `isDistinguishableMM_iff`), `goodNeighborDiagnosabilityPMC`, and `goodNeighborDiagnosabilityMM`. |
| `Papers/arxiv_1812_00004/HCNGraph.lean` | Sections 2–3 | `bitCompl`, `hcnOutsideNeighbor`, `hcnGraph`, $(n+1)$-regularity and connectedness, cluster $n$-cubes `hcnClusterIso`, crossing-edge counts and perfect matching `isPerfectMatching_hcnCrossingSubgraph`, triangle-freeness `cliqueFree_three_hcnGraph`, $2^g$ minimum-degree vertex bounds in $Q_n$ and $\mathrm{HCN}_n$, and exact common-neighbor counts. |
| `Papers/arxiv_1812_00004/SubcubeNeighborhood.lean` | Section 3 | Coordinate-subcube rigidity of induced $Q_g$-subgraphs in $Q_n$ (`exists_freeFinset_of_iso_hypercubeGraph`), canonical cluster $g$-subcubes, external-neighborhood size $2^g(n + 1 - g)$ (`card_externalNeighborFinset_of_iso_hypercubeGraph`), residual minimum degree $\ge g$ (`minDegree_compl_finsetClosedNeighborFinset_of_iso_hypercubeGraph`), and indistinguishable witness pairs. |
| `Papers/arxiv_1812_00004/RgConnectivity.lean` | Section 3 | Closed-neighborhood size bound and vertex connectivity of $Q_n$, and exact $R^g$-vertex-connectivity $\kappa^g(\mathrm{HCN}_n) = 2^g(n + 1 - g)$ for $1 \le n$ and $g \le n - 1$ (`rgVertexConnectivity_hcnGraph`). |
| `Papers/arxiv_1812_00004/PMCDiagnosability.lean` | Section 3 | Sharp `PMC` upper bound (`goodNeighborDiagnosabilityPMC_hcnGraph_le`), lower bound (`le_goodNeighborDiagnosabilityPMC_hcnGraph`), and exact diagnosability `goodNeighborDiagnosabilityPMC_hcnGraph`. |
| `Papers/arxiv_1812_00004/MMStarDiagnosability.lean` | Section 4 | Sharp `MM*` upper bound (`goodNeighborDiagnosabilityMM_hcnGraph_le`), $n = 2, g = 1$ counterexample at $t = 5$ and exact proof of $t_1(\mathrm{HCN}_2) = 4$ (`goodNeighborDiagnosabilityMM_hcnGraph_two_one`), lower bound and exact formula for $n \ge 3$ (`le_goodNeighborDiagnosabilityMM_hcnGraph`, `goodNeighborDiagnosabilityMM_hcnGraph`), and unified formula across all $n \ge 2$ (`goodNeighborDiagnosabilityMM_hcnGraph_all`). |
