# Alternating Hamiltonian Cycles in $2$-Edge-Colored Multigraphs (`arXiv:1810.04372v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, and Ilan A.
Goldfeder, *Alternating Hamiltonian cycles in $2$-edge-colored multigraphs* (`arXiv:1810.04372v4`,
DMTCS final revision `alternating-hamiltonian-cyclesR3-0-0-0.tex`, accepted 2019-05-28; *Discrete
Mathematics & Theoretical Computer Science*, vol. 21 no. 1, ICGT 2018 (June 13, 2019),
`dmtcs:4882`, DOI: https://doi.org/10.23638/DMTCS-21-1-12).

## Scope

- **Formalized results**: Covers:
  - Theorem 9 (`hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor`),
  - Proposition 5 (`exists_merge_of_isGoodPair`),
  - Lemma 6 (`parallel_edges_or_merge`, `parallel_edges_or_merge_of_isAppropriatelyLabelled`),
  - Corollary 7 (`merge_or_complete_cross_edges`),
  - all pairwise and triple cycle-merging cases, the auxiliary domination digraph $D_{G_C}^*$ and
    Bang-Jensen–Gutin digraph domination theorems, the infinite family of $2$-$\mathcal{NM}$-closed
    counterexamples (Figures 19 and 20),
  - the introductory prior-work Theorem 1 (`exists_alternatingHamiltonianCycle_of_closedAlternating`,
    from *Discrete Applied Mathematics* 229 (2017), 55–63, DOI:
    https://doi.org/10.1016/j.dam.2017.04.033), and all non-vacuity and sharpness witnesses.
- **Axiom footprint**: Every theorem in this package — including Theorem 1
  (`Graph.exists_alternatingHamiltonianCycle_of_isClosedAlternating` in `PaperLib`) and Theorem 9 —
  is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry` and zero external axioms.
- **Statement refinements**: Three implicit hypotheses in the compiled TeX (exclusion of parallel
  edges `[G.Simple]` distinguishing Theorem 9 from the multigraph wording of Theorem 3,
  vertex-disjointness in Proposition 5 / Lemma 6 / Corollary 7, and underlying connectedness in the
  line 288 tournament summary) are documented with machine-checked finite counterexamples in
  `## Formalization Notes`.

## Formalization Notes

The notes below record statement discrepancies and local proof notes encountered while formalizing
Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, and Ilan A. Goldfeder, *Alternating
Hamiltonian cycles in $2$-edge-colored multigraphs*, `arXiv:1810.04372v4` (DMTCS final revision
`alternating-hamiltonian-cyclesR3-0-0-0.tex`, received 2018-10-11, revised 2019-04-27 and
2019-05-18, accepted 2019-05-28, `dmtcs:4882`, DOI:
`https://doi.org/10.23638/DMTCS-21-1-12`).

---

### 1. Statement Discrepancies and Clarified Hypotheses

#### 1.1 Simplicity vs. parallel-edge multigraphs in Theorem 3 and Theorem 9

- **Source location**: `arXiv:1810.04372v4`, `alternating-hamiltonian-cyclesR3-0-0-0.tex`, Abstract
  (line 65) and Section 2, Theorem 3 (lines 96–99) vs. Corollary 7 (line 244), Theorem 9
  (lines 291–293), and proof line 368.
- **Observation**: Section 1 (line 84) defines a multigraph $G$ to be loopless, and the Abstract
  (line 65) and Theorem 3 (lines 96–99) state the main characterization for a
  "$2$-$\mathcal{M}$-closed multigraph", whereas Corollary 7 (line 244) and Theorem 9 immediately
  preceding the proof (lines 291–293) state "$2$-$\mathcal{M}$-closed graph". At line 368 of the
  proof of Theorem 9, proving that outgoing arcs from a cycle $C_i$ in the domination digraph
  $D_{G_C}^*$ share a single color uses an edge between two vertices inside $I_{C_i}$, which
  requires $\lvert I_{C_i} \rvert \ge 2$ (automatic in simple graphs, where every alternating cycle
  has length $\ge 4$, whereas parallel edges allow alternating $2$-cycles with
  $\lvert I_{C_i} \rvert = 1$).
- **Counterexample in Lean**: `Papers.arxiv_1810_04372.digonMClosedGraph` and
  `Papers.arxiv_1810_04372.exists_loopless_twoMClosed_counterexample`
  (`Papers/arxiv_1810_04372/DigonCounterexample.lean`) construct a finite loopless connected
  $2$-edge-colored multigraph on $6$ vertices and $14$ edges formed by three two-colored digons
  $C_1 = \{0, 1\}$, $C_2 = \{2, 3\}$, $C_3 = \{4, 5\}$ in which $C_1$ red-dominates $C_2$ and
  blue-dominates $C_3$. It satisfies `Graph.Loopless`, `IsTwoMClosed`, `IsColorConnected`, and
  `Graph.HasAlternatingCycleFactor`, yet admits no alternating Hamiltonian cycle.
- **Formalization**: Sufficiency
  (`hasAlternatingHamiltonianCycle_of_isColorConnected_of_hasAlternatingCycleFactor`) and the
  biconditional characterization
  (`hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor`) assume
  `[G.Simple]`, matching Theorem 9 (lines 291–293), while necessity
  (`isColorConnected_and_hasAlternatingCycleFactor_of_hasAlternatingHamiltonianCycle`) holds for
  arbitrary multigraphs without simplicity or $2$-$\mathcal{M}$-closure.

#### 1.2 Implicit vertex-disjointness in Proposition 5, Lemma 6, and Corollary 7

- **Source location**: `arXiv:1810.04372v4`, `alternating-hamiltonian-cyclesR3-0-0-0.tex`, Section 2,
  Proposition 5 (lines 112–115), Lemma 6 (lines 125–128), and Corollary 7 (lines 243–249).
- **Observation**: Proposition 5, Lemma 6, and Corollary 7 quantify over two alternating cycles
  $C_1$ and $C_2$ without explicitly writing $V(C_1) \cap V(C_2) = \emptyset$, whereas
  Definition 8 (line 271) explicitly specifies "two disjoint alternating cycles" and Section 2
  applies these results exclusively to distinct cycles of an alternating cycle factor.
- **Counterexample in Lean**: `Papers.arxiv_1810_04372.overlappingK7Graph` and
  `Papers.arxiv_1810_04372.exists_overlapping_cycles_counterexample`
  (`Papers/arxiv_1810_04372/OverlappingCounterexample.lean`) exhibit two alternating $4$-cycles
  sharing a single vertex in a $2$-$\mathcal{M}$-closed simple graph ($K_7$) that satisfy both the
  monochromatic $4$-cycle edge hypothesis and the appropriate-labeling edge hypothesis, while
  $\lvert V(C_1) \cup V(C_2) \rvert = 7$ is odd (precluding any alternating cycle on
  $V(C_1) \cup V(C_2)$) and the shared vertex has no self-loop (precluding complete
  cross-adjacency).
- **Formalization**: `IsAppropriatelyLabelled`, `IsGoodPair`, `parallel_edges_or_merge`, and
  `merge_or_complete_cross_edges` include `Disjoint C₁.vertexSet C₂.vertexSet` explicitly (holding
  on arbitrary multigraphs without additional typeclass assumptions).

#### 1.3 Implicit underlying connectedness in the tournament characterization

- **Source location**: `arXiv:1810.04372v4`, `alternating-hamiltonian-cyclesR3-0-0-0.tex`, Section 2,
  line 288.
- **Observation**: Summarizing Chapter 2 of Bang-Jensen and Gutin (2009), line 288 states that for
  digraphs with no symmetric arcs, the intersection of quasi-transitive digraphs and local
  tournaments equals the class of tournaments, leaving connectedness of the underlying graph
  implicit (line 372 explicitly invokes connectedness of $G$ when applying this characterization to
  $D_{G_C}^*$).
- **Counterexample in Lean**: `Papers.arxiv_1810_04372.not_isTournament_bot_fin_two`
  (`Papers/arxiv_1810_04372/DigraphDomination.lean`) shows that the edgeless digraph
  `(⊥ : Digraph (Fin 2))` has no symmetric arcs (`IsOriented`) and is both quasi-transitive and a
  local tournament, yet is disconnected and not a tournament.
- **Formalization**: `isTournament_of_isQuasiTransitive_of_isLocalTournament` and
  `isTournament_iff_isQuasiTransitive_and_isLocalTournament` include
  `D.toSimpleGraphInclusive.Preconnected`.

---

### 2. Proof & Exposition Notes

These local adjustments affect only internal proof constructions and leave the theorem statements
unchanged:

- **Case 2 of Theorem 9 (`alternating-hamiltonian-cyclesR3-0-0-0.tex`, line 316)**:
  When edges from $x_1$ to $P_{C_2}$ take both colors and `1`-indexed $k$ is even with $c[x_1, y_k]$
  red and $c[x_1, y_{k+2}]$ blue, the indices $1$ and $k$ have opposite parity, so the alternating
  parallel-edge relation connects $[x_1, y_{k+2}]$ (blue) to $[x_2, y_{k+1}]$ (red rather than
  blue). Selecting a maximal contiguous red run along $P_{C_2}$ directly produces an explicit
  merged alternating $(n + m)$-cycle on $V(C_1) \cup V(C_2)$
  (`exists_merge_of_mixed_evenSubscript_crossEdges` in
  `Papers/arxiv_1810_04372/CycleMergingCases.lean`).
- **Cases 3.2.1 and 3.2.2 of Theorem 9 (`alternating-hamiltonian-cyclesR3-0-0-0.tex`, lines 360 and 363)**:
  In Case 3.2.1 (line 360), the displayed walk repeats the segment $x_{1,3}, \ldots, x_{m_3,3}$
  twice by a typographical slip; `exists_merge_three_of_monochromatic_cycle` traverses each $C_i$
  once. In Case 3.2.2 (line 363), entering $C_3$ at $x_{m_3,3}$ from $x_{m_2,2} \in P_{C_2}$ when
  $[x_{1,3}, x_{2,3}]$ is red places two consecutive red edges; `exists_merge_three_of_mixed_cycle`
  (`Papers/arxiv_1810_04372/TripleCycleMerge.lean`) rotates $C_3$ by $+1$ to enter at $x_{2,3}$ and
  exit at $x_{1,3}$.

## Source & Attribution

- **Title**: *Alternating Hamiltonian cycles in $2$-edge-colored multigraphs*
- **Author(s)**: Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder
- **Copyright**: Copyright © 2018 Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.04372v4 (`arXiv:1810.04372v4`); DOI: https://doi.org/10.23638/DMTCS-21-1-12; Discrete Mathematics & Theoretical Computer Science, vol. 21 no. 1, ICGT 2018 (June 13, 2019) dmtcs:4882
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Shared `PaperLib` Edge-Coloring Modules

- `PaperLib/Combinatorics/EdgeColoring/AlternatingWalk.lean`: `Graph.EdgeColor`,
  `Graph.TwoEdgeColoring`, `Graph.Walk.IsMonochromatic`, `Graph.Walk.IsAlternating`,
  `Graph.Walk.IsAlternatingTrail`, `Graph.Walk.IsAlternatingPath`, `Graph.Walk.IsAlternatingCycle`,
  and parity/length bounds on canonical `Graph` walks.
- `PaperLib/Combinatorics/EdgeColoring/AlternatingCycle.lean`: periodic `ℤ`-indexed cycle
  vertices and edges (`cycVert`, `cycEdge`), rotation (`IsAlternatingCycle.exists_rotate`),
  construction from `Fin n` tables (`exists_isAlternatingCycle_of_fin`), and odd/even subscript
  sets (`oddSubscriptSet`, `evenSubscriptSet`).
- `PaperLib/Combinatorics/EdgeColoring/AlternatingFactor.lean`: Hamiltonian paths and cycles,
  cycle factors and alternating cycle factors (`IsCycleFactor`, `IsAlternatingCycleFactor`,
  `HasAlternatingCycleFactor`), and closed-alternating multigraphs (`IsClosedAlternating`).
- `PaperLib/Combinatorics/EdgeColoring/AlternatingHamiltonian.lean`: published theorem
  `Graph.exists_alternatingHamiltonianCycle_of_isClosedAlternating` (Theorem 1) together with the
  `2`-vertex base case, `4`-cycle witness, and loopless/connectivity/odd-cycle sharpness
  counterexamples, proved strictly under standard Lean axioms.

### Paper Modules (`namespace Papers.arxiv_1810_04372`)

- `Papers/arxiv_1810_04372/Merge.lean`: `IsColorConnected`, `IsTwoMClosed`, `IsTwoNMClosed`,
  `IsAppropriatelyLabelled`, `IsGoodPair`, Proposition 5 (`exists_merge_of_isGoodPair`), and
  `DominatesWithColor` / `BlueDominates` / `RedDominates` / `ColorDominates`.
- `Papers/arxiv_1810_04372/DigraphDomination.lean`: `IsSymmetricArc`, `IsAsymmetricArc`,
  `IsQuasiTransitive`, `IsLocalTournament`, connected oriented tournament characterization
  (`isTournament_iff_isQuasiTransitive_and_isLocalTournament`), acyclicity from $3$-cycle-freeness,
  universal dominator existence, and sharpness witnesses.
- `Papers/arxiv_1810_04372/CrossEdges.lean`: Lemma 6
  (`parallel_edges_or_merge_of_isAppropriatelyLabelled`, `parallel_edges_or_merge`), Corollary 7
  (`merge_or_complete_cross_edges`), and parity-indexed alternating parallel cross-edge color
  propagation (`parallel_even_parity_color`, `parallel_odd_parity_color`).
- `Papers/arxiv_1810_04372/CycleMergingCases.lean`: Cases 1, 2, 3, 3.1, and 3.2 of the proof of
  Theorem 9, culminating in `merge_or_colorDominates_of_adj_cycles`.
- `Papers/arxiv_1810_04372/TripleCycleMerge.lean`: factor-size reduction, asymmetry of
  `ColorDominates`, Cases 3.2.1 and 3.2.2 (`exists_merge_three_of_colorDominates_cycle`), the
  auxiliary domination digraph `cycleDominationDigraph` ($D_{G_C}^*$), and the color-connectivity
  contradiction `false_of_min_factor_ge_two`.
- `Papers/arxiv_1810_04372/MainTheorem.lean`: Theorem 1, Theorem 9, and intended-domain
  non-vacuity witnesses (`exists_nonComplete_twoMClosed_hamiltonian_witness`,
  `exists_two_cycle_factor_twoMClosed_hamiltonian_witness`).
- `Papers/arxiv_1810_04372/ClosedFamily.lean`: infinite family `nmClosedGraph k m` of simple
  $2$-$\mathcal{NM}$-closed color-connected graphs with an alternating cycle factor and no
  alternating Hamiltonian cycle (`nmClosedGraph_two_two_counterexample`,
  `exists_infinite_nmClosed_counterexamples`).
- `Papers/arxiv_1810_04372/DigonCounterexample.lean` &
  `Papers/arxiv_1810_04372/OverlappingCounterexample.lean`: machine-checked counterexamples for
  parallel-edge digons and overlapping alternating cycles.

## Source-to-Lean Correspondence

| Source item (`alternating-hamiltonian-cyclesR3-0-0-0.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Closed-alternating $3$-path & multigraph (lines 76–77) | `Graph.Walk.IsClosedAlternatingThreePath`, `Graph.IsClosedAlternating` | Shared carrier in `AlternatingFactor.lean` |
| Theorem 1 (label: `ConGalGol2017`, lines 78–81) | `Papers.arxiv_1810_04372.exists_alternatingHamiltonianCycle_of_closedAlternating` | Delegates to `Graph.exists_alternatingHamiltonianCycle_of_isClosedAlternating` (proved under standard Lean axioms) |
| Alternating trail / path / cycle, Hamiltonian, cycle factor (lines 70, 84–87) | `Graph.Walk.IsAlternatingTrail`, `Graph.Walk.IsAlternatingPath`, `Graph.Walk.IsAlternatingCycle`, `Graph.Walk.IsAlternatingHamiltonianCycle`, `Graph.HasAlternatingHamiltonianCycle`, `Graph.IsCycleFactor`, `Graph.IsAlternatingCycleFactor`, `Graph.HasAlternatingCycleFactor` | Shared carriers in `AlternatingWalk.lean` and `AlternatingFactor.lean` |
| Color-connected multigraph (line 88) | `Papers.arxiv_1810_04372.IsColorConnected` | Includes `V(G).Nonempty` so empty graphs are excluded |
| Definition 2: $2$-$\mathcal{M}$-closed & $2$-$\mathcal{NM}$-closed (lines 90–92) | `Papers.arxiv_1810_04372.IsTwoMClosed`, `Papers.arxiv_1810_04372.IsTwoNMClosed` | Stated on `Graph.Walk` paths of length $2$ |
| Theorem 3 (label: `teo:M-closed-characterization`, lines 96–99) — multigraph counterexample | `Papers.arxiv_1810_04372.exists_loopless_twoMClosed_counterexample`, `Papers.arxiv_1810_04372.digonMClosedGraph` | Refutes multigraph statement via $6$-vertex, $14$-edge $3$-digon multigraph (see `## Formalization Notes` §1.1) |
| Definition 4: Appropriately labelled cycles (lines 102–104) | `Papers.arxiv_1810_04372.IsAppropriatelyLabelled`, `Papers.arxiv_1810_04372.exists_isAppropriatelyLabelled_of_isLink` | Explicit `Disjoint` (see `## Formalization Notes` §1.2) |
| Proposition 5 (label: `prop:goodpair`, lines 112–119) | `Papers.arxiv_1810_04372.exists_merge_of_isGoodPair`, `Papers.arxiv_1810_04372.IsGoodPair` | Holds on general multigraphs for disjoint cycles |
| Lemma 6 (label: `2`, lines 125–241) | `Papers.arxiv_1810_04372.parallel_edges_or_merge`, `Papers.arxiv_1810_04372.parallel_edges_or_merge_of_isAppropriatelyLabelled` | Holds on general multigraphs for disjoint cycles |
| Corollary 7 (label: `3`, lines 243–267) | `Papers.arxiv_1810_04372.merge_or_complete_cross_edges` | Holds on general multigraphs for disjoint cycles |
| Definition 8: $I_C$, $P_C$, blue-/red-/color-domination (figure label: `fig23`, lines 269–286) | `Papers.arxiv_1810_04372.ColorDominates`, `Papers.arxiv_1810_04372.DominatesWithColor`, `Papers.arxiv_1810_04372.BlueDominates`, `Papers.arxiv_1810_04372.RedDominates`, `Graph.Walk.oddSubscriptSet`, `Graph.Walk.evenSubscriptSet` | Matches all six bullet conditions of Definition 8 |
| Digraph preliminaries & tournament characterization (line 288) | `Papers.arxiv_1810_04372.IsSymmetricArc`, `Papers.arxiv_1810_04372.IsAsymmetricArc`, `Papers.arxiv_1810_04372.IsQuasiTransitive`, `Papers.arxiv_1810_04372.IsLocalTournament`, `Papers.arxiv_1810_04372.isTournament_iff_isQuasiTransitive_and_isLocalTournament` | Explicit `Preconnected` (see `## Formalization Notes` §1.3) |
| Theorem 9 (lines 291–390) | `Papers.arxiv_1810_04372.hasAlternatingHamiltonianCycle_iff_isColorConnected_and_hasAlternatingCycleFactor` | Proved under standard Lean axioms for `[G.Simple]` (simple-graph counterpart of Theorem 3; see `## Formalization Notes` §1.1) |
| Pairwise cycle-merging & domination dichotomy (lines 297–345) | `Papers.arxiv_1810_04372.merge_or_colorDominates_of_adj_cycles` | Covers Cases 1, 2, 3, 3.1, and 3.2 of Theorem 9 on `[G.Loopless]` |
| Auxiliary digraph $D_{G_C}^*$, Cases 3.2.1–3.2.2 & contradiction (lines 347–389) | `Papers.arxiv_1810_04372.cycleDominationDigraph`, `Papers.arxiv_1810_04372.exists_merge_three_of_colorDominates_cycle`, `Papers.arxiv_1810_04372.false_of_min_factor_ge_two` | Proves `IsOriented`, `IsQuasiTransitive`, `IsLocalTournament`, `Preconnected`, `IsAcyclic`, and universal-dominator contradiction |
| $2$-$\mathcal{NM}$-closed counterexample & infinite family, Figures 19–20 (lines 67, 100, 392–399) | `Papers.arxiv_1810_04372.nmClosedGraph`, `Papers.arxiv_1810_04372.nmClosedColoring`, `Papers.arxiv_1810_04372.nmClosedGraph_two_two_counterexample`, `Papers.arxiv_1810_04372.exists_infinite_nmClosed_counterexamples` | Simple graphs of size $2k + 2m$ for all $k, m \ge 2$ |
