# Mining Maximal Induced Bicliques using Odd Cycle Transversals (`arXiv:1810.11421v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Kyle Kloster, Blair D. Sullivan, and Andrew van der Poel**, *"Mining Maximal Induced Bicliques using Odd Cycle Transversals"* (`arXiv:1810.11421v2`).

All definitions, algorithms (instrumented with `Cslib.Algorithms.Lean.TimeM`), theorems, counterexamples, and repairs live in `namespace Papers.arxiv_1810_11421` (under `Papers/arxiv_1810_11421/`) and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to proving every valid compiled result of the paper — including `LexMIB` correctness and $O(M n^4)$ complexity, the Figure 1 counterexample to original `Dias`, Appendix C `MCB` correctness and complexity, Appendix A's extremal bipartite family for `iMBEA`, and `OCT-MIB` soundness, $O(M n)$ space, $O(M m n n_O^2 I_O)$ time, and completeness outside $O \times O$ — this formalization establishes a sharp order-independent counterexample to literal `OCT-MIB` completeness (Theorem 5.1) on maximal induced bicliques wholly contained inside the odd cycle transversal $O$, and proves a minimal complexity-preserving repair (`octmibRepaired`) that enumerates all maximal induced bicliques in the exact same asymptotic space and time bounds (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Mining Maximal Induced Bicliques using Odd Cycle Transversals*
- **Author(s)**: Kyle Kloster, Blair D. Sullivan, Andrew van der Poel
- **Copyright**: Copyright © 2018 Kyle Kloster, Blair D. Sullivan, Andrew van der Poel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.11421v2 (`arXiv:1810.11421v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Completeness of Literal `OCT-MIB` on $O$-Internal Bicliques (Theorem 5.1, `arXiv:1810.11421v2`)

In `arXiv:1810.11421v2`, Theorem 5.1 states that `OCT-MIB` (Algorithm 2 / Appendix B.1) enumerates all maximal induced bicliques of $G$. In the proof (Appendix B.2), when expanding a blueprint $P^*$ with a vertex $a_{k-1}^O \in A \cap O$ produces a vertex in $IF_O'$ or $CC_O'$ that blocks near-maximality, the argument replaces $P^*$ by an assumed sibling blueprint $Q^+$ in the same bag obtained by moving vertices from $IF_O'$ into $IF_I'$ and from $CC_O'$ into $CC_I'$.

While this transfer holds whenever at least one side of the biclique intersects $L \cup R$, it can fail when **both** sides lie entirely inside the odd cycle transversal $O$ ($A \subseteq O$ and $B \subseteq O$). Specifically:

1. **Exact completeness boundary of literal `OCT-MIB`:** `Papers.arxiv_1810_11421.octmib_complete_of_not_both_subset_oct` proves unconditionally that literal `octmib` enumerates every maximal induced biclique $A \times B$ of $G$ satisfying $\neg (A \subseteq O \land B \subseteq O)$, across all graphs, valid OCT decompositions, and vertex orderings.
2. **All-orderings counterexample to literal `OCT-MIB`:** `Papers.arxiv_1810_11421.octmib_not_complete_all_orders` proves under standard Lean axioms that on the 24-vertex graph `Papers.arxiv_1810_11421.octCex24Graph` with OCT decomposition `Papers.arxiv_1810_11421.octCex24Decomp` — verified to be connected (`octCex24Graph_connected`), non-bipartite (`octCex24Graph_not_bipartite`), and isolate-free (`octCex24Graph_hasNoIsolates`) — literal `octmib` omits the genuine maximal induced biclique `s(octCex24A, octCex24B)` (`{0, 1, 2} × {3, 4, 5} ⊆ O × O`, verified in `octCex24_target_isMIB` and `octCex24_target_subset_oct`) for **every** choice of duplicate-free lists `(ls, rs, os)` representing `(L, R, O)` and **every** vertex ordering function `ordS`. For every starting vertex $v \in A$ (and symmetrically $v \in B$), round 1 and round 3 initial blueprints containing $B$ are pruned during initialization, leaving only a round 2 blueprint with $IF_I = \overline{N}_L(v)$ and $CC_I = B \cup \{e_v\}$; expanding by any second vertex $w \in A \setminus \{v\}$ drops $e_v$ and exposes a vertex $z \in IF_O' \subseteq R$ completely connected to $B$ and independent from $IF_I'$, pruning the branch while no sibling blueprint with $IF_I \subseteq R$ survives.
3. **Complexity-preserving repair (`octmibRepaired`):** `Papers.arxiv_1810_11421.octmibRepaired` resolves this omission without changing the asymptotic complexity: for each maximal independent set $S$ of $O$ (already enumerated once by Tsukiyama's algorithm), it additionally runs `mcbRun` on $(S, O \setminus S)$ and filters the resulting maximal crossing bicliques for global maximality in $G$ (`octInternalPhase` / `octRunAllInternal`). We prove:
   - Exact soundness and completeness for **all** maximal induced bicliques: `Papers.arxiv_1810_11421.octmibRepaired_correct` (and `octmibRepaired_finds_counterexample` on `octCex24Graph`).
   - Unchanged space bound $2 M$ blueprints ($O(M n)$ space): `Papers.arxiv_1810_11421.octmibRepaired_space_bound`.
   - Unchanged asymptotic time bound $\le 26 M m n (n_O + 1)^2 I_O$ with $I_O \le 3^{n_O / 3}$ ($O(M m n n_O^2 I_O)$ time): `Papers.arxiv_1810_11421.octmibRepaired_time_bound`.
   - Joint non-vacuity on `octCex24Graph` simultaneously exhibiting all standing hypotheses, omission by `octmib`, and recovery by `octmibRepaired`: `Papers.arxiv_1810_11421.octmibRepaired_nonvacuity_witness`.

### Isolate-Free Hypothesis for `OCT-MIB` Complexity (Theorem 5.2, `arXiv:1810.11421v2`)

In the proof of Theorem 5.2 (Appendix B.2), the paper explicitly notes that $G$ has no isolated vertices so that $n_L, n_R = O(m)$, although this hypothesis is left implicit in the theorem statement itself. In the Lean formalization, `Papers.arxiv_1810_11421.octmib_time_bound` and `Papers.arxiv_1810_11421.octmibRepaired_time_bound` state this assumption explicitly via `HasNoIsolates G`, and write $(n_O + 1)^2$ in place of $n_O^2$ so that the bound also holds uniformly when $n_O = 0$ (bipartite graphs).

## Source-to-Lean Correspondence

| Source item (`arXiv:1810.11421v2`) | Lean declaration(s) (`Papers.arxiv_1810_11421.*`) | Module | Notes |
| :--- | :--- | :--- | :--- |
| §2.2 Neighborhoods $\mathcal{I}(S)$, $\mathcal{C}(S)$ | `indepFrom`, `commonNeigh`, `commonNeigh_eq_commonNeighborhood` | `Defs.lean` | Bridged to `CslibFrontier`'s `SimpleGraph.commonNeighborhood` |
| §2.2 MIS, MIB, MCB & Problems `MIBE`, `MCBE` | `IsMaximalIndepIn`, `IsInducedBiclique`, `IsMaximalInducedBiclique`, `mibSet`, `mibCount`, `IsCrossingBiclique`, `IsMaximalCrossingBiclique`, `mcbFinset`, `mcbCount` | `Defs.lean` | Includes exact characterizations `isMaximalInducedBiclique_iff`, `isMaximalCrossingBiclique_iff` |
| §2.2 OCT decomposition $G[L,R,O]$ | `OctDecomposition`, `OctDecomposition.isOddCycleTransversal`, `OctDecomposition.isBipartiteWith_induce` | `Defs.lean` | Bridged to `CslibFrontier`'s `SimpleGraph.IsOddCycleTransversal` |
| §5 Moon–Moser bound $I_O \le 3^{n_O / 3}$ | `card_maximalIndepFinsetsIn_pow_three_le`, `card_maximalIndepFinsetsIn_le_rpow`, `three_rpow_div_three_le_of_le_three_log` | `Defs.lean` | Unconditional proof on finite graphs |
| Appendix B.2 Arboricity $O(n_O)$ of $G[R' \cup O']$ | `exists_starForest_cover_of_indep_union` | `Defs.lean` | Star-forest cover by $\le \lvert O' \rvert$ acyclic subgraphs |
| §3 Algorithm 1 (`Dias`) | `leastBiclique`, `leastBicliqueOfGraph`, `leastBiclique_spec`, `leastBiclique_time_le`, `dias`, `dias_mem_of_closed` | `LeastBiclique.lean`, `DiasLexMIB.lean` | Uses `enqueueUnseen` ($B' \notin \text{seen}$) |
| §3 Figure 1 (Counterexample to `Dias`) | `diasCounterexampleGraph`, `diasCounterexampleGraph_target_isMIB`, `dias_misses_counterexample`, `lexMIB_finds_counterexample` | `DiasCounterexample.lean` | Proves `Dias` omits `{1, 3} × {5}` and `LexMIB` finds it |
| §3.1 Modified `Dias` (`LexMIB`) | `lexMIB`, `lexMIB_sound`, `lexMIB_complete`, `lexMIB_sorted`, `lexMIB_length`, `lexMIB_time_bound` | `DiasLexMIB.lean` | Full soundness, completeness, lex order, and $\le 3 M (n+1)^4$ ticks |
| Tsukiyama `MIS` subroutine (§4.1, Appendix B.1, Appendix C) | `tsukiyamaMIS`, `tsukiyamaMIS_mem_iff`, `tsukiyamaMIS_nodup`, `tsukiyamaMIS_length`, `tsukiyamaMIS_time_le`, `tsukiyamaMIS_time_le_indepPrefix` | `Tsukiyama.lean` | `TimeM`-instrumented MIS enumeration |
| Appendix C `MCB` correctness (Theorem C.1) | `MCBBlueprint`, `MCBBag`, `mcbRun`, `mcbRun_mem_iff`, `mcbRun_nodup`, `mcbRun_length`, `mcb_nonvacuity_witness` | `MCBDefs.lean`, `MCB.lean` | Exact characterization of `MCB` output |
| Appendix C `MCB` complexity (Theorem C.2) | `mcbRun_peakBlueprints_le`, `mcbRun_totalExpansions_le`, `mcbRun_time_le`, `mcbRun_time_le_indepPrefix` | `MCB.lean` | $O(M \lvert X \rvert \lvert Y \rvert m)$ time, $\le M$ peak blueprints |
| §4–5 & Appendix B Blueprint & `OCT-MIB` (Algorithm 2) | `OctBlueprint`, `OctBag`, `octBipartitePhase`, `octRunForMIS`, `octRunAllMIS`, `octmib`, `octmib_sound`, `octmib_complete_bipartite`, `octmib_complete_of_oct_singleton`, `octmib_nonvacuity_witness` | `OctMIBDefs.lean`, `OctMIBWorklist.lean`, `OctMIB.lean` | Literal Appendix B `OCT-MIB` |
| §5 Theorem 5.2 (`OCT-MIB` complexity) | `octmib_space_bound`, `octmib_time_bound` | `OctMIB.lean` | $\le 2 M$ peak blueprints; $\le 22 M m n (n_O + 1)^2 I_O$ ticks under `HasNoIsolates G`, $I_O \le 3^{n_O / 3}$ |
| §5 Theorem 5.1 (`OCT-MIB` completeness) | `octmib_complete_of_not_both_subset_oct`, `octmib_not_complete_all_orders`, `octmibRepaired`, `octmibRepaired_correct`, `octmibRepaired_space_bound`, `octmibRepaired_time_bound`, `octmibRepaired_finds_counterexample`, `octmibRepaired_nonvacuity_witness` | `OctMIBComplete.lean`, `OctMIBCounterexample.lean`, `OctMIBRepair.lean` | Exact boundary outside $O \times O$, all-orderings counterexample on $O \times O$, and complexity-preserving repair (see `## Formalization Notes`) |
| Appendix A Extremal case for Zhang et al. (Figure 5) | `mbeaExtremalGraph`, `mbeaExtremalGraph_isBipartiteWith`, `mibCount_mbeaExtremalGraph`, `imbeaExpansionLeaves`, `imbeaExpansionLeaves_pruned_by_zero`, `card_imbeaExpansionLeaves`, `imbeaExpansionLeaves_omega_bound`, `fig5_mbea_witness` | `ImbeaExtremal.lean` | Exact $\mathcal{B} = k + 1$ for $k \ge 2$, $\frac{(k-2)(k-1)}{2}$ pruned leaves, $\Omega(\mathcal{B} n)$ for $k \ge 4$, and Figure 5 ($k = 4$) witness |

## Upstream Dependencies

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Bipartite`, `SimpleGraph.Clique`, `SimpleGraph.Acyclic`, `SimpleGraph.DegreeSum`, `Sym2`, `Real.rpow`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` for exact cost-instrumented algorithm definitions and runtime bounds.
- **`CslibFrontier`**: `CslibFrontier.Foundations.Combinatorics.SimpleGraph.CommonNeighborhood` (`SimpleGraph.commonNeighborhood`) and `CslibFrontier.Foundations.Combinatorics.SimpleGraph.OddCycleTransversal` (`SimpleGraph.IsOddCycleTransversal`).
