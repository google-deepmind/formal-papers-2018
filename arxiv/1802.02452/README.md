# Some Properties of Fibonacci-Sum Set-Graphs (`arXiv:1802.02452v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eunice Gogo Mphako-Banda, Johan Kok, and Sudev Naduvath, *Some Properties of Fibonacci-Sum Set-Graphs* (`arXiv:1802.02452v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: Eunice Gogo Mphako-Banda, Johan Kok, and Sudev Naduvath, *Some Properties of Fibonacci-Sum Set-Graphs*, `arXiv:1802.02452v1` (`main.tex`).

Two statements in Section 2 require minor boundary or bound adjustments when formalized over all positive integers; both are accompanied by compiling counterexamples and amended statements in `Papers.arxiv_1802_02452`.

### 1. Inclusive Right Endpoint in Theorem 2.5 (`main.tex:281-290`)

- **Source statement**: For integers $n \ge 1$ and $k \ge 2$ satisfying $f_k \le n \le f_{k+1}$, Theorem 2.5 states that the top vertex $v_{2^n-1, 1} \mapsto A^{(n)}$ has loop count
  $$l(v_{2^n-1, 1}) = \begin{cases} n + \frac{f_k+1}{2} - \frac{\lfloor 4(k+1)/3 \rfloor}{2}, & \text{if } n \le \frac{f_{k+2}}{2}, \\ 2n + \frac{f_k+1}{2} - \frac{\lfloor 4(k+1)/3 \rfloor}{2} - \left\lceil \frac{f_{k+2}-1}{2} \right\rceil, & \text{if } n > \frac{f_{k+2}}{2}. \end{cases}$$
- **Note**: The partition of positive integers into Fibonacci intervals is half-open, $f_k \le n < f_{k+1}$. At the inclusive upper endpoint $n = f_{k+1}$ ($k \ge 2$), $n > f_{k+2}/2$ holds and the second branch evaluates to $l(v_{2^n-1, 1}) + 1$ rather than $l(v_{2^n-1, 1})$. Concretely, at $n = 2$ and $k = 2$, we have $f_2 = 1 \le 2 \le 2 = f_3$ and $2 > f_4 / 2 = 3/2$, where the formula evaluates to $2$ while $l(v_{3, 1}) = \varepsilon(G^F_2) = 1$.
- **Formalization**:
  - Counterexample at $n = 2, k = 2$: `Papers.arxiv_1802_02452.theorem2_5_boundary_counterexample` (`Papers/arxiv_1802_02452/LoopsAndEulerian.lean`).
  - Amended statement on $f_k \le n < f_{k+1}$ ($n \ge 1, k \ge 2$): `Papers.arxiv_1802_02452.theorem2_5_closed_form` (`Papers/arxiv_1802_02452/LoopsAndEulerian.lean`).

### 2. Upper Bound on $\varepsilon(G^{F^\backepsilon}_{A^{(n)}})$ in Proposition 2.9 (`main.tex:373-384`)

- **Source statement**: Proposition 2.9 states that for all $n \ge 1$, the popped Fibonacci-sum set-graph $G^{F^\backepsilon}_{A^{(n)}}$ satisfies
  $$\varepsilon(G^{F^\backepsilon}_{A^{(n)}}) \le (2^n - 2) + \sum_{u \in N(v_{2^n-1, 1})} \epsilon(v_{2^n-1, 1}, u).$$
- **Note**: The proof (`main.tex:383`) observes that every edge $v_{s,i} v_{t,j}$ between vertices distinct from $v_{2^n-1, 1}$ induces two edges incident to $v_{2^n-1, 1}$, namely $v_{2^n-1, 1} v_{s,i}$ and $v_{2^n-1, 1} v_{t,j}$. However, distinct edges among non-top vertices can induce the same edges incident to $v_{2^n-1, 1}$, so the assignment is not injective. While the bound holds for $n = 1$ ($0 \le 0$), $n = 2$ ($3 < 4$), and $n = 3$ ($18 \le 18$), it fails at $n = 4$: the simple graph $G^{F^\backepsilon}_{A^{(4)}}$ on $15$ vertices has $92$ edges, whereas
  $$(2^4 - 2) + \sum_{u \in N(v_{15, 1})} \epsilon(v_{15, 1}, u) = 14 + 2\,\varepsilon(G^F_4)\,(2^3 - 1) = 14 + 2 \cdot 3 \cdot 7 = 56 < 92.$$
- **Formalization**:
  - Exact formula $\sum_{u \in N(v_{2^n-1, 1})} \epsilon(v_{2^n-1, 1}, u) = 2\,\varepsilon(G^F_n)\,(2^{n-1} - 1)$ and small-case checks ($n = 1, 2, 3$): `Papers.arxiv_1802_02452.topVertexNonloopIncidentCount_eq` and `Papers.arxiv_1802_02452.prop2_9_small_cases` (`Papers/arxiv_1802_02452/PoppedGraph.lean`).
  - Counterexample at $n = 4$ ($92 > 56$): `Papers.arxiv_1802_02452.prop2_9_counterexample_four` (`Papers/arxiv_1802_02452/PoppedGraph.lean`).
  - General upper bound $\varepsilon(G^{F^\backepsilon}_{A^{(n)}}) \le \binom{2^n - 1}{2}$ for all $n \ge 0$: `Papers.arxiv_1802_02452.poppedFibonacciSumSetGraph_edgeCount_le` (`Papers/arxiv_1802_02452/PoppedGraph.lean`).

## Source & Attribution

- **Title**: *Some Properties of Fibonacci-Sum Set-Graphs*
- **Author(s)**: Eunice G Mphako-Banda, Johan Kok, Sudev Naduvath
- **Copyright**: Copyright © 2018 Eunice G Mphako-Banda, Johan Kok, Sudev Naduvath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.02452 (`arXiv:1802.02452v1`); arXiv math.GM (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in Sections 1–3 of `arXiv:1802.02452v1` under standard Lean axioms:

- **Graph constructions**: Fibonacci-sum graphs $G^F_n$ (`fibonacciSumGraph`), set-graphs $G_A$ (`setGraph`, Definition 2.1), Fibonacci-sum set-graphs $G^F_{A^{(n)}}$ as multigraphs permitting loops and parallel edges (`fibonacciSumSetGraph`, Definition 2.2), loop sequences (`loopSequence`, Definition 2.3), popped graphs $G^\backepsilon$ (`Graph.toSimpleGraph`, Definition 2.4), eared cliques and eared clique numbers $\omega_e(G)$ (`IsEaredClique`, `earedCliqueNum`), and set-graphs $G_{V(G)}$ of graphs (`graphSetGraph`).
- **Structural & Eulerian properties**: Absence of pendant vertices (`no_pendant_vertices`, Theorem 2.1), connectedness (`fibonacciSumSetGraph_connected`, Corollary 2.2), Hamiltonicity of $G^{F^\backepsilon}_{A^{(n)}}$ (`poppedFibonacciSumSetGraph_isHamiltonian`, Corollary 2.3), unique maximum-loop vertex $v_{2^n-1, 1} \mapsto A^{(n)}$ (`existsUnique_max_loop_vertex`, Lemma 2.4), closed-form loop count on $[f_k, f_{k+1})$ (Theorem 2.5), realization of $\mathcal{L}_n$ in the loop sequence (`loopSequence_contains_expectedLoopValues`, Theorem 2.6), evenness of all vertex degrees (`fibonacciSumSetGraph_even_degree`, `fibonacciSumSetGraph_isEven`, Theorem 2.7), and existence of Eulerian circuits (`fibonacciSumSetGraph_hasEulerianCircuit`, Corollary 2.8).
- **Order/edge comparisons, Proposition 2.9 & Section 3 invariants**: Vertex and edge count comparisons $\nu(G^F_n) \le \nu(G_{A^{(n)}}) = \nu(G^F_{A^{(n)}})$ and $\varepsilon(G^F_n) \le \varepsilon(G_{A^{(n)}}) \le \varepsilon(G^F_{A^{(n)}})$ with equality iff $n = 1$ (`main.tex:174`, `fibonacciSumSetGraph_edgeCount_eq`, `setGraph_edgeCount_le_fibonacciSumSetGraph_edgeCount`, `edgeCount_comparison_eq_iff`), exact non-loop incidence count at $v_{2^n-1, 1}$ and general $\binom{2^n - 1}{2}$ edge bound for $G^{F^\backepsilon}_{A^{(n)}}$ (Proposition 2.9), $2$-colorability and chromatic number $\chi(G^F_n) = 2$ for $n \ge 2$ (`fibonacciSumGraph_chromaticNumber`), non-$2$-colorability of $G^{F^\backepsilon}_{A^{(n)}}$ for $n \ge 2$ (`poppedFibonacciSumSetGraph_not_colorable_two`), and the eared clique identity $\omega_e(G) = \omega(G^\backepsilon)$ (`earedCliqueNum_eq_cliqueNum`).
- **Open questions and formalization notes**: The three open research problems posed in Section 3 (`Problem 1`–`Problem 3`) are open questions rather than claims. Two statement discrepancies in Theorem 2.5 and Proposition 2.9 are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_1802_02452/Defs.lean` — core definitions and basic combinatorial API.
- `Papers/arxiv_1802_02452/Connectivity.lean` — Theorem 2.1, Corollary 2.2, Corollary 2.3, and non-$2$-colorability of $G^{F^\backepsilon}_{A^{(n)}}$.
- `Papers/arxiv_1802_02452/LoopsAndEulerian.lean` — Lemma 2.4, Theorem 2.5 (with boundary counterexample), Theorem 2.6, Theorem 2.7, and Corollary 2.8.
- `Papers/arxiv_1802_02452/PoppedGraph.lean` — order/edge comparisons, Proposition 2.9 (with $n = 4$ counterexample and $\binom{2^n - 1}{2}$ bound), $\chi(G^F_n) = 2$, and $\omega_e(G) = \omega(G^\backepsilon)$.
- `README.md` (`## Formalization Notes`) — formalization notes and counterexamples for Theorem 2.5 and Proposition 2.9.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1802_02452`.

| Source Item | Location (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Fibonacci-sum graph $G^F_n$ | Section 1 (`line 118`) | `fibonacciSumGraph`, `fibSumGraphEdgeCount` |
| Set-graph $G_A$ | Definition 2.1 (`lines 126–128`) | `setGraph` |
| Fibonacci-sum set-graph $G^F_{A^{(n)}}$ | Definition 2.2 (`lines 170–172`) | `FibVertex`, `FibSetEdge`, `fibonacciSumSetGraph` |
| Order & edge comparisons | Section 2 (`line 174`) | `card_Icc_le_card_fibVertex`, `card_Icc_eq_card_fibVertex_iff`, `fibSumGraphEdgeCount_le_setGraph_edgeCount`, `fibSumGraphEdgeCount_le_popped_edgeCount`, `edgeCount_comparison_small`, `setGraph_edgeCount_le_popped_edgeCount_of_le_four`, `fibonacciSumSetGraph_edgeCount_eq`, `setGraph_edgeCount_le_fibonacciSumSetGraph_edgeCount`, `edgeCount_comparison_eq_iff` |
| No pendant vertices | Theorem 2.1 (`lines 238–253`) | `two_le_degree_fibonacciSumSetGraph`, `no_pendant_vertices` |
| Connectedness | Corollary 2.2 (`lines 257–259`) | `fibonacciSumSetGraph_connected` |
| Hamiltonicity | Corollary 2.3 (`lines 261–263`) | `poppedFibonacciSumSetGraph_isHamiltonian` |
| Unique maximum-loop vertex | Lemma 2.4 (`lines 265–270`) | `fibLoopCount_lt_of_ne_topFibVertex`, `existsUnique_max_loop_vertex` |
| Closed-form $l(v_{2^n-1, 1})$ | Theorem 2.5 (`lines 281–290`) | `theorem2_5_closed_form`, `theorem2_5_boundary_counterexample` |
| Loop sequence & $\mathcal{L}_n$ | Definition 2.3 (`lines 294–296`), Theorem 2.6 (`lines 300–311`) | `loopSequence`, `expectedLoopValues`, `loopSequence_contains_expectedLoopValues` |
| Even vertex degrees | Theorem 2.7 (`lines 313–322`) | `fibonacciSumSetGraph_degree_eq`, `fibonacciSumSetGraph_even_degree`, `fibonacciSumSetGraph_isEven` |
| Eulerianity | Corollary 2.8 (`lines 324–329`) | `fibonacciSumSetGraph_hasEulerianCircuit` |
| Popped graph $G^\backepsilon$ | Definition 2.4 (`lines 331–333`, labeled `Defn-2.3`) | `Graph.toSimpleGraph`, `poppedFibonacciSumSetGraph_adj_iff` |
| Edge bound on $G^{F^\backepsilon}_{A^{(n)}}$ | Proposition 2.9 (`lines 373–384`) | `topVertexNonloopIncidentCount_eq`, `prop2_9_small_cases`, `prop2_9_counterexample_four`, `poppedFibonacciSumSetGraph_edgeCount_le` |
| Chromatic number of $G^F_n$ | Section 3 (`line 390`) | `fibGreedyColor`, `fibonacciSumGraph_colorable_two`, `fibonacciSumGraph_chromaticNumber` |
| Non-$2$-colorability of $G^{F^\backepsilon}_{A^{(n)}}$ | Section 3 (`line 390`) | `poppedFibonacciSumSetGraph_not_colorable_two` |
| Eared clique number $\omega_e(G) = \omega(G^\backepsilon)$ | Section 3 (`line 392`) | `IsEaredClique`, `earedCliqueNum`, `earedCliqueNum_eq_cliqueNum` |
| Set-graph of a graph $G_{V(G)}$ | Section 3 (`line 408`) | `graphSetGraph` |
