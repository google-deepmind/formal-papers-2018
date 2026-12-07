# The $Q_2$-Free Process in the Hypercube (`arXiv:1804.09029v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Robert Johnson and Trevor Pinto, *The $Q_2$-free process in the hypercube*, `arXiv:1804.09029v2`.

## Formalization Notes

Source checked: `main.tex` (J. Robert Johnson and Trevor Pinto, *The $Q_2$-free process in the hypercube*, `arXiv:1804.09029v2`, *The Electronic Journal of Combinatorics*, DOI `10.37236/8864`).

All main theorems of the paper hold as stated; two local algebraic/exponent slips in intermediate proof estimates are documented below together with Lean counterexamples on the paper's exact expressions and amended bounds proved under standard Lean axioms.

### 1. Sign slip in the outer-box tail estimate (Section 2, line 136)

- **Source location**: `main.tex`, Section 2, proof of Theorem 3, line 136.
- **Note**: When $\max\{x, y\} > d^{-1/4}$, the text states that both $f(x, y, d) = (1 - x^3)^{d-1}(1 - y^3)^{d-1}$ and $g(x, y, d) = (1 - x^3 - y^3 + x^2 y^2 \min\{x, y\})^{d-2}(1 - (\max\{x, y\})^2)$ are at most $\exp(d^{-1/4})$ and deduces a contribution of $o(d^{-2/3})$. Since $d^{-1/4} > 0$, $\exp(d^{-1/4}) > 1$ does not decay as $d \to \infty$ (the intended bound is $\exp(-d^{1/4})$ or $\exp(-(d - 1) d^{-3/4})$).
- **Counterexample (`Papers.arxiv_1804_09029.one_lt_exp_rpow_neg_one_fourth_two`)**: At $d = 2$, $\exp(2^{-1/4}) > 1$.
- **Amended statement (`Papers.arxiv_1804_09029.abs_hypercubeIncidentPairGoodProb_sub_sq_le`)**: For $\max\{x, y\} \ge d^{-1/4}$ and $d \ge 2$, both $f(x, y, d)$ and $g(x, y, d)$ lie in $[0, (1 - d^{-3/4})^{d-1}]$, and $(1 - d^{-3/4})^{d-1} \le \exp(-(d - 1) d^{-3/4}) \le 48 d^{-3/4}$, yielding $\lvert r_d - p_d^2 \rvert \le 99 d^{-3/4} = o(d^{-2/3})$.

### 2. Constant factor in the exponential isolation lower bound (Section 3, lines 208–209)

- **Source location**: `main.tex`, Section 3, lines 208–209.
- **Note**: Staged `arXiv:1804.09029v2` writes
  $$\frac{\binom{d 2^{d-1} - 2d}{j}}{\binom{d 2^{d-1}}{j}} \ge \left(1 - \frac{j + d}{d 2^{d-1}}\right)^{2d - 1} \ge \exp\left(-\frac{j + d}{2^{d-2}}\right).$$
  Using $1 - z \ge e^{-2z}$ on $z = (j + d) / (d 2^{d-1}) \in [0, 1/2]$ yields an extra factor of $2$ in the exponent:
  $$\left(1 - \frac{j + d}{d 2^{d-1}}\right)^{2d - 1} \ge \exp\left(-2(2d - 1) \frac{j + d}{d 2^{d-1}}\right) = \exp\left(-\frac{2d - 1}{d} \frac{j + d}{2^{d-2}}\right).$$
  Writing $\exp(-(j + d) / 2^{d-2})$ omits that factor of $2$, so the stated inequality holds in the initial regime $j + d \le 2^{d-2}$ (and in the unshifted form $(1 - j/(d 2^{d-1}))^{2d-1} \ge \exp(-j / 2^{d-2})$ for $j \le 2^{d-2}$) but fails once $(j + d)/(d 2^{d-1})$ is bounded away from $0$.
- **Counterexamples (`Papers.arxiv_1804_09029.pow_one_sub_div_lt_exp_neg_div_v2_four_four` and `pow_one_sub_div_lt_exp_neg_div_four_eight`)**: At $d = 4$ and $j = 4$ (so $j + d = 8$, matching the unshifted $j = 8$ witness),
  $$\left(1 - \frac{4 + 4}{4 \cdot 2^3}\right)^{2 \cdot 4 - 1} = \left(\frac{3}{4}\right)^7 = \frac{2187}{16384} < e^{-2} = \exp\left(-\frac{4 + 4}{2^{4-2}}\right).$$
- **Amended statements (`choose_sub_div_choose_le_pow_one_sub_div`, `pow_one_sub_div_sub_le_choose_sub_div_choose`, `exp_neg_div_le_pow_one_sub_div_of_le_two_pow`, and `exp_neg_two_mul_div_le_pow_one_sub_div`)**: For $d \ge 2$ and $j \le 2^{d-2}$, $(1 - j / (d 2^{d-1}))^{2d-1} \ge \exp(-j / 2^{d-2})$; across the full range $2j \le d 2^{d-1}$ ($d \ge 1$), $(1 - j / (d 2^{d-1}))^{2d-1} \ge \exp(-2j / 2^{d-2}) = \exp(-j / 2^{d-3})$ (and likewise with $j + d$ replacing $j$ whenever $2(j + d) \le d 2^{d-1}$), giving $\exp(-\Theta(d))$ (specifically $\exp(-4 c d)$ for $j \le c d 2^{d-1}$, $c \le 1/2$), which still keeps $d 2^{d-1} \exp(-4 c d) \to \infty$ whenever $4 c < \ln 2$.

## Source & Attribution

- **Title**: *The $Q_2$-Free Process in the Hypercube*
- **Author(s)**: J. Robert Johnson, Trevor Pinto
- **Copyright**: Copyright © 2020 J. Robert Johnson, Trevor Pinto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1804.09029 (`arXiv:1804.09029v2`); DOI: https://doi.org/10.37236/8864; *The Electronic Journal of Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and lemma in `Papers.arxiv_1804_09029` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- The paper's main theorems—the global edge lower bound $M > c d^{2/3} 2^d$ with high probability (Theorem 2, proved unconditionally for all $c < 3/8$ and hence for all $c < e^{-1}$) and the local vertex-degree lower bound $\deg(v) \ge c d^{2/3}$ with high probability (Theorem 3, proved unconditionally for all $c < 3/4$ for a fixed vertex sequence, a uniformly random vertex, and $(1 - \varepsilon) 2^d$ vertices simultaneously)—are proved without gaps.
- The differential-equations heuristic, Conjecture 4, Question 5, and the open questions from Section 4 are formalized faithfully: exact ODE derivatives, deterministic step-$i$ sandwiches, hypergeometric and exponential isolation bounds for $\mathbb{P}(Y_{uv}(i(j)) = 0)$, the $Q_2$-free $2$-colouring of $E(Q_d)$, and isometric-subgraph separations are proved unconditionally, while Conjecture 4 / Question 5 and Questions 6–7 are stated as explicit `Prop` definitions with conditional corollaries proved under standard Lean axioms.

## Module Map

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1804_09029/HypercubeSquares.lean` | Sections 1–2 | Coordinate flips, incident edges, classification of $Q_2$ copies in $Q_d$, copy-neighborhood overlap bound $\le 9d^2$, local good-edge criterion, and incident-pair $5$-edge block decomposition |
| `Papers/arxiv_1804_09029/HypercubePaths.lean` | Sections 3–4 | $3$-path open-edge characterization, open-pair path counts $W, X, Y$, exact open-edge removal identity, isolation vanishing, $2d - 1$ incident-edge count, and $Q_2$-free $2$-colouring of $E(Q_d)$ |
| `Papers/arxiv_1804_09029/IntegralEstimates.lean` | Sections 2–3 | Uniform-measure bridges on $[0, 1]$, single-edge and incident-pair good-edge probability integrals, covariance decay $d^{2/3}(r_d - p_d^2) \to 0$, and heuristic ODE solutions |
| `Papers/arxiv_1804_09029/EdgeLowerBound.lean` | Section 2 (Theorem 2) | Global edge-count lower bound $M > c d^{2/3} 2^d$ w.h.p. ($c < 3/8$ and $c < e^{-1}$), $A = \Theta(d^{2/3} 2^{d-1})$ concentration window, and prefix accepted-count lower bound |
| `Papers/arxiv_1804_09029/DegreeLowerBound.lean` | Sections 1, 2 (Theorem 3), 4 | Exact vertex good-edge moments, variance bound $o(d^{4/3})$, random-vertex degree lower bound $\deg(v) \ge c d^{2/3}$ w.h.p. ($c < 3/4$), and almost-all-vertices degree lower bound |
| `Papers/arxiv_1804_09029/Heuristic.lean` | Sections 3–4 | Heuristic rescaled-step sandwich, Conjecture 4 / Question 5 and conditional consequences, unconstrained prefix $H(j)$ isolation bounds, isometric subgraphs of $Q_d$, and Questions 6–7 |
| `## Formalization Notes` | Sections 2–3 | Two local expression discrepancies in `main.tex` with Lean counterexamples and amended bounds |

## Key Formalized Results

- **Global edge lower bound (`EdgeLowerBound.lean`)**:
  - `Papers.arxiv_1804_09029.tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_inv_exp_one`: for every $c < e^{-1}$, $\mathbb{P}(|E(G_M)| > c d^{2/3} 2^d) \to 1$ as $d \to \infty$ (and `tendsto_hypercubeFreeProcess_ncard_edgeSet_gt_of_lt_three_eighths` extends this to all $c < 3/8$).
  - `Papers.arxiv_1804_09029.exists_pos_tendsto_hypercubeFreeProcess_ncard_edgeSet_gt`: existential form of Theorem 2.
  - `Papers.arxiv_1804_09029.tendsto_hypercubeFreeProcess_acceptedCount_prefix_gt`: at least $c d^{2/3} 2^d$ edges are accepted among the first $\lfloor d^{2/3} 2^{d-1} \rfloor$ edges inspected.
- **Vertex degree lower bounds (`DegreeLowerBound.lean`)**:
  - `Papers.arxiv_1804_09029.tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_three_fourths`: for a jointly random $(G_M, v)$ with $v$ uniform in $\{0, 1\}^d$, $\mathbb{P}(\deg_{G_M}(v) \ge c d^{2/3}) \to 1$ for every $c < 3/4$ (Theorem 3, with `tendsto_freeProcessLaw_prod_ncard_neighborSet_ge_of_lt_inv_exp_one` specializing to $c < e^{-1}$).
  - `Papers.arxiv_1804_09029.tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_three_fourths`: for every $\varepsilon > 0$ and $c < 3/4$, at least $(1 - \varepsilon) 2^d$ vertices of $G_M$ have degree at least $c d^{2/3}$ with high probability (and `tendsto_freeProcessLaw_most_ncard_neighborSet_ge_of_lt_inv_exp_one` for $c < e^{-1}$).
- **Heuristic, isolation bounds, and isometric subgraphs (`Heuristic.lean`, `HypercubePaths.lean`)**:
  - `Papers.arxiv_1804_09029.ncard_openEdgeSet_sup_fromEdgeSet_add_hypercubePathY`: adjoining an open edge $e$ removes exactly $Y_G(e) + 1$ open edges.
  - `Papers.arxiv_1804_09029.HypercubeQ2FreeProcessEdgeOrderConjecture` and `Papers.arxiv_1804_09029.tendsto_ncard_edgeSet_gt_of_hypercubeQ2FreeProcessEdgeOrderConjecture`.
  - `Papers.arxiv_1804_09029.choose_sub_two_mul_div_choose_le_prob_hypercubePathY_eq_zero`, `pow_one_sub_div_sub_le_choose_sub_div_choose`, and `exp_neg_two_mul_div_le_pow_one_sub_div`.
  - `Papers.arxiv_1804_09029.hypercubeSquareFreeEdgeColoring` and `Papers.arxiv_1804_09029.free_hypercubeGraph_two_fromEdgeSet_hypercubeSquareFreeEdgeColoring`: explicit $Q_2$-free $2$-colouring of $E(Q_d)$.
  - `Papers.arxiv_1804_09029.isIsometricSubcubeSubgraph_hypercubeGraph_two_iff` and `Papers.arxiv_1804_09029.exists_not_free_and_not_isIsometricSubcubeSubgraph_pathFour`.
