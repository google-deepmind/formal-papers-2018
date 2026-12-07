# Formalization of `arXiv:1808.03157v3` — *The Ramsey number of books*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization of David Conlon, *"The Ramsey number of books"*, *Advances in Combinatorics* 2019:3, 12 pp. (published 30 October 2019, DOI: `10.19086/aic.10808`), [`arXiv:1808.03157v3`](https://arxiv.org/abs/1808.03157) (`Books.tex`, updated 23 October 2019, matching the published journal TeX source revising the initial August 2018 preprint).

All main theorems, preliminary lemmas, and concluding bounds in Sections 1, 2.2, 2.3, 3, and 4 — including Theorem 1, the local monochromatic $K_k$-extension theorem and its asymptotic optimality, Lemmas 1–4, Lemmas 6–9, and the multicolour and hypergraph lower bounds and disproofs in Section 4 — hold as stated and are proved unconditionally under standard Lean axioms.

One minor statement discrepancy in Subsection 2.1, Lemma 5 is recorded below together with a concrete counterexample on $K_{10, 10, 10}$ and both sharp amended formulations. It does not affect Section 3 or Theorem 1, because every application of Lemma 5 in Section 3 uses pairwise disjoint parts of an equitable vertex partition as the extension sets.

---

### 1. Overlapping Extension Sets vs. Set-Theoretic Union in Lemma 5

1. **Source location**: `Books.tex` (`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3, published 30 October 2019), Subsection 2.1, Lemma 5, lines 173–190:
   > For any $\delta > 0$ and any natural number $k$, there is $\eta > 0$ such that if $U_1, \dots, U_k$, $U_{k+1}, \dots, U_{k+\ell}$ are (not necessarily distinct) vertex sets with $(U_i, U_{i'})$ $\eta$-regular of density $d_{i,i'}$ for all $1 \leq i < i' \leq k$ and $1 \leq i \leq k < i' \leq k + \ell$ and $d_{i,i'} \geq \delta$ for all $1 \leq i < i' \leq k$, then there is a copy of $K_k$ with vertex $i$ in $U_i$ for each $1 \leq i \leq k$ which is contained in at least
   > $$\sum_{j=1}^\ell \left(\prod_{i=1}^k d_{i, k+j} - \delta\right) |U_{k+j}|$$
   > copies of $K_{k+1}$ with vertex $k+1$ in $\cup_{j=1}^\ell U_{k+j}$.

2. **Explanation of discrepancy**:
   The clause "(not necessarily distinct) vertex sets" is needed in Section 3 for the spine sets $U_1, \dots, U_k$ (for instance $U_1 = \dots = U_k = W_a$ on lines 257 and 265, and not-necessarily-distinct $W_{d_1}, \dots, W_{d_k}$ on line 291), but Lemma 5 applies it uniformly to $U_1, \dots, U_k, U_{k+1}, \dots, U_{k+\ell}$. In the proof (lines 182–188), $(k+1)$-cliques are summed across $j = 1, \dots, \ell$. When the extension sets $U_{k+1}, \dots, U_{k+\ell}$ overlap (for example $U_{k+1} = U_{k+2}$), a common neighbour $v$ belonging to multiple sets $U_{k+j}$ contributes once per index $j$ to the sum $\sum_{j=1}^\ell (\prod_{i=1}^k d_{i, k+j} - \delta) |U_{k+j}|$, whereas it yields only a single $(k+1)$-clique with $(k+1)$-st vertex in the set-theoretic union $\bigcup_{j=1}^\ell U_{k+j}$.

   Concretely, let $G = K_{10, 10, 10}$ (`SimpleGraph.completeEquipartiteGraph 3 10` on $30$ vertices), $k = 2$, $\ell = 2$, and $\delta = 1 / 4$. Take $U_1, U_2$ to be the first two parts of $K_{10, 10, 10}$ (disjoint sets of size $10$) and take $U_3 = U_4$ to be the third part of size $10$. For every $\eta > 0$, every bipartite pair $(U_i, U_{i'})$ with $1 \le i < i' \le 2$ or $1 \le i \le 2 < i' \le 4$ is complete of edge density $1 \ge 1 / 4$ and is $\eta$-regular. However, $\bigcup_{j=1}^2 U_{2+j} = U_3$ has cardinality $10$, so every copy of $K_2$ across $(U_1, U_2)$ extends to at most $10$ copies of $K_3$ with third vertex in $U_3 \cup U_4$, whereas
   $$\sum_{j=1}^2 \left(\prod_{i=1}^2 d(U_i, U_{2+j}) - \frac{1}{4}\right) |U_{2+j}| = 2 \cdot \frac{3}{4} \cdot 10 = 15 > 10.$$

3. **Compiling Lean counterexamples (`Papers/arxiv_1808_03157/CountingLemmas.lean`)**:
   - `Papers.arxiv_1808_03157.completeEquipartiteGraph_three_ten_extensions_counterexample`: verifies on `SimpleGraph.completeEquipartiteGraph 3 10` with $k = 2$, $\ell = 2$, $\delta = 1 / 4$, nonempty disjoint spine parts $U_0, U_1$ of size $10$, and repeated nonempty extension parts $W_0 = W_1$ of size $10$ that all regularity and density hypotheses hold for every $\eta > 0$, while no $x \in \mathrm{partiteCliques}\,G\,U$ has at least $15$ extensions in $W_0 \cup W_1$.
   - `Papers.arxiv_1808_03157.not_exists_eta_cliqueExtensions_union_without_disjoint`: refutes the existence of any $\eta > 0$ satisfying the set-union extension lower bound when pairwise disjointness of the extension sets $W_1, \dots, W_\ell$ is omitted.

4. **Sharp amended statements (`Papers/arxiv_1808_03157/CountingLemmas.lean`)**:
   - **Pairwise-disjoint extension union bound** (`Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge` and, for $k \ge 2$, `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_extensions_biUnion_ge_of_two_le`): assumes $W_1, \dots, W_\ell$ are pairwise disjoint while leaving $U_1, \dots, U_k$ unrestricted (not necessarily distinct or disjoint), yielding at least $\sum_{j=1}^\ell (\prod_{i=1}^k d(U_i, W_j) - \delta) |W_j|$ extensions in $\bigcup_{j=1}^\ell W_j$. In all five applications of Lemma 5 in Section 3 (lines 257, 265, 278, 286, and 292), the extension sets are distinct parts of an equitable vertex partition and therefore pairwise disjoint.
   - **Indexed multiplicity sum bound** (`Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge` and, for $k \ge 2$, `Papers.arxiv_1808_03157.exists_eta_exists_partiteClique_sum_extensions_ge_of_two_le`): requires no disjointness on either $U_1, \dots, U_k$ or $W_1, \dots, W_\ell$, establishing $\sum_{j=1}^\ell (\prod_{i=1}^k d(U_i, W_j) - \delta) |W_j| \le \sum_{j=1}^\ell |\mathrm{cliqueExtensionsIn}(G, x, W_j)|$.

## Source & Attribution

- **Title**: *The Ramsey number of books*
- **Author / Creator**: David Conlon
- **Source & Version**: [`https://arxiv.org/abs/1808.03157`](https://arxiv.org/abs/1808.03157) (`arXiv:1808.03157v3`, updated 23 October 2019; published in *Advances in Combinatorics*, 2019:3, 12 pp., published 30 October 2019, DOI: [`10.19086/aic.10808`](https://doi.org/10.19086/aic.10808)). The formalized LaTeX file (`Books.tex`) matches `arXiv:1808.03157v3` and the published *Advances in Combinatorics* overlay-journal TeX source revising the initial August 2018 preprint.
- **Copyright**: Copyright © 2019 D. Conlon, retained under the license below.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), legal code [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: In accordance with Section 5 of `CC BY 4.0`, the original work is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_1808_03157/` and the accompanying documentation `README.md` are an AI-generated machine-checked formalization adapted from the source TeX.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by David Conlon, *Advances in Combinatorics*, or any funding body.

---

## Mathematical Scope & Overview

This package contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of David Conlon's paper *"The Ramsey number of books"* (`arXiv:1808.03157v3`), under namespace `Papers.arxiv_1808_03157`.

- **Axiomatic foundation**: Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only).
- **Open-conjecture or conditional hypotheses**: None on the paper's theorems (only the conditional $3$-colour reduction in Section 4 takes the $3$-colour book asymptotic bound as its antecedent, matching the paper's statement).

Given natural numbers $k$ and $n$, the book graph $B_n^{(k)} = K_k \vee I_n$ (`SimpleGraph.genBookGraph k n`) consists of $n$ copies of $K_{k+1}$ sharing a common $K_k$ (the spine). Its two-colour Ramsey number $r(B_n^{(k)})$ (`Papers.arxiv_1808_03157.bookRamsey k n`) is the least $N \in \mathbb{N}$ such that every two-colouring of $E(K_N)$ contains a monochromatic copy of $B_n^{(k)}$. Answering a question of Erdős, Faudree, Rousseau, and Schelp and establishing an asymptotic form of Thomason's conjecture, the formalization proves:

1. **Asymptotic book Ramsey formula (Theorem 1)**: For every natural number $k \in \mathbb{N}$,
   $$r(B_n^{(k)}) = 2^k n + o_k(n),$$
   proved in little-$o$ form (`bookRamsey_sub_two_pow_mul_isLittleO`), ratio-limit form $r(B_n^{(k)}) / n \to 2^k$ (`tendsto_bookRamsey_div_atTop`), and explicit $\varepsilon$-$n_0$ two-sided form (`exists_nat_abs_bookRamsey_sub_two_pow_mul_le`).
2. **Local Ramsey multiplicity and asymptotic optimality (Abstract & Section 1)**: For every $k \in \mathbb{N}$ and $\gamma > 0$, every sufficiently large two-coloured complete graph $K_N$ contains a monochromatic $K_k$ with at least $(1 - \gamma) 2^{-k} N$ monochromatic $K_{k+1}$ extensions (`exists_card_mono_cliqueExtFinset_ge`, `exists_card_labelGraph_cliqueExtFinset_ge`), and conversely random two-colourings witness colourings of $K_N$ in which every monochromatic $K_k$ has strictly fewer than $(1 + \gamma) 2^{-k} N$ monochromatic $K_{k+1}$ extensions (`exists_topEdgeLabeling_forall_card_cliqueExtFinset_lt`).
3. **Classical bounds and diagonal-to-off-diagonal clique reduction (Section 1)**: Exact boundary evaluations $r(B_n^{(0)}) = n$ and $r(B_0^{(k)}) = r(K_k)$, star bounds $2n - 1 \le r(B_n^{(1)}) \le 2n$ ($n \ge 1$), neighbourhood-chasing upper bounds $r(B_n^{(a)}, B_n^{(b)}) \le \binom{a+b}{a} n$ and $r(B_n^{(k)}) \le \binom{2k}{k} n \le 4^k n$ ($n \ge 1$), exponential-moment random-colouring lower bound $r(B_n^{(k)}) \ge (2^k - \varepsilon) n$, and the full clique-Ramsey reduction chain
   $$r(K_t) \le r(B_{r(K_{t-k}, K_t)}^{(k)}) \le 2^{k+1} r(K_{t-k}, K_t) \le 2^{k+1} \binom{2t - k}{t - k}$$
   for all $k \in \mathbb{N}$ and sufficiently large $t$ (`exists_cliqueRamsey_le_two_pow_succ_mul_choose`).
4. **Szemerédi regularity, counting, coloured Erdős–Stone, and optimization preliminaries (Section 2 & Section 3)**:
   - Non-strict Szemerédi regularity (Lemma 1: `exists_equipartition_nonEpsRegular_le`, `exists_equipartition_offDiag_isEpsRegular`), Conlon–Fox linear-sized $\varepsilon$-regular subsets (Lemma 2: `exists_pos_forall_exists_isEpsRegularSet`), and refined equitable partitions with $\eta$-regular subpieces $W_i \subseteq V_i$ (Lemma 3: `exists_equipartition_regular_subsets_card_ge`, `exists_equipartition_regular_subsets`).
   - Partite $K_k$ counting (Lemma 4: `exists_eta_abs_card_partiteCliques_sub_le`) and $K_{k+1}$ extension counting (Lemma 5: `exists_eta_exists_partiteClique_extensions_biUnion_ge`, `exists_eta_exists_partiteClique_sum_extensions_ge`).
   - Coloured Erdős–Stone on complete (Lemma 6: `colored_erdos_stone_complete`) and almost-complete graphs (Lemma 7: `colored_erdos_stone_almost_complete`) producing blue blow-ups of $K_k$ with monochromatic clique parts of size $t$, plus Turán-graph sharpness at $\delta = 0$.
   - Lovász's convex real binomial coefficient `lovaszChoose`, the degree dichotomy inequality (Lemma 8: `two_mul_half_pow_le_avg_pow_sub_add_prod`), the elementary symmetric degree-product inequality (Lemma 9: `lovaszChoose_sum_le_sum_powersetCard_prod`, `lovaszChoose_sum_le_sum_strictMono_prod`), and the five-case reduced-graph regularity argument of Section 3 (`SectionThreeUpper`).
5. **Multicolour and $s$-uniform hypergraph book bounds and disproofs (Section 4)**:
   - Multicolour blow-up bound $r(B_n^{(k)}; q + 1) \ge (r(k; q) - 1) n$, product-colouring supermultiplicativity, exponential lower bound $r(B_n^{(k)}; q + 1) \ge 2^{qk/4} n$ ($q \ge 2, k \ge 3$), refutation of $(q + 1)^k n + o(n)$ for $q \ge 29$, and the $3$-colour book-to-clique reduction $r(B_n^{(k)}; 3) = 3^k n + o(n) \implies r(K_k) \le 3^k + 1$.
   - $s$-uniform hypergraph books $B_n^{(k, s)}$ (`uniformBookEdges`, `uniformBookRamsey₂`), arity-$2$ agreement $r(B_n^{(k, 2)}) = r(B_n^{(k)})$, blow-up bound $r(B_n^{(k, s)}) \ge (r(K_{k/s}^{(s)}) - 1) n$ ($s \ge 3, s \mid k$), Erdős–Hajnal stepping-up from $3$-uniform to $4$-uniform hypergraphs (`two_pow_pred_hypergraphRamsey₂_three_le_four`), and the unconditional disproof of $r(B_n^{(k, s)}) = 2^{\binom{k}{s-1}} n + o(n)$ for every $s \ge 4$ (`not_forall_uniformBookRamsey₂_sub_two_pow_choose_isLittleO`).

---

## Section-to-Module Mapping

All paper-specific declarations below live in `namespace Papers.arxiv_1808_03157`.

| Paper Section / Result (`Books.tex`) | Module(s) | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 1, 2 & 4 core definitions | `Defs.lean` | `bookRamsey`, `multicolorBookRamsey`, `cliqueExtFinset`, `IsEpsRegular`, `IsEpsRegularSet`, `IsIndexedEquipartition`, `partiteCliques`, `cliqueExtensionsIn`, `IsBlueBlowUpMonoParts` |
| Section 1 classical bounds (`2^k n + o_k(n) ≤ r(B_n^{(k)}) ≤ 4^k n`) & clique reduction | `BoundsAndRemarks.lean`, `MainTheorem.lean` | `bookRamsey_zero_left`, `bookRamsey_zero_right`, `bookRamsey_one_left_le`, `two_mul_sub_one_le_bookRamsey_one_left`, `offDiag_genBookGraph_ramsey_le_choose_mul`, `bookRamsey_le_four_pow_mul`, `exists_nat_two_pow_sub_mul_le_bookRamsey`, `cliqueRamsey_le_bookRamsey_cliqueRamsey`, `exists_cliqueRamsey_le_two_pow_succ_mul_choose` |
| Abstract & Section 1 Theorem 1 | `MainTheorem.lean` | `bookRamsey_sub_two_pow_mul_isLittleO`, `tendsto_bookRamsey_div_atTop`, `exists_nat_abs_bookRamsey_sub_two_pow_mul_le`, `exists_nat_bookRamsey_le_two_pow_add_mul`, `exists_card_mono_cliqueExtFinset_ge`, `exists_card_labelGraph_cliqueExtFinset_ge`, `exists_topEdgeLabeling_forall_card_cliqueExtFinset_lt`, `bookRamsey_two_main_summary` |
| Section 2.1 Lemmas 1–3 | `Regularity.lean` | `exists_equipartition_nonEpsRegular_le`, `exists_equipartition_offDiag_isEpsRegular`, `exists_pos_forall_exists_isEpsRegularSet`, `exists_subset_isEpsRegularSet_card_ge`, `IsGoodRegSubpair`, `exists_equipartition_regular_subsets_card_ge`, `exists_equipartition_regular_subsets` |
| Section 2.1 Lemmas 4–5 | `CountingLemmas.lean` | `abs_card_partiteCliques_sub_le_of_isEpsRegular`, `exists_eta_abs_card_partiteCliques_sub_le`, `exists_eta_exists_partiteClique_extensions_biUnion_ge`, `exists_eta_exists_partiteClique_sum_extensions_ge`, `completeEquipartiteGraph_three_ten_extensions_counterexample` |
| Section 2.2 Lemmas 6–7 | `ColoredErdosStone.lean` | `colored_erdos_stone_compl`, `colored_erdos_stone_complete`, `colored_erdos_stone_almost_complete_disjoint`, `colored_erdos_stone_almost_complete`, `colored_erdos_stone_of_blue_degree_and_missing`, `colored_erdos_stone_compl_sharp_zero` |
| Section 2.3 Lemmas 8–9 | `TechnicalLemmas.lean` | `lovaszChoose`, `convexOn_univ_lovaszChoose`, `lovaszChoose_mean_le_mean`, `two_mul_half_pow_le_avg_pow_sub_add_prod`, `lovaszChoose_sum_le_sum_powersetCard_prod`, `lovaszChoose_sum_le_sum_strictMono_prod`, `ringChoose_sum_le_sum_powersetCard_prod`, `two_inv_pow_mul_one_sub_mul_choose_le_lovaszChoose` |
| Section 3 regularity proof for $k \ge 2$ | `SectionThreeUpper.lean` | `exists_card_mono_cliqueExtFinset_ge_of_two_le`, `exists_card_labelGraph_cliqueExtFinset_ge_of_two_le`, `exists_nat_bookRamsey_le_two_pow_add_mul_of_two_le` |
| Section 4 multicolour & hypergraph books and disproofs | `BoundsAndRemarks.lean`, `ConcludingDisproofs.lean` | `mul_pred_multicolorCliqueRamsey_le_multicolorBookRamsey`, `two_rpow_mul_div_four_mul_le_multicolorBookRamsey`, `two_pow_mul_div_four_mul_le_multicolorBookRamsey`, `not_multicolorBookRamsey_sub_pow_mul_isLittleO`, `cliqueRamsey_le_three_pow_add_one_of_multicolorBookRamsey_three_isLittleO`, `uniformBookEdges`, `uniformBookRamsey₂`, `uniformBookRamsey₂_two_eq_bookRamsey`, `mul_pred_hypergraphRamsey₂_le_uniformBookRamsey₂`, `two_pow_pred_hypergraphRamsey₂_three_le_four`, `not_forall_uniformBookRamsey₂_sub_two_pow_choose_isLittleO` |

---

## Verification

From the package root:

```bash
lake build Papers_arxiv_1808_03157
```
