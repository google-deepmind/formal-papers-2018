# Optimal Bounds for Single-Source Kolmogorov Extractors (`arXiv:1806.05936v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Laurent Bienvenu, Barbara F. Csima, and Matthew Harrison-Trainor**,
*Optimal bounds for single-source Kolmogorov extractors* (`arXiv:1806.05936v2`, 2018-06-15), inside
`namespace Papers.arxiv_1806_05936` under `Papers/arxiv_1806_05936/` (with `MainResults.lean`
assembling the main characterizations and constant-advice bounds).

## Scope

- **Formalized version**: `arXiv:1806.05936v2` (`dimension_extractors_6.tex`).
- **Coverage**: Every definition, remark, fact, lemma, proposition, corollary, and theorem proved in
  Sections 1–5 of the compiled TeX — including the full $\mathsf{EXT}(k)$ and $\mathsf{EXT^p}(k)$
  characterizations (Theorems 1.7 and 1.10), the Kolmogorov complexity counting and c.e.-set bounds
  (Section 2), the $k$-uniform multi-hypergraph correspondence, probabilistic hypergraph existence,
  Poisson rare-events bipartite extraction, and critical-curve impossibility for total extractors
  (Section 3), the partial-extractor peeling lemma, $\sqrt{n}$ deviation bound, computable threshold
  construction, and non-computable threshold impossibility (Section 4), and the constant-advice and
  unbounded-advice extractor bounds including Theorem 1.4 and Theorem 5.2 (Zimand)
  (Section 5) — is formalized with complete proofs under standard Lean axioms. Introductory
  historical motivation theorems cited without proof in Section 1 (Theorem 1.1 of Miller at line 92
  and Theorems 1.2–1.3 of Fortnow et al. at lines 98 and 106, whose computable finite-string
  existence statement is refined and proved without polynomial-time bounds by `cor_ext_of_lt` and
  `thm_vv_improved_tight`) are background context outside the paper's proved results.
- **Boundary repairs**: Minor typographical and endpoint boundary conditions in `arXiv:1806.05936v2`
  are documented with compiling counterexamples in `## Formalization Notes`.

## Formalization Notes

The notes below record minor typographical and boundary-condition discrepancies observed in the compiled
source `dimension_extractors_6.tex` (`arXiv:1806.05936v2`,
2018-06-15) of Laurent Bienvenu, Barbara F. Csima, and Matthew Harrison-Trainor, *Optimal bounds
for single-source Kolmogorov extractors*, together with the repaired Lean 4 statements and
compiling counterexamples under standard Lean axioms in `namespace Papers.arxiv_1806_05936`.

---

### 1. Theorem 1.10 (`dimension_extractors_6.tex`, line 314) — Direction of Inequality at $k = 1$

- **Source text (`arXiv:1806.05936v2`, line 314)**: The first bullet of Theorem 1.10 characterizes
  $(\alpha, \beta) \in \mathsf{EXT^p}(k)$ at $k = 1$ by "$k = 1$ and $\alpha \leq \beta$".
- **Observation**: As proved in Section 4 (line 888, $\mathsf{EXT^p}(1) = \mathsf{EXT}(1)$) and
  stated in Theorem 1.7 (line 161), single-function extraction reduces
  dimension rather than increasing it: $(\alpha, \beta) \in \mathsf{EXT^p}(1)$ holds for
  $\alpha, \beta \in [0, 1]$ if and only if $\beta \leq \alpha$. In particular, $(0, 1)$ satisfies
  $0 \leq 1$ yet $(0, 1) \notin \mathsf{EXT^p}(1)$, while $(1, 0)$ satisfies $(1, 0) \in
  \mathsf{EXT^p}(1)$ yet $1 \not\leq 0$.
- **Formalization**:
  - Repaired characterization: `Papers.arxiv_1806_05936.thm_main_partial` and
    `Papers.arxiv_1806_05936.mem_EXTp_iff_characterization` (`MainResults.lean`), together with
    `Papers.arxiv_1806_05936.extp_one_eq_ext_one` (`PartialDeviation.lean`).
  - Compiling counterexample to both directions of $\alpha \leq \beta$ at $k = 1$:
    `Papers.arxiv_1806_05936.erratum_thm_main_partial_k_eq_one` (`MainResults.lean`).

---

### 2. Remark 1.6 (line 152) and Remark 1.9 (line 305) — Endpoint $\alpha = 1$

- **Source text (`arXiv:1806.05936v2`, lines 152–154, 305–307)**: Assert that whenever $(d, f,
  (\Gamma_i))$ witnesses $(\alpha, \beta) \in \mathsf{EXT}(k)$ (respectively $\mathsf{EXT^p}(k)$),
  $f(n) \geq (\beta / \alpha) n - O(1)$ for all $n$.
- **Observation**: In addition to $\alpha > 0$ (so that $\beta / \alpha$ is defined), the argument
  requires $\alpha < 1$ in order to find a string $\sigma$ of length $f(n)$ satisfying the
  hypothesis $C(\sigma) \geq \alpha |\sigma| + d$. At $(\alpha, \beta) = (1, 1)$, plain Kolmogorov
  complexity satisfies $C(\sigma) \leq |\sigma| + c_0$ for all $\sigma$; taking $d = c_0 + 1$ makes
  the premise $C(\sigma) \geq |\sigma| + d$ empty for every $\sigma$, allowing a computable
  bijection $f$ that swaps $2^{m+2}$ with $2m + 1$ (so $f(2^{m+2}) = 2m + 1 \not\geq 2^{m+2} - C$)
  to witness $(1, 1) \in \mathsf{EXT}(1) \subseteq \mathsf{EXT^p}(1)$.
- **Formalization**:
  - Amended bounds (`0 < α` and `α < 1`): `Papers.arxiv_1806_05936.rem_lower_bound_for_f` and
    `Papers.arxiv_1806_05936.rem_lb2` (`KolmogorovPrelims.lean`).
  - Compiling counterexample at $\alpha = \beta = 1$, $k = 1$:
    `Papers.arxiv_1806_05936.erratum_rem_lb_alpha_eq_one` (`UnboundedAdvice.lean`).

---

### 3. Theorem 3.5 (lines 435–436, 445) and Theorem 3.7 (line 485) — Small-$n$ Regime $2^n < k$

- **Source text (`arXiv:1806.05936v2`, lines 435–436, 445, 485)**: Conditions (b) and (c) of
  Theorem 3.5 and the existential statement of Theorem 3.7 quantify "for all $n$" over
  $k$-hypergraphs $G_n$ on $2^n$ vertices having $2^{f(n)}$ (respectively $\geq 2^{\gamma n}$)
  hyperedges.
- **Observation**: By Definition 3.1 (lines 387–390), each hyperedge of a $k$-hypergraph is a set
  of $k$ distinct vertices. When $2^n < k$, the vertex set of size $2^n$ admits no $k$-element
  subsets ($\binom{2^n}{k} = 0$), so any $k$-uniform multi-hypergraph on $2^n$ vertices has $0$
  edges, whereas $2^{f(n)} \geq 1$ and $2^{\gamma n} \geq 1$. Restricting hypergraph existence to
  $n$ satisfying $k \leq 2^n$ (equivalently $n \geq \lceil \log_2 k \rceil$) preserves all
  downstream proofs verbatim, and `thm_graph_correspondence` holds across the full square
  $\alpha, \beta \in [0, 1]$ while making explicit the injectivity of $f$ from $\mathsf{EXT}(k)$
  (used explicitly on line 451). Theorem 3.7 (`thm_main_pos`) holds for all $k \geq 1$.
- **Formalization**:
  - Amended statements: `Papers.arxiv_1806_05936.thm_graph_correspondence`
    (`HypergraphCorrespondence.lean`), `Papers.arxiv_1806_05936.thm_main_pos`, and
    `Papers.arxiv_1806_05936.thm_main_pos_eventually` (`RandomHypergraphs.lean`).
  - Compiling counterexample for $2^n < k$:
    `Papers.arxiv_1806_05936.erratum_thm_main_pos_small_n` (`UnboundedAdvice.lean`).

---

### 4. Proposition 3.9 (lines 641–645) — Interior Assumptions $\alpha < 1$ and $\beta > 0$

- **Source text (`arXiv:1806.05936v2`, lines 641–645)**: States the upper bound
  $f(n) \leq \frac{1 - \beta}{1 - \alpha} k n + O(1)$ for a Condition-(c) hypergraph witness
  $(d, f, (G_n))$ from Theorem 3.5 (line 427) without repeating the interior hypotheses
  $\alpha < 1$ and $\beta > 0$ from Section 3.3 (line 637).
- **Observation**: In addition to $\alpha < 1$ (needed for division by $1 - \alpha$ on line 656),
  the proof on lines 650–654 applies Lemma 3.4 to a subset $U$ of size $\lfloor 2^{\beta n} \rfloor \geq c_k$,
  which requires $\beta > 0$ so that $2^{\beta n} \to \infty$. At $\beta = 0$ (with $k = 2$,
  $\alpha = 1/2$), every subset $U$ with $|U| \leq 2^{0 \cdot n} = 1$ spans $0$ edges in any
  $2$-uniform multi-hypergraph, so $f(n) = 2^n$ satisfies Condition (c) with $d = 1$ while
  violating $2^n \leq 4n + O(1)$. (No $\beta < 1$ hypothesis is needed: when $\beta \geq 1$,
  taking $U = V(G_n)$ of size $2^n \leq 2^{\beta n}$ gives $2^{f(n)} = e(U) < 2^{\alpha f(n) + d}$.)
- **Formalization**:
  - Amended bound (`hk : 2 ≤ k`, `hα1 : α < 1`, `hβ0 : 0 < β`):
    `Papers.arxiv_1806_05936.prop_controlling_f` (`ControllingF.lean`).
  - Compiling counterexample at $\beta = 0$:
    `Papers.arxiv_1806_05936.erratum_prop_controlling_f_beta_zero` (`MainResults.lean`).

---

### 5. Lemma 4.1 (lines 902–907) — Nonemptiness of $D_n$

- **Source text (`arXiv:1806.05936v2`, lines 902–907)**: Quantifies over any computable sequence
  $(D_n)$ of finite sets of strings and concludes that for every $n$ there exists $x \in D_n$
  satisfying the stated complexity bounds.
- **Observation**: When $D_n = \emptyset$, the premise $\Gamma_i(D_n) \subseteq \{0, 1\}^n$ holds
  vacuously while no $x \in D_n$ exists (and $\log |D_n|$ is undefined). Requiring $D_n \neq
  \emptyset$ for all $n$ matches the sole application in Theorem 4.2 ($D_n = \{0, 1\}^{f(n)}$,
  $|D_n| = 2^{f(n)} \geq 1$).
- **Formalization**:
  - Amended lemma: `Papers.arxiv_1806_05936.lem_negative_partial_two` (`PartialPeeling.lean`).
  - Compiling counterexamples for $D_n = \emptyset$:
    `Papers.arxiv_1806_05936.lem_negative_partial_two_counterexample_empty`
    (`PartialDeviation.lean`) and `Papers.arxiv_1806_05936.erratum_lem_negative_partial_two_empty`
    (`UnboundedAdvice.lean`).

---

### 6. Theorem 4.2 (lines 949–952) — Endpoints $\alpha = 0$ and $\alpha = 1$

- **Source text (`arXiv:1806.05936v2`, lines 949–952)**: For $k \geq 1$,
  $\beta \geq \frac{k\alpha}{1 + (k - 1)\alpha}$, and $(\alpha, \beta) \in \mathsf{EXT^p}(k)$
  witnessed by $f$, asserts $(\beta / \alpha) n - O(1) \leq f(n) \leq \frac{k}{1 + (k - 1)\alpha} n
  + \sqrt{n} + O(1)$ without restricting $\alpha$ to $(0, 1)$.
- **Observation**: Line 968 of the proof explicitly uses $\hat{\alpha} < 1$ (i.e. $\alpha < 1$) and
  line 970 divides by $\alpha$ ($\alpha > 0$). Even for the right-hand inequality alone (which has
  denominator $1 + (k - 1)\alpha \geq 1$ on $[0, 1]$), at both endpoints $(\alpha, \beta) = (0, 0)$
  and $(\alpha, \beta) = (1, 1)$ with $k = 1$, the computable injective function $f(n) = 2n$ (or
  $f(n) = 2^n$) witnesses $(\alpha, \beta) \in \mathsf{EXT^p}(1)$ with $\beta \geq \alpha$ while
  violating $f(n) \leq n + \sqrt{n} + O(1)$.
- **Formalization**:
  - Amended theorem (`0 < α` and `α < 1`): `Papers.arxiv_1806_05936.thm_sqrt_deviation`
    (`PartialDeviation.lean`).
  - Compiling counterexamples at $\alpha = 0$ and $\alpha = 1$:
    `Papers.arxiv_1806_05936.thm_sqrt_deviation_counterexample_alpha_zero`,
    `Papers.arxiv_1806_05936.thm_sqrt_deviation_counterexample_alpha_one`
    (`PartialDeviation.lean`), and
    `Papers.arxiv_1806_05936.erratum_prop_sqrt_deviation_alpha_eq_zero` (`UnboundedAdvice.lean`).

---

### 7. Theorem 5.2 (Zimand, lines 1099–1104) and Theorem 5.3 (lines 1108–1110) — Injectivity and $h(n) \to \infty$

- **Source text (`arXiv:1806.05936v2`, lines 1099–1104, 1108–1110)**: Given computable $f, h:
  \mathbb{N} \to \mathbb{N}$ with $f(n) \geq n$, assert the existence of $E: \{0, 1\}^* \times
  \{0, 1\}^* \to \{0, 1\}^*$ such that for every $n$, $|x| = f(n)$ and $|a| = h(n)$ imply
  $|E(x, a)| = n$, and on lines 1100–1101 state Theorem 5.2 as
  $C(E(x, a)) \geq n - f(n) / 2^{h(n)/2} = n - o(n)$ whenever $\log(f(n)/n) = o(h(n))$.
- **Observation**:
  1. Since $E$ receives only $(x, a)$ and not $n$, the output-length requirement $|E(x, a)| = n$
     forces $n \mapsto (f(n), h(n))$ to be injective: if $(f(n_1), h(n_1)) = (f(n_2), h(n_2))$,
     evaluating $E(0^{f(n_1)}, 0^{h(n_1)})$ yields $n_1 = n_2$. Even when $\log(f(n)/n) = o(h(n))$
     and $h(n) \to \infty$, the computable functions $f(1) = h(1) = 2$ and $f(n) = h(n) = n$ for
     $n \neq 1$ satisfy $f(n) \geq n$ yet $(f(1), h(1)) = (2, 2) = (f(2), h(2))$, admitting no
     such $E$.
  2. In Theorem 5.2, the exact lower bound $C(E(x, a)) \geq n - f(n) / 2^{h(n)/2}$ without `- d`
     slack holds unconditionally under `Function.Injective (fun n ↦ (f n, h n))` by applying
     `prop_small_ce_sets` to the threshold $\theta(n) = n - f(n)/2^{h(n)/2}$ together with the
     counting bound `card_length_eq_plainComplexity_lt_le` (covering $n \geq 2$ via
     `zimand_card_low_lt` and `card_length_eq_plainComplexity_lt_le` when $h(n) \geq 2$ and
     $f(n)/2^{h(n)/2} < 2$, with $h(n) = 1$ reducing to $n \geq 3$, and hardcoding `n = 0, 1`
     via $C(y) \geq 1$).
  3. The asymptotic inequality $f(n) / 2^{h(n)/2} = o(n)$ additionally requires $h(n) \to \infty$:
     when $f(n) = n$ and $h(n) = 0$, $\log(f(n)/n) = 0 = o(h(n))$ yet $f(n)/2^{h(n)/2} = n \neq o(n)$.
     However, the weaker loss term $(f(n) - n) / 2^{h(n)} + d$ from Theorem 5.3 is $o(n)$ under
     $\log(f(n)/n) = o(h(n))$ alone, so the extractor conclusion $C(E(x, a)) \geq n - o(n)$ still
     holds without assuming $h(n) \to \infty$. (In addition, Theorem 5.1 line 1090 prints "a
     constant $m$" where the body uses the advice length $h$.)
- **Formalization**:
  - Amended theorems: `Papers.arxiv_1806_05936.thm_unbounded_advice`,
    `Papers.arxiv_1806_05936.thm_unbounded_advice_of_injective` (`UnboundedAdvice.lean`),
    `Papers.arxiv_1806_05936.thm_zimand_unbounded_advice`,
    `Papers.arxiv_1806_05936.advice_sub_loss_isLittleO`,
    `Papers.arxiv_1806_05936.cor_unbounded_advice_littleO`, and
    `Papers.arxiv_1806_05936.thm_zimand_unbounded_advice_littleO` (`ZimandAdvice.lean`).
  - Necessity proofs and compiling counterexamples:
    `Papers.arxiv_1806_05936.injective_pair_of_advice_length`,
    `Papers.arxiv_1806_05936.erratum_thm_unbounded_advice_non_injective` (`UnboundedAdvice.lean`),
    and `Papers.arxiv_1806_05936.erratum_zimand_littleO_bounded_h` (`ZimandAdvice.lean`).

## Source & Attribution

- **Original work**: Laurent Bienvenu, Barbara F. Csima, and Matthew Harrison-Trainor, *"Optimal
  bounds for single-source Kolmogorov extractors"*, `arXiv:1806.05936v2` (`arXiv math.LO`,
  2018-06-15), https://arxiv.org/abs/1806.05936.
- **Copyright**: Original paper copyright (c) 2018 Laurent Bienvenu, Barbara F. Csima, and Matthew
  Harrison-Trainor (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode). Original LaTeX source is retained in
  the source archive.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1806_05936/` and
  this companion `README.md` are an AI-generated Lean 4 formalization adapted from
  `arXiv:1806.05936v2` (with minor boundary-condition repairs documented in
  `## Formalization Notes`); no endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | `EXT k` (Definition 1.5), `EXTp k` (Definition 1.8), `thresholdRatio k α`, monotonicity/endpoint lemmas, `MultiHypergraph` `pseudoDensity`, `inducedEdges`, `edgeCount` (Definitions 3.1–3.3), and `singletonHypergraph` |
| `KolmogorovPrelims.lean` | `fact_measureC` (Fact 2.1), `prop_small_ce_sets` (Proposition 2.2), Kolmogorov padding, discrete prefix-shift IVT, `rem_lower_bound_for_f` (Remark 1.6), `rem_lb2` (Remark 1.9) |
| `ComputableScaling.lean` | Computable floor/ceiling of `α * n` for computable `α`, `cor_seq_ceC` (Corollary 2.3), computable rational approximations to `2 ^ (α * n)` |
| `SubsetPseudoDensity.lean` | `lem_subset_edgeCount` (Lemma 3.4), `HasHypergraphWitnessB`, `HasHypergraphWitnessC`, zero-rate characterizations, equivalence `(b) ↔ (c)` of Theorem 3.5 |
| `HypergraphCorrespondenceAux.lean` | Computable bit-mask encoding of `k`-uniform multi-hypergraphs and direction `(a) ⇒ (b)` of Theorem 3.5 (`thm_graph_correspondence_witness_f`) |
| `RandomHypergraphs.lean` | Theorem 3.6 (multiplicative Chernoff bounds: `chernoff_upper_six`, `chernoff_lower_sq`) and Theorem 3.7 (`thm_main_pos`, `thm_main_pos_eventually` for `k ≥ 1`) |
| `HypergraphCorrespondence.lean` | Direction `(b) ⇒ (a)` (`ext_of_hasHypergraphWitnessB`), Theorem 3.5 (`thm_graph_correspondence` across `[0, 1]²`), and Corollary 3.8 (`cor_ext_of_lt`) |
| `ControllingF.lean` | Proposition 3.9 (`prop_controlling_f` for `0 < β`) and Corollary 3.10 (`cor_not_ext_of_gt`) |
| `RareEventsBipartite.lean` | Theorem 3.13 (Poisson limit theorem, `law_of_rare_events`), binomial tail lower bound, pigeonhole top-`m` subset lemma, equal-sided bipartite cut |
| `BipartiteHeavy.lean` | Bipartite double-sampling expectation and heavy-subset existence (`exists_bipartite_heavy_subset`) |
| `LemSeqBase.lean` | Base case `k = 2` (`lem_seq_base`) of Lemma 3.12 |
| `TotalNegative.lean` | Inductive step of Lemma 3.12 (`lem_seq`) and Theorem 3.11 (`thm_neg_tot`) |
| `PartialPeelingAux.lean` | Dovetailed plain-machine symmetrization and iterative heavy-output peeling (`peelIter`) |
| `PartialPeeling.lean` | Lemma 4.1 (`lem_negative_partial_two`) |
| `PartialDeviation.lean` | Theorem 4.2 (`thm_sqrt_deviation`), Corollary 4.3 (`cor_partial_not`, `cor_partial_not_of_gt`), `extp_one_eq_ext_one`, and Section 4 boundary counterexamples |
| `ThresholdComputable.lean` | Theorem 4.4 (`thm_threshold_computable`, `mem_EXTp_of_threshold_computable`) |
| `PartialExtractors.lean` | Computability equivalence along `thresholdRatio`, Theorem 4.5 (`thm_threshold_not_computable`), and `mem_EXTp_threshold_iff_computable` |
| `UnboundedAdviceGraph.lean` | Computable conversion between `h`-bit advice and `2 ^ h` extractors, random `k(n)`-tuple hypergraphs (`exists_computable_good_tupleGraph`) |
| `UnboundedAdvice.lean` | `thresholdRatio (2 ^ h) α` asymptotics, Theorem 5.3 (`thm_unbounded_advice`, `thm_unbounded_advice_of_injective`), and boundary counterexamples |
| `ZimandAdvice.lean` | `plainComplexity_pos`, `card_length_eq_plainComplexity_lt_le`, Theorem 5.2 (`thm_zimand_unbounded_advice` without `- d` slack), `cor_unbounded_advice_littleO`, `thm_zimand_unbounded_advice_littleO`, `erratum_zimand_littleO_bounded_h` |
| `MainResults.lean` | Theorem 1.7 (`thm_main_total`), Theorem 1.10 (`thm_main_partial`), Theorem 5.1 (`thm_vv_improved`, `thm_vv_improved_tight`), Theorem 1.4 (`thm_vv`), non-vacuity witnesses |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Theorem 1.4 (`dimension_extractors_6.tex:116-118`) | `Papers.arxiv_1806_05936.thm_vv`, `Papers.arxiv_1806_05936.thresholdRatio_two_pow_le_vv` | Source assumes $0 < \alpha < \beta < 1$, partial computable $E$, linear $f$, constant $h$, and $\forall n, \lvert\sigma\rvert = f(n), C(\sigma) \geq \alpha\lvert\sigma\rvert \Rightarrow \exists \lvert a\rvert = h, \lvert E(\sigma,a)\rvert = n \wedge C(E(\sigma,a)) \geq \beta n$; Lean generalizes to any $\beta \in \mathbb{R}$, any computable injective $f$, and any additive slack $d \in \mathbb{N}$ with zero extra typeclasses. | Strengthens $\beta \leq 1 - (1-\alpha)/(2^{h+1}-1) + o(1)$ to the exact non-asymptotic inequality $\beta \leq 1 - (1-\alpha)/(2^{h+1}-1)$ for every $h \in \mathbb{N}$. | Canonical `Partrec₂`, `Computable`, `List Bool`, and `Computability.plainComplexity`. | Deduced from `thm_vv_improved` and `thresholdRatio_two_pow_le_vv`; inhabited on $\alpha = 1/2, h = 1$. | `GENERALIZES` |
| Definition 1.5 (`dimension_extractors_6.tex:142-144`) | `Papers.arxiv_1806_05936.EXT`, `Papers.arxiv_1806_05936.mem_EXT_iff` | Binders match $k \geq 1$ and $(\alpha, \beta) \in [0, 1]^2$ with total computable injective $f : \mathbb{N} \to \mathbb{N}$, $k$ total computable $\Gamma_i : \text{List Bool} \to \text{List Bool}$, and $d \in \mathbb{N}$. | Defines the exact set `EXT k : Set (ℝ × ℝ)` of extractable dimension pairs with `mem_EXT_iff` unfolding lemma. | Canonical `Computable`, `Function.Injective`, `Fin k`, `List Bool`, and `Computability.plainComplexity`. | Non-trivial inhabitation verified at $(k=2, \alpha=1/2, \beta=3/5)$ in `cor_ext_of_lt_sanity_witness` and `exists_nontrivial_ext_witness`. | `FAITHFUL` |
| Remark 1.6 (`dimension_extractors_6.tex:152-154`) | `Papers.arxiv_1806_05936.rem_lower_bound_for_f` | Adds explicit $0 < \alpha < 1$ (`hα0`, `hα1`) to guard $\beta / \alpha$ and exclude the vacuous $\alpha = 1$ endpoint; remaining binders match a witness $(f, \Gamma, d)$ for $(\alpha, \beta) \in \mathsf{EXT}(k)$ without unused `k`, `β`, or `Computable f` assumptions. | Proves $\exists C \in \mathbb{R}, \forall n, (\beta/\alpha) n - C \leq f(n)$ matching $f(n) \geq (\beta/\alpha) n - O(1)$. | Canonical `Computable`, `plainComplexity`, and discrete prefix-shift intermediate complexity `exists_length_eq_plainComplexity_between`. | Necessity of $\alpha < 1$ certified by `erratum_rem_lb_alpha_eq_one` at $(\alpha, \beta) = (1, 1)$; division by $\alpha$ guarded by $0 < \alpha$. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 1.7 (`dimension_extractors_6.tex:158-165`) | `Papers.arxiv_1806_05936.thm_main_total`, `Papers.arxiv_1806_05936.mem_EXT_iff_characterization` | Exact 1-to-1 binders $1 \leq k$, $\alpha \in [0, 1]$, $\beta \in [0, 1]$ (plus binder-free `mem_EXT_iff_characterization`). | Exact `↔` characterization: $(k = 1 \wedge \beta \leq \alpha) \vee (2 \leq k \wedge ((\alpha=0 \wedge \beta=0) \vee (\alpha=1 \wedge \beta=1) \vee \beta < k\alpha/(1+(k-1)\alpha)))$. | Canonical `EXT` and `thresholdRatio` on `ℝ`. | Both positive and negative branches jointly exercised at $k = 2, \alpha = 1/2$ in `main_results_sanity_witness`. | `FAITHFUL` |
| Definition 1.8 (`dimension_extractors_6.tex:299-301`) | `Papers.arxiv_1806_05936.EXTp`, `Papers.arxiv_1806_05936.mem_EXTp_iff` | Binders match $k \geq 1$ and $(\alpha, \beta) \in [0, 1]^2$ with total computable injective $f$, $k$ partial computable $\Gamma_i : \text{List Bool} \to. \text{List Bool}$, and $d \in \mathbb{N}$. | Defines `EXTp k : Set (ℝ × ℝ)` requiring every halting output on $\lvert\sigma\rvert = f(n)$ to have length $n$ and some $\Gamma_i(\sigma)$ to halt with $C(\tau) \geq \beta n - d$ when $C(\sigma) \geq \alpha\lvert\sigma\rvert + d$. | Canonical `Partrec`, `Part`, `Computable`, `List Bool`, and `plainComplexity`. | Strict inclusion `EXT 2 ⊂ EXTp 2` certified at $(1/2, 2/3)$ in `main_results_sanity_witness`. | `FAITHFUL` |
| Remark 1.9 (`dimension_extractors_6.tex:305-307`) | `Papers.arxiv_1806_05936.rem_lb2` | Adds explicit $0 < \alpha < 1$ (`hα0`, `hα1`) to guard $\beta / \alpha$ and exclude $\alpha = 1$; remaining binders match a partial-extractor witness $(f, \Gamma, d)$ without unused `k`, `β`, or `Computable f` assumptions. | Proves $\exists C \in \mathbb{R}, \forall n, (\beta/\alpha) n - C \leq f(n)$. | Canonical `Partrec` and `plainComplexity`. | Counterexample at $\alpha = \beta = 1$ certified by `erratum_rem_lb_alpha_eq_one` via `EXT_subset_EXTp`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 1.10 (`dimension_extractors_6.tex:311-318`) | `Papers.arxiv_1806_05936.thm_main_partial`, `Papers.arxiv_1806_05936.mem_EXTp_iff_characterization` | Exact 1-to-1 binders $1 \leq k$, $\alpha \in [0, 1]$, $\beta \in [0, 1]$ (plus binder-free `mem_EXTp_iff_characterization`). | Exact `↔` characterization with the line-314 $k = 1$ typo $\alpha \leq \beta$ repaired to $\beta \leq \alpha$, and for $k \geq 2$ either $\beta < \text{thresholdRatio } k\ \alpha$ or $\beta = \text{thresholdRatio } k\ \alpha$ with $\alpha, \beta$ computable. | Canonical `EXTp`, `thresholdRatio`, and `cauchyRepReal.IsComputablePoint`. | Line-314 typo disproved in both directions by `erratum_thm_main_partial_k_eq_one`; $k = 2$ branches verified in `main_results_sanity_witness` and `thm_threshold_not_computable_sanity_witness`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Fact 2.1 (`dimension_extractors_6.tex:332-334`) | `Papers.arxiv_1806_05936.fact_measureC`, `Papers.arxiv_1806_05936.fact_measureC_lt_real` | Finite set $A$ of binary strings with $\forall \sigma \in A, C(\sigma) \leq r$ (and real-threshold variant $C(\sigma) < r$ for $r \geq 0$). | Proves $\lvert A\rvert < 2^{r+1}$ (and real-exponent bound $\lvert A\rvert < 2^{r+1}$). | Canonical `Finset (List Bool)` and `Computability.plainComplexity`. | Reuses `card_plainComplexity_lt` from `PaperLib`; non-vacuous for all $r \in \mathbb{N}$. | `FAITHFUL` |
| Proposition 2.2 (`dimension_extractors_6.tex:350-354`) | `Papers.arxiv_1806_05936.prop_small_ce_sets` | Uniformly c.e. family `REPred (fun p : ℕ × List Bool ↦ p.2 ∈ U p.1)` of finite sets with $\lvert U_n\rvert \leq 2^{k(n)}$ for arbitrary $k : \mathbb{N} \to \mathbb{N}$ and $n \geq 1$. | Proves both bounds: $\exists c_1, \forall n \geq 1, \forall x \in U_n, C(x \mid n) \leq k(n) + c_1$ and $\exists c_2, \forall n \geq 1, \forall x \in U_n, C(x) \leq k(n) + 2\, C(\text{natAsString } n) + c_2$. | Canonical `REPred`, `Set.Finite`, `Nat.card`, `plainComplexityNatCond`, `plainComplexity`, and `natAsString`. | Guarded for $n \geq 1$ matching source; `C(n) ≤ log₂ n + O(1)` connects directly to Theorem 5.3 and Section 3. | `FAITHFUL` |
| Corollary 2.3 (`dimension_extractors_6.tex:366-371`) | `Papers.arxiv_1806_05936.cor_seq_ceC`, `Papers.arxiv_1806_05936.cor_seq_ceC_add` | Computable $\alpha > 0$ (relaxed from $(0, 1)$, matching `hα0 : 0 < α` and computable `α`) and uniformly c.e. finite sets $U_n$ with $\lvert U_n\rvert \leq 2^{\alpha n}$ (or $2^{\alpha n + b}$ in `cor_seq_ceC_add`). | Proves $\exists c, \forall n \geq 1, \forall \sigma \in U_n, C(\sigma) \leq \alpha n + c$ (respectively $\alpha n + b + c$). | Canonical `cauchyRepReal.IsComputablePoint`, `REPred`, and `plainComplexity`. | Computability of $n \mapsto \lceil \alpha n\rceil$ and $C(n \mid \lceil \alpha n\rceil + b) \leq O(1)$ proved unconditionally via rational vs irrational dichotomy in `computable_natCeil_mul`. | `GENERALIZES` |
| Definitions 3.1–3.3 (`dimension_extractors_6.tex:387-404`) | `MultiHypergraph.IsUniform`, `Papers.arxiv_1806_05936.pseudoDensity`, `Papers.arxiv_1806_05936.inducedEdges`, `Papers.arxiv_1806_05936.edgeCount` | Universe-polymorphic vertex/edge types `V, E` on canonical `MultiHypergraph V E` (allowing repeated hyperedges on distinct $k$-vertex sets per lines 383–389; unorderedness without repeated vertices noted in footnote 1 at line 1119). | Defines $p = \lvert E\rvert / \lvert V\rvert^k$, induced edge finset $E(U)$, and $e(U) = \lvert E(U)\rvert$. | Shared `MultiHypergraph` carrier from `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`. | `edgeCount_eq_zero_of_isUniform_of_card_lt` guards empty/small subsets cleanly. | `FAITHFUL` |
| Lemma 3.4 (`dimension_extractors_6.tex:410-412`) | `Papers.arxiv_1806_05936.lem_subset_edgeCount` | Exact binder $2 \leq k$, universally quantified over any $k$-uniform `MultiHypergraph V E` and integer $u$ with $c_k \leq u \leq \lvert V\rvert$. | Proves $\exists c_k \geq k$, $\exists U \subseteq V$ of size $\lvert U\rvert = u$ with $e(U) \geq 0.99 \, p \, u^k$. | Canonical `MultiHypergraph`, `IsUniform`, `pseudoDensity`, and `edgeCount`. | Double-counting identity over `powersetCard u` handles multi-edges faithfully without simplicity assumptions. | `FAITHFUL` |
| Theorem 3.5 (`dimension_extractors_6.tex:426-439`) | `Papers.arxiv_1806_05936.thm_graph_correspondence`, `Papers.arxiv_1806_05936.thm_graph_correspondence_witness_f`, `Papers.arxiv_1806_05936.ext_of_hasHypergraphWitnessB` | Exact binders $2 \leq k$, computable $\alpha, \beta \in [0, 1]$ (`0 ≤ α ≤ 1, 0 ≤ β ≤ 1`), quantifying hypergraph existence over $k \leq 2^n$ with injective $f$ (per line 451). | Proves full equivalence `(a) ↔ (b) ↔ (c)` between $(\alpha, \beta) \in \mathsf{EXT}(k)$, `HasHypergraphWitnessB`, and `HasHypergraphWitnessC` across all $[0, 1]^2$ (plus fixed-$f$ preservation). | Canonical `EXT`, `cauchyRepReal.IsComputablePoint`, and `MultiHypergraph (Fin (2 ^ n))`. | Necessity of $k \leq 2^n$ certified by `erratum_thm_main_pos_small_n`; exercised at $(2, 1/2, 3/5)$ in `cor_ext_of_lt_sanity_witness`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 3.6 (Chernoff bound, `dimension_extractors_6.tex:469-480`) | `Papers.arxiv_1806_05936.chernoff_upper_six`, `Papers.arxiv_1806_05936.chernoff_lower_sq`, `Papers.arxiv_1806_05936.chernoff_upper_six_pi_bernoulli`, `Papers.arxiv_1806_05936.chernoff_lower_sq_pi_bernoulli` | Independent $\{0, 1\}$-valued (`0 ≤ X_i ≤ 1`) random variables (`iIndepFun`, `ae_mem_zero_one`) with expectation $\mu > 0$ (`0 < μ` in upper bound, plus $\delta \in (0, 1)$ in lower bound). | Proves $\mathbb{P}(X \geq 6\mu) \leq 2^{-6\mu}$ (generalized to any $c \geq 6\mu$ in `chernoff_upper_six`) and $\mathbb{P}(X \leq (1-\delta)\mu) \leq e^{-\delta^2 \mu / 2}$. | Canonical `MeasureTheory.Measure.real`, `ProbabilityTheory.iIndepFun`, and `bernoulliMeasure` from `PaperLib`/`TauCeti`. | Deduced from `PaperLib.Probability.Concentration.MultiplicativeChernoff` with verified numerical constants $\ln(6/e^5) < -\ln 2$. | `GENERALIZES` |
| Theorem 3.7 (`dimension_extractors_6.tex:484-486`) | `Papers.arxiv_1806_05936.thm_main_pos`, `Papers.arxiv_1806_05936.thm_main_pos_eventually` | Binders $1 \leq k$, $\alpha, \beta \in (0, 1)$ with $\beta < \text{thresholdRatio } k\ \alpha$, guarded by $k \leq 2^n$ (and `atTop` variant with $d = 0$ for large $n$). | Proves $\exists d \in \mathbb{N}$ such that for every $n$ with $k \leq 2^n$, there exists a $k$-uniform `MultiHypergraph` on $2^n$ vertices with $\geq 2^{(k-(k-1)\beta)n}$ edges and $e(U) < 2^{\alpha(k-(k-1)\beta)n + d}$ whenever $\lvert U\rvert \leq 2^{\beta n}$. | Canonical `MultiHypergraph (Fin (2 ^ n))`, `IsUniform`, `edgeCount`, and `singletonHypergraph`. | Covers all $1 \leq k$ faithfully; necessity of $k \leq 2^n$ certified by `erratum_thm_main_pos_small_n`; witnessed at $(k=2, \alpha=1/2, \beta=1/3)$ in `thm_main_pos_sanity_witness`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Corollary 3.8 (`dimension_extractors_6.tex:521-523`) | `Papers.arxiv_1806_05936.cor_ext_of_lt`, `Papers.arxiv_1806_05936.cor_ext_of_lt_of_one_le` | Binders $2 \leq k$ (and $1 \leq k$ in `cor_ext_of_lt_of_one_le`), $0 < \alpha \leq 1$, $0 \leq \beta \leq 1$, and $\beta < \text{thresholdRatio } k\ \alpha$ (no computability required on $\alpha, \beta$). | Proves $(\alpha, \beta) \in \mathsf{EXT}(k)$ via rational interpolation, Theorem 3.7, Theorem 3.5, and monotonicity. | Canonical `EXT` and `thresholdRatio`. | Non-vacuous intended-domain witness $(1/2, 3/5) \in \mathsf{EXT}(2)$ verified in `cor_ext_of_lt_sanity_witness`. | `FAITHFUL` |
| Proposition 3.9 (`dimension_extractors_6.tex:641-645`) | `Papers.arxiv_1806_05936.prop_controlling_f` | Binders $2 \leq k$, $\alpha < 1$, $0 < \beta$ (without $\beta < 1$), and any Condition-(c) witness `HasHypergraphWitnessC k α β f d`. | Proves both linear bounds $(\beta/\alpha)n - C_1 \leq f(n)$ and $f(n) \leq \frac{1-\beta}{1-\alpha} k n + C_2$ for all $n \in \mathbb{N}$ (`β ≥ 1` discharged cleanly via `U = Finset.univ`). | Canonical `HasHypergraphWitnessC`, `edgeCount_univ`, and `lem_subset_edgeCount`. | Necessity of $\beta > 0$ certified by `erratum_prop_controlling_f_beta_zero` at $(k=2, \alpha=1/2, \beta=0)$; $\alpha < 1$ guards $1 - \alpha > 0$. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Corollary 3.10 (`dimension_extractors_6.tex:663-665`) | `Papers.arxiv_1806_05936.cor_not_ext_of_gt` | Exact binders $1 \leq k$ and $\text{thresholdRatio } k\ \alpha < \beta$ for arbitrary $\alpha, \beta \in \mathbb{R}$. | Proves $(\alpha, \beta) \notin \mathsf{EXT}(k)$ across both $k = 1$ and $k \geq 2$. | Canonical `EXT` and `thresholdRatio`. | Verified at $(1/2, 3/4) \notin \mathsf{EXT}(2)$ in `thm_neg_tot_sanity_witness`. | `FAITHFUL` |
| Theorem 3.11 (`dimension_extractors_6.tex:674-676`) | `Papers.arxiv_1806_05936.thm_neg_tot` | Exact 1-to-1 binders $2 \leq k$, computable $\alpha, \beta \in (0, 1)$, and $\beta = \text{thresholdRatio } k\ \alpha$. | Proves $(\alpha, \beta) \notin \mathsf{EXT}(k)$. | Canonical `cauchyRepReal.IsComputablePoint`, `thresholdRatio`, and `EXT`. | Jointly inhabited and verified at $k = 2, \alpha = 1/2, \beta = 2/3$ in `thm_neg_tot_sanity_witness`. | `FAITHFUL` |
| Lemma 3.12 (`dimension_extractors_6.tex:690-692`) | `Papers.arxiv_1806_05936.lem_seq`, `Papers.arxiv_1806_05936.lem_seq_base` | Binders $2 \leq k$, $\beta \in (0, 1)$, and any sequence $(G_n)$ of $k$-uniform `MultiHypergraph`s on $2^n$ vertices with $\lvert E(G_n)\rvert \geq 2^{(k-(k-1)\beta)n - C}$ for $n \geq N$. | Proves $\forall D \in \mathbb{N}, \exists n \geq N, \exists U \subseteq V(G_n)$ with $\lvert U\rvert \leq 2^{\beta n}$ and $e(U) \geq 2^{\beta n + D}$. | Canonical `MultiHypergraph (Fin (2 ^ n))`, `IsUniform`, and `edgeCount`. | Base case $k = 2$ proved via Poisson rare-events bipartite extraction (`BipartiteHeavy.lean`, `LemSeqBase.lean`); inductive step proved via vertex hitting and `lem_subset_edgeCount`. | `FAITHFUL` |
| Theorem 3.13 (Law of rare events, `dimension_extractors_6.tex:747-749`) | `Papers.arxiv_1806_05936.law_of_rare_events`, `Papers.arxiv_1806_05936.binomial_ge_lower_of_mean_bounds` | Any rate $\lambda : \mathbb{R}_{\geq 0}$ with $p_N = \min(\lambda / N, 1)$ for independent Bernoulli sum `Bin(N, p_N)` (specialized to the i.i.d. setting used in `BipartiteHeavy.lean`). | Proves `tvDist (binomial (N+1) (p N)) (poissonMeasure λ) → 0` and point-mass convergence `(binomial (N+1) (p N)).real {K} → e^{-λ} λ^K / K!`. | Canonical `binomial`, `poissonMeasure`, and `tvDist` from `Mathlib`/`TauCeti`/`PaperLib`. | Connects directly to the finite-$N$ binomial bound used in `BipartiteHeavy.lean`. | `FAITHFUL` |
| Equality $\mathsf{EXT^p}(1) = \mathsf{EXT}(1)$ (`dimension_extractors_6.tex:888`) | `Papers.arxiv_1806_05936.extp_one_eq_ext_one` | Zero extra hypotheses (unconditional over all real pairs $(\alpha, \beta)$, avoiding the implicit computability of $\alpha$ in the dovetailing sketch at line 889). | Proves the set equality `EXTp 1 = EXT 1`. | Canonical `EXTp` and `EXT`. | Exercised directly in `thm_main_partial` and `erratum_thm_main_partial_k_eq_one`. | `GENERALIZES` |
| Lemma 4.1 (`dimension_extractors_6.tex:902-908`) | `Papers.arxiv_1806_05936.lem_negative_partial_two` | Computable sequence $L : \mathbb{N} \to \text{List (List Bool)}$ presenting nonempty finite sets $D_n = (L\ n).\text{toFinset}$ (`hD_ne : ∀ n, (D n).Nonempty`), $k$ partial computable $\Gamma_i$ mapping $D_n$ into $\{0, 1\}^n$, and arbitrary $\varphi(n) \leq n$. | Proves $\exists d \in \mathbb{N}, \forall n, \exists x \in D_n$ with $C(x) > \log_2 \lvert D_n\rvert - (n - \varphi(n) + 1)k - d$ and $\forall i, \tau \in \Gamma_i(x) \Rightarrow C(\tau) < \varphi(n) + 2 C(\varphi(n), n) + d$. | Canonical `Computable`, `Partrec`, `plainComplexity`, `plainComplexityPair`, and `Real.logb 2`. | Necessity of $D_n \neq \emptyset$ certified by `lem_negative_partial_two_counterexample_empty` and `erratum_lem_negative_partial_two_empty`; `Real.logb 2 (#(D n))` guarded by `#(D n) > 0`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 4.2 (`dimension_extractors_6.tex:949-953`) | `Papers.arxiv_1806_05936.thm_sqrt_deviation` | Binders $1 \leq k$, $0 < \alpha < 1$ (explicitly excluding $\alpha \in \{0, 1\}$), $\beta \geq \text{thresholdRatio } k\ \alpha$, and partial witness $(f, \Gamma, d)$ (no extra $\beta \in [0, 1]$ restriction). | Proves $\exists C \in \mathbb{R}, \forall n, (\beta/\alpha)n - C \leq f(n) \wedge f(n) \leq \frac{k}{1+(k-1)\alpha}n + \sqrt{n} + C$. | Canonical `Partrec`, `Computable`, `thresholdRatio`, `Real.sqrt`, and `plainComplexity`. | Necessity of $0 < \alpha$ and $\alpha < 1$ certified by `thm_sqrt_deviation_counterexample_alpha_zero` and `thm_sqrt_deviation_counterexample_alpha_one`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Corollary 4.3 (`dimension_extractors_6.tex:1029-1031`) | `Papers.arxiv_1806_05936.cor_partial_not`, `Papers.arxiv_1806_05936.cor_partial_not_of_gt` | Exact binders $2 \leq k$ (or $1 \leq k$ in `cor_partial_not_of_gt`) and $\text{thresholdRatio } k\ \alpha < \beta$ for any $\alpha, \beta \in \mathbb{R}$. | Proves $(\alpha, \beta) \notin \mathsf{EXT^p}(k)$ across all real $(\alpha, \beta)$ without redundant $(0, 1)$ guards. | Canonical `EXTp` and `thresholdRatio`. | Verified at $(1/2, 3/4) \notin \mathsf{EXT^p}(2)$ in `main_results_sanity_witness`. | `GENERALIZES` |
| Theorem 4.4 (`dimension_extractors_6.tex:1041-1043`) | `Papers.arxiv_1806_05936.thm_threshold_computable`, `Papers.arxiv_1806_05936.mem_EXTp_of_threshold_computable` | Exact 1-to-1 binders $1 \leq k$, computable $\alpha, \beta \in (0, 1)$, and $\beta = \text{thresholdRatio } k\ \alpha$. | Proves existence of $k$ partial computable $\Gamma_1, \dots, \Gamma_k$ mapping $\{0, 1\}^{\lfloor(\beta/\alpha)n\rfloor}$ into $\{0, 1\}^n$ and $d \in \mathbb{N}$ extracting complexity $\geq \beta n - d$ whenever $C(x) \geq \alpha\lvert x\rvert + d$, yielding $(\alpha, \beta) \in \mathsf{EXT^p}(k)$. | Canonical `cauchyRepReal.IsComputablePoint`, `Partrec`, `Nat.floor`, and `plainComplexity`. | Inductive step repairs plain-complexity suffix recovery at line 1063 via Corollary 2.3 (`cor_seq_ceC_add`); verified at $(1/2, 2/3) \in \mathsf{EXT^p}(2)$. | `FAITHFUL` |
| Theorem 4.5 (`dimension_extractors_6.tex:1074-1076`) | `Papers.arxiv_1806_05936.thm_threshold_not_computable`, `Papers.arxiv_1806_05936.computable_iff_computable_thresholdRatio`, `Papers.arxiv_1806_05936.mem_EXTp_threshold_iff_computable` | Exact 1-to-1 binders $2 \leq k$, $\alpha \in (0, 1)$, $\beta = \text{thresholdRatio } k\ \alpha$, and `¬cauchyRepReal.IsComputablePoint α` (without redundant $\beta \in (0, 1)$ binders). | Proves $(\alpha, \beta) \notin \mathsf{EXT^p}(k) \wedge (\alpha, \beta) \notin \mathsf{EXT}(k)$ (and equivalence `α computable ↔ β computable`). | Canonical `cauchyRepReal.IsComputablePoint`, `EXTp`, `EXT`, and `thresholdRatio`. | Non-vacuity certified on an explicit non-computable $\alpha \in (0, 1)$ in `thm_threshold_not_computable_sanity_witness`. | `GENERALIZES` |
| Theorem 5.1 (`dimension_extractors_6.tex:1089-1091`) | `Papers.arxiv_1806_05936.thm_vv_improved`, `Papers.arxiv_1806_05936.thm_vv_improved_linear`, `Papers.arxiv_1806_05936.thm_vv_improved_tight`, `Papers.arxiv_1806_05936.thresholdRatio_two_pow_isLittleO` | Binders $0 < \alpha < 1$, partial computable $E$, computable injective $f$ (and specialized linear $f(n) = c n + b$, $c \geq 1$), advice length $h \in \mathbb{N}$ (resolving line-1090 variable-name typo $m \to h$), and additive slack $d \in \mathbb{N}$. | Proves $\beta \leq \text{thresholdRatio } (2^h)\ \alpha \leq 1 - \frac{1-\alpha}{\alpha} 2^{-h} + (\frac{1-\alpha}{\alpha})^2 2^{-2h}$ with error $=o(2^{-h})$, plus tightness for every $\beta \in [0, \text{thresholdRatio } (2^h)\ \alpha)$. | Canonical `Partrec₂`, `Computable₂`, `Asymptotics.IsLittleO`, and `plainComplexity`. | Upper bound and achievability both verified under identical `List Bool` advice conventions. | `GENERALIZES` |
| Theorem 5.2 (Zimand, `dimension_extractors_6.tex:1099-1104`) | `Papers.arxiv_1806_05936.thm_zimand_unbounded_advice`, `Papers.arxiv_1806_05936.cor_unbounded_advice_littleO`, `Papers.arxiv_1806_05936.thm_zimand_unbounded_advice_littleO` | Computable $f, h : \mathbb{N} \to \mathbb{N}$ with $n \leq f(n)$ and `Function.Injective (fun n ↦ (f n, h n))` (plus $\log(f(n)/n) = o(h(n))$ for `thm_zimand_unbounded_advice_littleO`, and additionally $h(n) \to \infty$ for $f(n)/2^{h(n)/2} = o(n)$). | Proves exact `- d`-free lower bound $C(E(x,a)) \geq n - f(n)/2^{h(n)/2}$ when $C(x) \geq n + d$ via `card_length_eq_plainComplexity_lt_le` and `plainComplexity_pos`, plus direct $n - g(n)$ extractor bound with $g = o(n)$. | Canonical `Computable₂`, `plainComplexity`, and `Asymptotics.IsLittleO`. | Necessity of injectivity and $h(n) \to \infty$ certified by `erratum_thm_unbounded_advice_non_injective` and `erratum_zimand_littleO_bounded_h`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 5.3 (`dimension_extractors_6.tex:1108-1110`) | `Papers.arxiv_1806_05936.thm_unbounded_advice`, `Papers.arxiv_1806_05936.thm_unbounded_advice_of_injective` | Computable $f, h : \mathbb{N} \to \mathbb{N}$ with $\forall n, n \leq f(n)$ and `Function.Injective (fun n ↦ (f n, h n))` (automatically satisfied when $f$ is injective). | Proves $\exists E, d$ with `Computable₂ E` such that $\lvert x\rvert = f(n) \wedge \lvert a\rvert = h(n) \Rightarrow \lvert E(x,a)\rvert = n$, and $C(x) \geq n + d \Rightarrow \exists \lvert a\rvert = h(n), C(E(x,a)) \geq n - (f(n)-n)/2^{h(n)} - d$. | Canonical `Computable₂`, `List Bool`, and `plainComplexity`. | Necessity of injectivity proved in `injective_pair_of_advice_length` and witnessed by `erratum_thm_unbounded_advice_non_injective`; inhabited on $f(n)=2n, h(n)=n$ in `thm_unbounded_advice_sanity_witness`. | `SOURCE_REPAIRED` (with counterexample in `## Formalization Notes`) |
