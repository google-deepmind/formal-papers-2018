# Principled Network Reliability Approximation: A Counting-Based Approach (`arXiv:1806.00917`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Principled Network Reliability Approximation: A Counting-Based Approach*
- **Author(s)**: R. Paredes, L. Duenas-Osorio, K. S. Meel, M. Y. Vardi
- **Copyright**: Copyright © 2018 R. Paredes, L. Duenas-Osorio, K. S. Meel, M. Y. Vardi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.00917 (`arXiv:1806.00917v2`); DOI: https://doi.org/10.1016/j.ress.2019.04.025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, counting reductions, and PAC sample-complexity
theorems of *Principled Network Reliability Approximation: A Counting-Based Approach*
(`arXiv:1806.00917`) in Lean 4 (`v4.36.0`), proved unconditionally under standard Lean axioms.

Every numbered lemma and theorem in the paper (Section 2 and the Appendix) is formalized on
canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers:
- Finite multigraphs and reachability: `Graph` (`Mathlib.Combinatorics.Graph.Basic`),
  `Graph.Walk`, `Graph.Reachable`, and `Graph.Connected`
  (`TauCeti.Combinatorics.Graph.Connectivity.{Walk.Basic,Component}`).
- Propositional CNF encoding of $F_{\mathcal{K}}$: `Cslib.Logic.PL.CNF`, `Clause`, `Clause.imp`,
  and `CNF.eval` (`CslibFrontier.Logics.Propositional.CNF`).
- Median-of-means estimator and probability distributions: `Cslib.median`
  (`CslibFrontier.Foundations.Data.Finset.Median`), `ProbabilityTheory.variance`,
  `ProbabilityTheory.meas_ge_le_variance_div_sq`, `ProbabilityTheory.bernoulliMeasure`, and
  `ProbabilityTheory.binomial` (`Mathlib.Probability.*`).

### Scope

All mathematical claims and proofs in Section 2 and the Appendix (Lemmas 1, 2, 4, 5 and
Theorems 3, 6), together with the Algorithm 1 ($\mathcal{K}$-RelNet) PAC guarantee transfer, the
Section 2.5 multiplicative-vs-relative error comparison, the Section 1 Bernoulli relative-variance
identity, the Section 3.2 Bounded Relative Variance (BRV) specialization, and the worked examples
of Section 2.2 and Figure 1 are formalized. Section 3's cited descriptions of prior sampling
algorithms (SRA, GBAS, and $\mathcal{AA}$ from Dagum et al. 2000 and Huber 2017, presented without
proofs in the paper) and Section 4's empirical computational benchmarks on rectangular grids and
U.S. power transmission networks are not formalized.

## Module Structure

- `Papers/arxiv_1806_00917.lean`: Top-level re-export umbrella.
- `Papers/arxiv_1806_00917/Defs.lean`: Open spanning subgraphs, $\mathcal{K}$-terminal connectivity, reliability $r_G(P)$ and unreliability $u_G(P)$ (Eqs. 1–2), CNF encoding $F_{\mathcal{K}}$ (Eqs. 4–5), projected model counts $\#F$, and PAC / multiplicative approximation predicates (Eq. 3).
- `Papers/arxiv_1806_00917/PathCount.lean`: Lemma 1 (`lm:pathcount`) and Section 2.2 worked counting example.
- `Papers/arxiv_1806_00917/ChainGraph.lean`: Lemma 2 (`lm:chaingraph`) series-parallel chain multigraph for binary fractions $q = 0.b_1 \cdots b_m$ and worked witnesses ($q = 5/8$, $q = 3/4$).
- `Papers/arxiv_1806_00917/KRelNet.lean`: Theorem 3 (`th:3`) weighted-to-unweighted reduction, Algorithm 1 (`alg:relnet`) PAC transfer, multiplicative-vs-relative error comparison, and full Figure 1 witness ($u_G(P) = 33/64$, $\#F_{\mathcal{K}} = 33$).
- `Papers/arxiv_1806_00917/SampleComplexity.lean`: Appendix Lemmas 4–5 (`lemma:meanvar`, `lemma:boost_confidence`), Theorem 6 (`theom:markov`), Section 1 Bernoulli relative variance, Section 3.2 BRV corollary, and concrete Bernoulli witness.

## Main Results

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_1806_00917`) |
| :--- | :--- |
| Eqs. (1)–(2) (`eq:brutef`, `eq:probx`, L243–246) | `reliability`, `unreliability`, `realizationProb`, `reliability_eq_one_sub_unreliability` |
| Eq. (3) (`eq:pac`, L254) | `IsPACApprox`, `IsMultApprox` |
| Eqs. (4)–(5) (`eq-tran`, `eq-relnet`, L329–332) | `edgeConstraint`, `kRelNetCNF`, `projectedModels`, `projectedCount`, `card_kRelNetCNF_vars`, `length_kRelNetCNF` |
| Lemma 1 (`lm:pathcount`, L335–350) | `projectedModels_kRelNetCNF_eq_failureDomain`, `projectedCount_kRelNetCNF_eq_card_failureDomain`, `unreliability_half_eq_projectedCount_div` |
| Lemma 2 (`lm:chaingraph`, L356–361) | `chainGraph`, `chainGraph_reliability_half`, `chainGraph_unreliability_half`, `chainGraph_card_vertices_add_edges` |
| Theorem 3 (`th:3`, L365–373) & Algorithm 1 (`alg:relnet`, L375–387) | `kRelNetGraph`, `unreliability_kRelNetGraph_eq`, `kRelNet_unreliability_eq`, `kRelNet_pac_of_counter_pac`, `kRelNet_mult_of_counter_mult` |
| Multiplicative vs. relative error (§2.5, L388) | `one_sub_lt_inv_one_add`, `isPACApprox_of_strict_mult_approx`, `strict_rel_err_le_of_isMultApprox`, `exists_isPACApprox_not_isMultApprox` |
| Figure 1 worked example (`fig:relnet`, L269–324) | `fig1_chainGraph_five_eighths`, `fig1_diamond_kRelNet_witness` |
| Lemma 4 (`lemma:meanvar`, L779–805) | `sampleMean_integral_eq`, `sampleMean_variance_eq` |
| Lemma 5 (`lemma:boost_confidence`, L807–820) | `hasLaw_sum_bernoulli`, `prob_sum_bernoulli_le_half` |
| Theorem 6 (`theom:markov`, L823–855) | `binomial_lower_half_le`, `medianOfMeans_pac_general`, `medianOfMeans_pac_three_quarters`, `exists_pac_estimator_sample_complexity`, `markov_sample_complexity_bigO` |
| Bernoulli CMC & BRV corollaries (§1 L222, §3.2 L397) | `bernoulli_relative_variance`, `brv_block_size_le`, `theorem6_bernoulli_witness` |

## Implementation Notes

- **Multigraph carrier for Lemma 2 and Theorem 3**: When the binary representation
  $q = 0.b_1 \cdots b_m$ contains two consecutive ones ($b_k = b_{k+1} = 1$), the construction
  $\eta(k) = (v_{z_{k-1}}, v_{z_m + 1})$ produces parallel edges between the same endpoints (for
  instance, $q = 3/4 = 0.11_2$, witnessed by `chainGraph_parallel_three_quarters`). Representing
  networks as finite multigraphs `Graph α β` (`Mathlib.Combinatorics.Graph.Basic`) keeps all $m$
  edges distinct so both $r_G(P_{1/2}) = q$ and $|V| + |E| = z_m + 2 + m$ hold without exception.
- **Multiplicative-vs-relative boundary (§2.5, `main.tex:388`)**: For $\epsilon > 0$,
  $1 - \epsilon < 1/(1 + \epsilon)$ (`one_sub_lt_inv_one_add`), so the open multiplicative band
  $(u/(1+\epsilon), (1+\epsilon)u)$ lies strictly inside $((1-\epsilon)u, (1+\epsilon)u)$, giving
  `IsPACApprox` directly (`isPACApprox_of_strict_mult_approx`), while the closed multiplicative band
  $[u/(1+\epsilon), (1+\epsilon)u]$ bounds $\Pr(|\hat{u} - u|/u > \epsilon) \le \delta$
  (`strict_rel_err_le_of_isMultApprox`).
- **Explicit sample-size ceilings in Theorem 6 (`theom:markov`, `main.tex:823-855`)**:
  The formalization uses explicit integer ceilings $n = \max(1, \lceil 4 \sigma_Y^2 /
  (\epsilon^2 \mu_Y^2) \rceil)$ and $r = \lceil \frac{2}{\log(4/3)} \log(1/\delta) \rceil$, which
  guard the degenerate $\sigma_Y^2 = 0$ case (`0 < n`) and yield both the exact non-asymptotic
  bound `exists_pac_estimator_sample_complexity` and the explicit constant-factor bound
  `markov_sample_complexity_bigO` in the regime $\sigma_Y^2 / (\mu_Y^2 \epsilon^2) \ge 1$,
  $\delta \le 1/2$. The intermediate binomial inequality uses the factor $2^r$ (giving
  $(4s - 4s^2)^{r/2}$ as stated in the next line of the paper's proof, `main.tex:847-848`).
