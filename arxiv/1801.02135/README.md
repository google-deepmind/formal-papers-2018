# A Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chao Luo, Yih-Fang Huang, and Vijay Gupta, *A Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement* (`arXiv:1801.02135v1`).

## Source & Attribution

- **Title**: *A Consumer Behavior Based Approach to Multi-Stage EV Charging Station Placement*
- **Author(s)**: Chao Luo, Yih-Fang Huang, Vijay Gupta
- **Copyright**: Copyright © 2018 Chao Luo, Yih-Fang Huang, Vijay Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.02135 (`arXiv:1801.02135v1`); DOI: https://doi.org/10.1109/VTCSpring.2015.7145593; arXiv eess.SP (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live inside `namespace Papers.arxiv_1801_02135` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_1801_02135/Model.lean`](Papers/arxiv_1801_02135/Model.lean) — Multi-stage EV charging station placement model (Section II, equations (1)–(7)):
  - Binary station placement indicators `placementIndicator` and active station count `activeStationCount` over candidate locations `Fin L`.
  - Service provider revenue `providerRevenue` and profit `providerProfit` (equations (1)–(2)), including decomposition into gross electricity sales minus wholesale LMP purchase cost and setup cost (`providerProfit_eq_sales_sub_cost_sub_setup`).
  - Power grid disturbance metric `gridDisturbance` defined via squared Euclidean norms on `EuclideanSpace ℝ (Fin M)` (equation (3); `gridDisturbance_eq_sum`, `gridDisturbance_eq_zero_iff`).
  - Quality-of-Service metrics `avgDelayProb`, `avgServiceCoverage`, and upper-bound constraint `SatisfiesQoS` (equations (4), (7)).
  - Net utility `providerUtility` (equation (5)) and cumulative multi-stage placement constraint `IsStageExtension` (equation (6)).
- [`Papers/arxiv_1801_02135/NestedLogitDemand.lean`](Papers/arxiv_1801_02135/NestedLogitDemand.lean) — Consumer behavior nested logit model and charging demand forecast (Section III, equations (8)–(14)):
  - Generalized extreme value (GEV) cumulative distribution function `gevCDF` (equation (8); `gevCDF_pos`, `gevCDF_lt_one`).
  - Observable utility decomposition `nestObservableUtility`, `stationObservableUtility`, `totalObservableUtility`, destination proximity indicator `destIndicator`, and outside-good normalization `outsideGoodUtility` (equations (9)–(11)).
  - Nested logit station choice probability `nestedLogitProb` (equation (13)), positivity (`nestedLogitProb_pos`), total probability conservation (`sum_nestedLogitProb_eq_one`), and factorization `nestedLogitProb_eq_withinNest_mul_marginalNest` into within-nest conditional probability `withinNestChoiceProb` and upper-level nest probability `marginalNestChoiceProb` via `Finset.softmax` and `Finset.logSumExp`.
  - Price invariance of within-nest choice probabilities (`withinNestChoiceProb_price_invariant`) and exact partial derivative with respect to uniform retail price (`hasDerivAt_nestedLogitProb_price`).
  - Expected charging demand `expectedChargingDemand` (equation (14)) and total energy conservation (`sum_expectedChargingDemand_eq_total_energy`).
- [`Papers/arxiv_1801_02135/BayesianGame.lean`](Papers/arxiv_1801_02135/BayesianGame.lean) — Bayesian game formulation, Bertrand pricing first-order conditions, and Theorem 1 (Section IV, Assumptions 1–2, Theorem 1, equations (15)–(20)):
  - Competitor placement conjectures `expectedProviderRevenue` (Remark 1), `Binomial(2L, 0.5)` competitor station count distribution `binomialCompetitorCountMeasure` (Assumption 1), and expected net utility `expectedProviderUtility` (equation (19)).
  - Exact derivative of provider profit with respect to retail price (`hasDerivAt_providerProfit_price`) and Bertrand competition first-order conditions `SatisfiesBertrandFOC` (Assumption 2, equations (15)–(17)).
  - Nonnegative type space `NonnegTypeSpace`, decision hypervolume `decisionHypervolume` (equation (18)), and **Theorem 1** (`theorem1_strategy_decision_condition`, Strategy Decision Condition, equations (18)–(20)), together with best-response optimality (`isBestResponse_of_mem_decisionHypervolume` via `GameTheory.IsBestResponse`), uniqueness (`unique_optimal_strategy_of_mem_decisionHypervolume`), convexity (`convex_decisionHypervolume`), pairwise disjointness (`pairwiseDisjoint_decisionHypervolume`), and a concrete multi-provider non-vacuity verification (`benchmark_two_location_decisionHypervolume_nonempty`).

## Scope & Notes

- All mathematical models, equations, assumptions, and Theorem 1 from Sections II–IV of `arXiv:1801.02135v1` (`vtc2015.tex`) are formalized and proved under standard Lean axioms.
- Section V describes an agent-based simulation case study (Repast / MATPOWER on the San Pedro District of Los Angeles and the IEEE 118-bus test system, Table II) and qualitative empirical observations, which are numerical simulations rather than mathematical theorems.
- No mathematical discrepancies were identified in the compiled source.
