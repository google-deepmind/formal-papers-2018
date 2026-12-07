# Sensitivity Analysis of a Stationary Point Set Map under Total Perturbations. Part 1: Lipschitzian Stability

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, *"Sensitivity Analysis of a Stationary Point Set Map under Total Perturbations. Part 1: Lipschitzian Stability"*, `arXiv:1811.05144v2`.

## Formalization Notes

1. **Example 4.3 (lines 926–944) and Remark 4.3 (lines 946–948) of `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`)**:
   - **Note**: In Example 4.3, the problem data are $f_0(x, w) = x^2(w - 2)$ and $F(x, w) = w(x - 1)$ on $X = \mathbb{R}$, $W = \mathbb{R}$ around $(\bar{x}, \bar{w}) = (1, 1)$. Evaluating the partial derivatives at $(\bar{x}, \bar{w}) = (1, 1)$ gives $\nabla_x f_0(1, 1) = 2 \cdot 1 \cdot (1 - 2) = -2$ and $\nabla_x F(1, 1) = 1 \neq 0$, so the unique Lagrange multiplier solving $\nabla_x f_0(1, 1) + \lambda \nabla_x F(1, 1) = 0$ is $\lambda = 2 > 0$ (placing $(1, 1)$ in the nondegenerate boundary case $\lambda > 0$ of Section 4 rather than the degenerate case $\lambda = 0$), and $\nabla^2_{xx} f_0(1, 1) = 2(1 - 2) = -2$ (rather than $-4$).
   - **Formalization**: The qualitative conclusion of Example 4.3 — that $S$ has the Aubin (Lipschitz-like) property around $(1, 1)$ even though $\nabla_w F(1, 1) = 1 - 1 = 0$ (Remark 4.3) — remains completely valid and is proved via Remark 4.1 (`NondegSuffCond` at $\lambda = 2$) in `Papers.arxiv_1811_05144.ex43_nondegSuffCond_and_hasAubinPropertyAt` (`Papers/arxiv_1811_05144/BoundaryExamples.lean`). For completeness, `Papers.arxiv_1811_05144.ex43Deg_degSuffCond_and_hasAubinPropertyAt` also formalizes the companion degenerate ($\lambda = 0$, $\nabla_w F(1, 1) = 0$) instance $f_0(x, w) = (x - 1)^2 + (w - 1)(x - 1)$ with $F(x, w) = w(x - 1)$ at $(1, 1)$, verifying Theorem 4.2(b) directly.

## Source & Attribution

- **Title**: Sensitivity Analysis of a Stationary Point Set Map under Total Perturbations. Part 1: Lipschitzian Stability
- **Authors**: Duong Thi Kim Huyen, Jen-Chih Yao, Nguyen Dong Yen
- **Copyright**: Copyright © 2018 Duong Thi Kim Huyen, Jen-Chih Yao, Nguyen Dong Yen (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1811.05144 (`arXiv:1811.05144v2`, published in *Journal of Optimization Theory and Applications* **181** (2019), 716–736, DOI `10.1007/s10957-018-1294-5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original paper and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1811_05144/*.lean` and `README.md`) is an AI-generated adaptation in which the mathematical definitions, lemmas, theorems, remarks, and worked examples of `arXiv:1811.05144v2` are translated and proved in Lean 4 under standard Lean axioms. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies the Aubin (Lipschitz-like) property of the stationary point set map
$$S(w) = \{x \in X \mid 0 \in \nabla_x f_0(x, w) + \partial_x \delta_{(-\infty, 0]}(F(x, w))\}$$
for $C^2$ scalar-constrained parametric optimization problems under total perturbations $w \in W$, where $X$ and $W$ are finite-dimensional real Hilbert spaces (specializing directly to $\mathbb{R}^n$ and $\mathbb{R}^d$).

All declarations live in `namespace Papers.arxiv_1811_05144` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical inner-product-space and variational-analysis carriers (`WithLp 2 (X × W)`, `VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone`, `VariationalAnalysis.innerRegularCoderivative`, `VariationalAnalysis.innerLimitingCoderivative`, `VariationalAnalysis.innerLimitingSubdiff`, `VariationalAnalysis.innerSecondOrderSubdiff`, and `VariationalAnalysis.HasAubinPropertyAt`).

See `## Formalization Notes` for a factual note regarding the Lagrange multiplier value $\lambda = 2 > 0$ in Example 4.3 (`arXiv:1811.05144v2`).

## Section-to-Module Map

| Paper section / result | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 2 (with $\widetilde{S}$ from Remark 3.3 and KKT multipliers from Section 4): Problem setup, $C(w)$, $\mathcal{D}$, $f$, $S(w)$, $\widetilde{S}(w, z)$, MFCQ, KKT multipliers, Robinson stability | `Papers/arxiv_1811_05144/Defs.lean` | `constraintSet`, `jointDomain`, `indicatorNonpos`, `compositeIndicator`, `stationarySet`, `extendedStationarySet`, `HasMFCQAt`, `IsLagrangeMultiplierAt`, `HasRobinsonStabilityAt`, `mem_stationarySet_iff_kkt_of_hasMFCQ` |
| Sections 2–4: Tangent/normal cones, block operators $A_1, A_2$, conditions `(C0)` and `(C1)`, Lee–Yen sets $\widehat{\Gamma}, \Gamma$, regularity predicates, graph closedness | `Papers/arxiv_1811_05144/Regularity.lean` | `tangentGradXSubspace`, `degConeDelta1`, `degConeDelta2`, `degConeDelta3`, `nondegMatA1`, `nondegMatA2`, `degMatA1`, `degMatA2`, `omega1`, `omega2`, `SatisfiesC0`, `SatisfiesC1`, `leeYenLowerEst`, `leeYenUpperEst`, `InteriorSuffCond`, `InteriorCQ`, `InteriorNecCond`, `NondegSuffCond`, `NondegCQ`, `NondegNecCond`, `DegCQ`, `DegSuffCond`, `DegNecCond`, `isClosed_graph_stationarySet_of_hasMFCQAt` |
| Section 2: Lemma 2.1 (second-order subdifferential of $\delta_{(-\infty, 0]} \circ F$) | `Papers/arxiv_1811_05144/SubmersionCoderivative.lean` | `innerRegularCoderivative_smul_subdiff_Iic_zero_iff`, `innerLimitingCoderivative_smul_subdiff_Iic_zero_iff`, `innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt`, `innerSecondOrderSubdiff_compositeIndicator_subset_of_hasMFCQAt` |
| Section 2 & Remark 3.1: Lemma 2.2 (Levy–Mordukhovich estimate), Lemma 2.3 (Lee–Yen estimates), `(C1) ↔ (C0)` | `Papers/arxiv_1811_05144/CoderivativeCalculus.lean` | `innerRegularCoderivative_partialSubdiffX_eq_of_hasMFCQAt`, `innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt`, `satisfiesC1_iff_satisfiesC0_of_hasMFCQAt`, `leeYenLowerEst_subset_innerRegularCoderivative_stationarySet`, `innerLimitingCoderivative_stationarySet_subset_leeYenUpperEst_of_satisfiesC1`, `innerLimitingCoderivative_stationarySet_subset_of_satisfiesC0` |
| Section 3: Theorem 3.1(a)–(c), Remark 3.3 ($\widetilde{S}$) | `Papers/arxiv_1811_05144/InteriorPoints.lean` | `eventually_stationarySet_inter_eq_partialGradX_eq_zero`, `omega2_eq_singleton_zero_of_lt`, `interiorNecCond_of_hasAubinPropertyAt_stationarySet_of_lt`, `hasAubinPropertyAt_stationarySet_of_interiorSuffCond_of_lt`, `hasAubinPropertyAt_stationarySet_iff_interiorNecCond_of_interiorCQ_of_lt`, `hasAubinPropertyAt_extendedStationarySet_iff_interiorSuffCond_of_lt` |
| Section 4 (nondegenerate boundary case, $F(\bar{x}, \bar{w}) = 0$, $\lambda > 0$): Theorem 4.1, Remark 4.1 | `Papers/arxiv_1811_05144/NondegenerateBoundary.lean` | `omega2_eq_of_nondeg_of_inner_eq_zero`, `satisfiesC0_iff_nondegCQ_of_nondeg`, `leeYenUpperEst_eq_of_nondeg`, `leeYenLowerEst_eq_of_nondeg`, `nondegNecCond_of_hasAubinPropertyAt_stationarySet_of_nondeg`, `hasAubinPropertyAt_stationarySet_iff_nondegNecCond_of_nondegCQ`, `hasAubinPropertyAt_stationarySet_of_nondegSuffCond` |
| Section 4 (degenerate boundary case, $F(\bar{x}, \bar{w}) = 0$, $\lambda = 0$): Theorem 4.2(a)–(b) | `Papers/arxiv_1811_05144/DegenerateBoundary.lean` | `omega2_eq_of_deg_of_inner_eq_zero`, `omega2_eq_of_deg_of_inner_pos`, `omega2_eq_of_deg_of_inner_neg`, `satisfiesC0_of_degCQ`, `leeYenUpperEst_eq_of_deg`, `leeYenLowerEst_eq_of_deg`, `degNecCond_of_hasAubinPropertyAt_stationarySet_of_deg`, `hasAubinPropertyAt_stationarySet_of_degSuffCond` |
| Section 3: Examples 3.1, 3.2, 3.3, 3.4 | `Papers/arxiv_1811_05144/InteriorExamples.lean` | `ex31_interiorSuffCond_and_hasAubinPropertyAt`, `ex32_not_interiorNecCond_and_not_hasAubinPropertyAt`, `ex33_not_interiorCQ_and_hasAubinPropertyAt`, `ex34_interiorNecCond_and_not_hasAubinPropertyAt` |
| Section 4: Examples 4.1, 4.2, 4.3, Remark 4.3 | `Papers/arxiv_1811_05144/BoundaryExamples.lean` | `ex41_nondegSuffCond_and_hasAubinPropertyAt`, `ex42_nondegNecCond_and_not_hasAubinPropertyAt`, `ex43_nondegSuffCond_and_hasAubinPropertyAt`, `ex43Deg_degSuffCond_and_hasAubinPropertyAt` |
