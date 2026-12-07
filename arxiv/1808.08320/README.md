# Formalization of `arXiv:1808.08320v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Yunyi Zhang, Jiazheng Liu, Zexin Pan, and Dimitris N. Politis, *"$L_p$ and almost sure convergence of estimation on heavy tail index under random censoring"* (`arXiv:1808.08320v1`, `Draft_2_Tail_Index.tex`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalized source: Yunyi Zhang, Jiazheng Liu, Zexin Pan, and Dimitris N. Politis, *"$L_p$ and almost sure convergence of estimation on heavy tail index under random censoring"* (`arXiv:1808.08320v1`, `Draft_2_Tail_Index.tex`).

None.

## Source & Attribution

- **Title**: *$L_p$ and almost sure convergence of estimation on heavy tail index under random censoring*
- **Author(s)**: Yunyi Zhang, Jiazheng Liu, Zexin Pan, Dimitris N. Politis
- **Copyright**: Copyright © 2018 Yunyi Zhang, Jiazheng Liu, Zexin Pan, Dimitris N. Politis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1808.08320 (`arXiv:1808.08320v1`); arXiv math.ST (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_1808_08320/Defs.lean` — Right-censored sample $Z_i = \min(X_i, Y_i)$, uncensored event indicator $\delta_i = \mathbf{1}_{X_i \le Y_i}$, standing assumptions A1–A3 (`AssumptionA1`, `AssumptionA2`, `AssumptionA3`), threshold-sequence regimes (`ConditionSTA3`, `ConditionSTLog`, `ConditionST`, Definition 2 / Eq. (9)), empirical tail functions $\widehat{p}(t), \widehat{q}(t)$ (Definition 1 / Eqs. (6)–(7)), intermediate estimators $\widehat{\rho}, \widehat{\zeta}$ (Definitions 2–3 / Eqs. (8), (10)), truncation threshold $H_n = 1 / \log(\log n)$, heavy-tail index estimator $\widehat{\gamma}_X = (\widehat{\zeta} / \widehat{\rho})\mathbf{1}_{\widehat{\rho} \ge H_n}$, and finite-sample relative error $\delta = |\widehat{\gamma}_X - \gamma_X| / \gamma_X$.
- `Papers/arxiv_1808_08320/MartingaleBound.lean` — Empirical indicator averages, discrete Burkholder–Davis–Gundy martingale $L^m$ concentration (Lemma 3), continuous Minkowski integral inequality on $(t, \infty)$, and polynomial-moment Borel–Cantelli almost-sure convergence criterion.
- `Papers/arxiv_1808_08320/LogGamma.lean` — Log-gamma probability density and survival function (Eq. (62)), verification of second-order slow variation (`ConditionA2` with $\kappa = 1$, Theorem 7), canonical Kolmogorov infinite-product model on $\mathbb{N} \oplus \mathbb{N} \to \mathbb{R}$, and joint satisfiability of all hypotheses in Table 2 Case 1.
- `Papers/arxiv_1808_08320/RegularVariationTail.lean` — Censored tail index $\gamma_Z = \gamma_X \gamma_Y / (\gamma_X + \gamma_Y)$, regular variation of $P_Z$ (Lemma 1), polynomial Karamata envelope (Lemma 2), tail-integral expectation asymptotic (Lemma 4), and uncensored upper-tail expectation bias bound (Eqs. (21) and (23)).
- `Papers/arxiv_1808_08320/LpConvergence.lean` — Threshold-sequence lower bounds (Eq. (25)), truncated reciprocal $L^m$ concentration (Eq. (26)), $L^m$ convergence of $\widehat{\rho}$ (Theorem 3), and $L^m$ convergence of $\widehat{\zeta}$ (Eq. (42) and Theorem 4).
- `Papers/arxiv_1808_08320/MainTheorems.lean` — Vasiliev (2014) truncated-ratio $L^q$ bound (Eqs. (44)–(45)), Main Theorem 1 (Theorem 1), almost sure convergence of $\widehat{\rho}$ (Theorem 5) and $\widehat{\zeta}$ (Theorem 6), Main Theorem 2 (Theorem 2), and end-to-end instantiation on Table 2 Case 1.

## Paper-to-Lean Fidelity Table

| Paper Ref | Informal Statement | Lean Declaration | Formal Statement Summary | Match | Gap / Reason | Audit |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Assumptions A1–A3; Definition 2 (Eq. (9)) | Standing assumptions A1–A3 and threshold regimes $(t(n), s(n))$ | `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, `ConditionSTA3`, `ConditionSTLog`, `ConditionST` | Mutually independent i.i.d. sequences $(X_i), (Y_i)$ with regularly varying tails, second-order slow variation, $\min(\gamma_X, \gamma_Y) \ge 2\gamma_0$, and polynomial/logarithmic $(t(n), s(n))$ schedules | Exact | None | Verified |
| Table 1; Definitions 1–3 (Eqs. (6)–(8), (10)) | Empirical tails $\widehat{p}, \widehat{q}$, estimators $\widehat{\rho}, \widehat{\zeta}$, truncation $H_n$, estimator $\widehat{\gamma}_X$, and relative error $\delta$ | `pHat`, `qHat`, `rhoHat`, `zetaHat`, `truncationThreshold`, `tailIndexEstimator`, `relativeError`, `integral_Ioi_pHat_div`, `zetaHat_eq_sum_log` | Exact sample-mean and truncated ratio definitions with $0 \cdot \infty = 0$ indicator convention and Fubini log-sum identity | Exact | None | Verified |
| Lemma 1 | Censored minimum $Z = \min(X, Y)$ has tail index $\gamma_Z = \gamma_X\gamma_Y/(\gamma_X+\gamma_Y)$ and $L_Z = L_X L_Y$ satisfies A2 | `gammaZ`, `one_div_gammaZ`, `ConditionA2.mul`, `AssumptionA1.tailProb_censoredSample_eventually_rpow` | Proves $P_Z(x) = L_Z(x) x^{-1/\gamma_Z}$ eventually and `ConditionA2 (fun x ↦ LX x * LY x) κ` | Exact | None | Verified |
| Lemma 2 | Under A2, $x^{-\varepsilon} \le L_K(x) \le x^\varepsilon$ eventually for every $\varepsilon > 0$ | `ConditionA2.eventually_abs_log_le_mul_log`, `ConditionA2.eventually_rpow_neg_le_le_rpow`, `AssumptionA1.tailProb_censoredSample_eventually_ge_rpow_of_assumptionA3` | Derives polynomial Karamata bounds and A3 lower bound $P_Z(x) \ge x^{-(1/\gamma_0 + \varepsilon)}$ | Exact | None | Verified |
| Lemma 3 | Empirical indicator $L^m$ concentration $\|\widehat{r} - r\|_m \le C_m (r(1-r))^{1/m} / \sqrt{n}$ for $m \ge 2$ | `burkholderIndicatorConst`, `lpNorm_empiricalIndicator_sub_le`, `exists_burkholder_empiricalIndicator_bound` | Martingale difference construction with discrete Burkholder–Davis–Gundy inequality | Exact | None | Verified |
| Theorem 3 | Under A1, A2, and $m \ge 2$, $\|\widehat{\rho} - \gamma_Y/(\gamma_X+\gamma_Y)\|_m = O((s(n)\sqrt{n})^{-1} + (P_Z(t(n))\sqrt{n})^{-1} + \log^{-\kappa} t(n))$ | `lpNorm_rhoHat_sub_isBigO`, `lpNorm_rhoHat_sub_isBigO_of_conditionSTA3`, `lpNorm_rhoHat_sub_isBigO_of_conditionSTLog` | Proves general $L^m$ rate plus $O(\log^{-\kappa} n)$ under A3 and $O((\log\log n)^{-\kappa})$ without A3 | Exact | None | Verified |
| Lemma 4 | Under A1, A2, $P_Z(t)^{-1}\int_t^\infty (P_Z(y)/y)\,dy = \gamma_Z + O(\log^{-\kappa} t)$ | `integral_Ioi_tailProb_div_sub_gammaZ_isBigO` | Proves $O(\log^{-\kappa} t)$ deterministic tail-integral bias bound | Exact | None | Verified |
| Theorem 4 | Under A1, A2, and $m \ge 2$, $\|\widehat{\zeta} - \gamma_Z\|_m = O((s(n)\sqrt{n})^{-1} + (P_Z(t(n))\sqrt{n})^{-1} + \log^{-\kappa} t(n))$ | `lpNorm_integral_Ioi_pHat_sub_isBigO`, `lpNorm_zetaHat_sub_isBigO`, `lpNorm_zetaHat_sub_isBigO_of_conditionSTA3`, `lpNorm_zetaHat_sub_isBigO_of_conditionSTLog` | Proves continuous Minkowski tail-integral fluctuation bound and $L^m$ convergence of $\widehat{\zeta}$ | Exact | None | Verified |
| Theorem 1 | Main Theorem 1: under A1–A3, $H_n = (\log\log n)^{-1}$, and $m \ge 4$, $\|\widehat{\gamma}_X - \gamma_X\|_{m/2} = O(\log^{-\kappa} n)$ | `vasiliev_truncated_ratio_moment_le`, `lpNorm_tailIndexEstimator_sub_isBigO` | Combines truncated-ratio $L^{m/2}$ decomposition with $L^m$ rates of $\widehat{\zeta}, \widehat{\rho}$ | Exact | None | Verified |
| Theorem 5 | Under A1–A3 and the Definition 2 A3 schedule, $\widehat{\rho}_n \to_{\text{a.s.}} \gamma_Y/(\gamma_X+\gamma_Y)$ | `ae_tendsto_rhoHat` | Polynomial-moment Borel–Cantelli almost-sure convergence of $\widehat{\rho}_n$ | Exact | None | Verified |
| Theorem 6 | Under A1–A3 and the Definition 2 A3 schedule, $\widehat{\zeta}_n \to_{\text{a.s.}} \gamma_Z$ | `ae_tendsto_zetaHat` | Polynomial-moment Borel–Cantelli almost-sure convergence of $\widehat{\zeta}_n$ | Exact | None | Verified |
| Theorem 2 | Main Theorem 2: under A1–A3 and $H_n = (\log\log n)^{-1}$, $\widehat{\gamma}_X \to_{\text{a.s.}} \gamma_X$ | `ae_tendsto_tailIndexEstimator` | Combines Theorems 5 and 6 with $H_n \to 0$ for almost-sure convergence of $\widehat{\gamma}_X$ | Exact | None | Verified |
| Theorem 7; Section 4 (Eq. (62), Table 2 Case 1) | Log-gamma distribution satisfies A2 ($\kappa = 1$); Table 2 Case 1 ($\gamma_X = \gamma_Y = 2$, $\beta_X = 6/5$, $\beta_Y = 7/5$) satisfies A1–A3 and `ConditionSTA3` | `logGammaMeasure`, `survivalFun_logGammaMeasure_eq`, `conditionA2_logGammaSlowVarying`, `logGammaCensoredMeasure`, `assumptionA2_logGammaCensoredMeasure`, `table2_case1_assumptions`, `table2_case1_main_theorems` | Proves Theorem 7 for general log-gamma ($\alpha > 0, \beta > 0$) and verifies all hypotheses and main theorems on Table 2 Case 1 | Exact | None | Verified |
