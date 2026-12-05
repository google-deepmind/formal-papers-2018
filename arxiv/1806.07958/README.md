# Analyzing stability of a delay differential equation involving two delays (`arXiv:1806.07958v1`)

Lean 4 formalization of Sachin Bhalekar, *Analyzing stability of a delay differential equation involving two delays* (`arXiv:1806.07958v1`, *Pramana - J. Phys.* 93, 24, 2019).

## Formalization Notes

1. **Section 5, Theorem 5.1, rounded numerical upper bounds on $\tau_2$**:
   - **Source statement**: For the integer-order ($\alpha = 1$) Uçar system
     $$\dot{x}(t) = \delta x(t-\tau_1) - \epsilon [x(t-\tau_2)]^3, \quad \delta > 0, \epsilon > 0,$$
     Theorem 5.1 (quoting [29] = Bhalekar 2014 and [24] = Li & Ruan 1999) states local asymptotic stability of the nontrivial equilibria $x^* = \pm\sqrt{\delta/\epsilon}$ whenever:
     - (i) $\tau_2 \in [0, 0.366667/\delta)$ (for arbitrary $\tau_1 \ge 0$), or
     - (ii) $\tau_2 \in [0.366667/\delta, 0.43521/\delta)$ and $\tau_1 \in [0, 0.0697127/\delta)$.
   - **Clarification**: The critical delay curve in Eq. (22) for $\alpha = 1$, $\delta = 1$, and rescaled frequency $w = v/\delta \in [2, 4]$ is
     $$\tau_2(w) = \frac{1}{w}\left(-\frac{\pi}{2} + \arccos\left(\frac{w^2 + 8}{-6w}\right)\right).$$
     Over $w \in [2, 4]$, the global minimum of $\tau_2(w)$ occurs near $w \approx 3.75007$ with value $\approx 0.36620606 < 0.366667$ (for example, at $w = 15/4 = 3.75$, $\tau_2(15/4) = \frac{4}{15}\arcsin(353/360) \approx 0.36620606 < 0.366667$), while at $w = 2\sqrt{2}$ (where $\tau_1(2\sqrt{2}) = 0$) the exact critical value is
     $$\tau_2(2\sqrt{2}) = \frac{\arccos(1/3)}{2\sqrt{2}} \approx 0.43520987568 < 0.43521.$$
     Because both intervals in Theorem 5.1 are half-open on the right with slightly rounded-up decimal endpoints, they include delay pairs at which purely imaginary characteristic roots ($\mathrm{Re}(\lambda) = 0$) already occur. In particular, for Case (i) there exists $\tau_1 > 0$ with $\tau_2 = \frac{4}{15\delta}\arcsin(353/360) \in [0, 0.366667/\delta)$ and root $\lambda = i \cdot \frac{15}{4}\delta$, and for Case (ii) at $\tau_1 = 0$ and $\tau_2 = \arccos(1/3)/(2\sqrt{2}\delta) \in [0.366667/\delta, 0.43521/\delta)$ the characteristic equation has root $\lambda = i \cdot 2\sqrt{2}\delta$.
   - **Formalization**:
     - [`ucar_thm3_case1_boundary_counterexample`](Papers/arxiv_1806_07958/IllustrativeExamples.lean) and [`ucar_thm3_case2_boundary_counterexample`](Papers/arxiv_1806_07958/IllustrativeExamples.lean) construct exact purely imaginary characteristic root witnesses inside the stated Case (i) and Case (ii) upper bounds.
     - [`ucar_sharp_stability_case1`](Papers/arxiv_1806_07958/IllustrativeExamples.lean) proves that every characteristic root $\lambda$ satisfies $\mathrm{Re}(\lambda) < 0$ for $\tau_1 \ge 0$ and $\tau_2 \in [0, 0.366155/\delta)$ (a certified safe lower bound below the true delay-independent threshold $\approx 0.36620606/\delta$), and [`ucar_sharp_stability_case2`](Papers/arxiv_1806_07958/IllustrativeExamples.lean) proves the same for $\tau_1 \in [0, 0.0697127/\delta)$ and $\tau_2 \in [0, 0.43520/\delta)$.

2. **Section 2, Definition 2.4, Eq. (3), regularity hypothesis for $I^\mu D^\mu f(t)$**:
   - **Source statement**: Definition 2.4 states the inversion identity $I^\mu D^\mu f(t) = f(t) - \sum_{k=0}^{m-1} \frac{f^{(k)}(0)}{k!} t^k$ (Eq. (3)) for $m - 1 < \mu \le m$ and $f \in C_{-1}^m$.
   - **Clarification**: Because Definitions 2.1–2.2 constrain $f^{(m)}$ only on $(0, \infty)$ (for instance, $f(t) = \sqrt{t}$ lies in $C_{-1}^1$ with $f'(t) = \frac{1}{2} t^{-1/2} \in C_{-1}$ without being differentiable at $t = 0$), evaluating the boundary derivatives $f^{(k)}(0)$ ($0 \le k < m$) requires right-hand limit regularity at $t = 0$.
   - **Formalization**: [`rlIntegral_caputoDerivOrderM`](Papers/arxiv_1806_07958/Preliminaries.lean) proves Eq. (3) under the stronger classical regularity assumption `ContDiff ℝ m f` (which implies $f \in C_{-1}^m$ via `isInCAlphaM_neg_one_of_contDiff`), and [`rlIntegral_caputoDerivOrderM_one`](Papers/arxiv_1806_07958/Preliminaries.lean) proves the $m = 1$ case under `ContDiffOn ℝ 1 f (Icc 0 t)`.

## Source & Attribution

- **Title**: *Analyzing stability of a delay differential equation involving two delays*
- **Author(s)**: Sachin Bhalekar
- **Copyright**: Copyright © 2018 Sachin Bhalekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.07958 (`arXiv:1806.07958v1`); DOI: https://doi.org/10.1007/s12043-019-1783-6; Pramana - J Phys 93, 24 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations live in `namespace Papers.arxiv_1806_07958` and are proved under standard Lean axioms.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers.arxiv_1806_07958.Preliminaries`](Papers/arxiv_1806_07958/Preliminaries.lean) | Section 2 | Function spaces `IsInCAlpha` ($C_\alpha$, Definition 2.1) and `IsInCAlphaM` ($C_\alpha^m$, Definition 2.2), Riemann--Liouville integral `rlIntegral` (Definition 2.3, Eq. (1)), Caputo derivative `caputoDerivOrderM` (Definition 2.4, Eq. (2)), power rule `rlIntegral_rpow` (Eq. (4)), and inversion identities `rlIntegral_caputoDerivOrderM`, `rlIntegral_caputoDerivOrderM_one` (Eq. (3)). |
| [`Papers.arxiv_1806_07958.StabilityAnalysis`](Papers/arxiv_1806_07958/StabilityAnalysis.lean) | Section 3 | Generalized two-delay Caputo equation `IsTwoDelayGDDESol` (Eq. (5)), equilibria `IsEquilibrium` (Eq. (6)), linearization `IsLinearizedTwoDelaySol` (Eq. (7)), characteristic polynomial `charPoly` (Eq. (8)), zero-delay asymptotic stability `zero_delay_asymptotically_stable` (Eqs. (9)–(10)), purely imaginary characteristic root equivalence `imag_charRoot_iff_trig_system` (Eqs. (11)–(13)), delay elimination identities `elim_tau2_eq`/`elim_tau1_eq` (Eq. (14)), and parametric critical delay curves `criticalTau1` (Eq. (15)) and `criticalTau2` (Eq. (16)). |
| [`Papers.arxiv_1806_07958.NumericalMethod`](Papers/arxiv_1806_07958/NumericalMethod.lean) | Section 4 | Equivalence of the two-delay Caputo initial value problem with the Volterra integral equation `gdde_ivp_iff_volterra` (Eq. (17)), product trapezoidal weights `prodTrapWeight` ($a_{j,n+1}$), discrete predictor-corrector step `IsProdTrapDiscreteSol` (Eq. (18)), weight sum identities `sum_prodTrapWeight` and `sum_mul_prodTrapWeight`, polynomial exactness `prodTrapQuad_const` and `prodTrapQuad_linear`, and weight positivity `prodTrapWeight_pos`. |
| [`Papers.arxiv_1806_07958.IllustrativeExamples`](Papers/arxiv_1806_07958/IllustrativeExamples.lean) | Section 5 | Fractional-order Uçar system `ucarRHS` (Example 5.1, Eq. (19)), equilibrium classification `ucar_isEquilibrium_iff`, zero-delay stability (`ucar_zero_delay_origin_unstable`, `ucar_zero_delay_nonzero_stable`), critical delay curves `ucarCriticalTau1`/`ucarCriticalTau2` (Eqs. (20)–(22)), sharp stability theorems (`ucar_sharp_stability_case1`, `ucar_sharp_stability_case2`) and boundary counterexamples (`ucar_thm3_case1_boundary_counterexample`, `ucar_thm3_case2_boundary_counterexample`) for Theorem 5.1, and fractional-order Ikeda equation `ikedaRHS` (Example 5.2, Eqs. (23)–(25)) with its seven equilibria (`ikeda_existsUnique_equilibria`) and zero-delay stability classification (`ikeda_zero_delay_stability_classification`, with $b = 24 \cos x_1 \in (-22.52, -22.48)$). |

## Scope

- Every definition, equation, proposition, example, and theorem in Sections 2–5 of `arXiv:1806.07958v1` is formalized and proved under standard Lean axioms.
- Figures 1–7 in Section 5 depict numerical trajectory simulations of the fractional Uçar and Ikeda equations using the product trapezoidal scheme in Section 4; the underlying critical curves, stability regions, and numerical scheme identities are formalized in `StabilityAnalysis.lean`, `NumericalMethod.lean`, and `IllustrativeExamples.lean`.
- Clarifications for the rounded numerical endpoints in Theorem 5.1 and the boundary regularity hypothesis in Definition 2.4, Eq. (3) are recorded in `## Formalization Notes`.
