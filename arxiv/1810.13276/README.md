# On the Calculation of Differential Parametrizations for the Feedforward Control of an Euler–Bernoulli Beam

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor coefficient scaling discrepancies appear in the compiled LaTeX source (`ECC2019_Arxiv.tex`, `arXiv:1810.13276v1`):

1. **Section 4.1, Equations (26) and (27) (`ECC2019_Arxiv.tex`, lines 533–534)**:
   - **Note**: Substituting $c_{k,0} = \frac{(-1)^k}{(4k)!} c_{0,0}$ (Equation (22)) and $d_{k,0} = -\frac{4k(-1)^k}{3(4k)!} c_{0,0}$ (Equation (23)) into Equation (12), $c_{k,i} = (-1)^i \frac{2!}{(4i+2)!} c_{k-i,0}$ and $d_{k,i} = (-1)^i \frac{3!}{(4i+3)!} d_{k-i,0}$, gives
     $$c_{k,i} = \frac{2(-1)^k}{(4i+2)!(4(k-i))!} c_{0,0}, \qquad d_{k,i} = -\frac{8(-1)^k(k-i)}{(4i+3)!(4(k-i))!} c_{0,0},$$
     whereas Equations (26) and (27) print prefactors $4$ and $-16$ (already incorporating the factor $2$ from the specialization $c_{0,0} = 2$ on line 537) while retaining the symbolic factor $c_{0,0}$. At the specialized value $c_{0,0} = 2$, the prefactors evaluate to $4(-1)^k$ and $-16(-1)^k(k-i)$, so Equations (28a) and (28b) (lines 540–541) are mutually consistent and satisfy $\partial_z^2 w(1, t) = u(t)$.
   - **Counterexample and formalization**: At $c_{0,0} = 1$, the true polynomial coefficients are $c_{0,0} = 1$ and $d_{1,0} = \frac{1}{18}$, whereas the printed formulas with prefactors $4$ and $-16$ evaluate to $2 \ne 1$ and $\frac{1}{9} \ne \frac{1}{18}$. The counterexample (`erratum_rudolph_coeff_scaling_counterexample`), the repaired general-$c_0$ formulas (`coeffC_rudolphSeq`, `coeffD_rudolphSeq`), and the $c_{0,0} = 2$ series identities (`rudolphSeriesDeflection_eq_series`, `rudolphSeriesInput_eq_series`) are formalized in [`Papers/arxiv_1810_13276/NotableParametrizations.lean`](Papers/arxiv_1810_13276/NotableParametrizations.lean).

2. **Section 4.2, Equations (32b) and (33) (`ECC2019_Arxiv.tex`, lines 596 and 622)**:
   - **Note**: For $(c_{0,0}, c_{1,0}, c_{2,0}, \ldots) = (\frac{1}{2}, 0, 0, \ldots)$ (Equation (30)), line 591 derives $d_{k,0} = \frac{1}{2}\eta_k$ and $\beta_{2k} = \frac{1}{2}\mu_k$ for $k \ge 0$. Equation (32b) (line 596) omits the factor $\frac{1}{2}$ and writes $u(t) = \sum_{k=0}^\infty \mu_k y^{(2k)}(t)$ rather than $u(t) = \frac{1}{2}\sum_{k=0}^\infty \mu_k y^{(2k)}(t)$. The same omission carries over to the least-term summation control formula in Equation (33) (line 622), which writes $u(t) = \sum_{k=0}^{n_t} \mu_k y^{(2k)}(t)$ rather than $u(t) = \frac{1}{2}\sum_{k=0}^{n_t} \mu_k y^{(2k)}(t)$ (the truncation inequality $|\mu_{n_t+1} y^{(2(n_t+1))}(t)| > |\mu_{n_t} y^{(2n_t)}(t)|$ on line 627 is scale-invariant and unaffected).
   - **Counterexample and formalization**: At the steady-state trajectory $y(t) \equiv 1$ ($t = 0$), the deflection series in Equation (32a) evaluates to $w(z, 0) = \frac{1}{2} z^2$ with free-end bending moment $\partial_z^2 w(1, 0) = 1$, whereas the unscaled formula gives $u(0) = \mu_0 = 2 \ne 1$, violating the boundary condition $\partial_z^2 w(1, t) = u(t)$ (Equation (1b)). The counterexample (`erratum_bendingMoment_paper_bc_counterexample`), the repaired input series (`bendingMomentSeriesInputRepaired`, `bendingMomentSeriesInputRepaired_eq_series`), and the repaired least-term summation control incorporating the $\frac{1}{2}$ factor from $\beta_{2k} = \frac{1}{2}\mu_k$ (`leastTermControl`, `leastTermControl_const`) are formalized in [`Papers/arxiv_1810_13276/NotableParametrizations.lean`](Papers/arxiv_1810_13276/NotableParametrizations.lean).

3. **Section 4.1, Flat Parametrization PDE Solution Regularity at $t = 0$ (`ECC2019_Arxiv.tex`, lines 187–193 and 539–551)**:
   - **Note**: In `IsGevreyOnHalfLine` (Definition 1, Equation (3)), `rudolphSeriesDeflection`, and `rudolphSeriesInput` (Equations (28a)–(28b)), derivatives of $y$ are evaluated with Mathlib's unrestricted two-sided `iteratedDeriv m y t`, whereas `IsEulerBernoulliBeamSolution` evaluates time derivatives on $[0, \infty)$ using `iteratedDerivWithin 2 (w z) (Set.Ici 0) t`. Without continuity of derivatives from the left at $t = 0$ (for example, $y(t) = \cos t - 1$ for $t \ge 0$ and $0$ for $t < 0$, which satisfies `IsGevreyOnHalfLine 1 y` yet has `iteratedDeriv 2 y 0 = 0` while $\lim_{t \to 0^+} y''(t) = -1$), the two-sided series evaluated at $t = 0$ fails to be right-continuous.
   - **Formalization**: `rudolph_isEulerBernoulliBeamSolution` assumes `hy : IsGevreyOnHalfLine γ y` on $[0, \infty)$ (matching `rudolph_summable_of_isGevreyOnHalfLine`) together with the minimal one-point endpoint regularity hypothesis `hy0 : ContDiffAt ℝ ∞ y 0` so that two-sided derivatives at $t = 0$ agree with the half-line derivatives from $[0, \infty)$, without requiring Gevrey bounds on $(-\infty, 0)$. This holds automatically for every globally $C^\infty$ trajectory on $\mathbb{R}$, including `referenceTrajectory σ T` in `rudolph_flat_transition`.

4. **Section 4.2, Non-Flatness Divergence Criterion (`ECC2019_Arxiv.tex`, lines 598–607 and 649–652)**:
   - **Note**: The informal discussion on lines 598–607 states that Equation (32b) cannot converge for any non-analytic Gevrey-$\gamma$ ($\gamma > 1$) function $y(t)$ (an arbitrary non-analytic smooth function on $\mathbb{R}^+$ that vanishes identically on a subinterval trivially converges on that subinterval).
   - **Formalization**: The divergence argument is formalized sharply via the Baire-category analyticity criterion (`exists_subinterval_analyticOn_of_even_deriv_bound` and `not_summable_even_deriv_series_of_lower_bound` in [`Papers/arxiv_1810_13276/GevreyTransition.lean`](Papers/arxiv_1810_13276/GevreyTransition.lean)) for every $C^\infty$ trajectory that fails real-analyticity on every open subinterval of an open domain $I$, and directly for the equilibrium-transition family `referenceTrajectory σ T` ($\Phi_\sigma(t/T)$, Equation (34)) of every Gevrey order $\gamma = 1 + 1/\sigma > 1$ ($\sigma > 0, T > 0$) in `not_summable_referenceTrajectory` and `bendingMoment_not_flat`.

## Source & Attribution

- **Title**: *On the Calculation of Differential Parametrizations for the Feedforward Control of an Euler-Bernoulli Beam*
- **Author(s)**: Bernd Kolar, Nicole Gehring, Markus Schöberl
- **Copyright**: Copyright © 2018 Bernd Kolar, Nicole Gehring, Markus Schöberl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.13276 (`arXiv:1810.13276v1`); DOI: https://doi.org/10.1007/978-3-030-79325-8_11; arXiv math.OC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This repository formalizes the mathematical definitions, recurrences, classification theorems, convergence and divergence analyses, and explicit differential parametrizations of the boundary-actuated Euler–Bernoulli beam from Sections 2–4 of Kolar, Gehring, and Schöberl (`arXiv:1810.13276v1`). Every definition, lemma, proposition, theorem, and corollary in the compiled LaTeX source (`ECC2019_Arxiv.tex`) is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- **Scope notes**:
  - Minor coefficient scaling discrepancies (Equations (26)–(27) in Section 4.1 and Equations (32b) and (33) in Section 4.2) and analytic boundary/scope clarifications (Section 4.1 $t = 0$ smoothness guard and Section 4.2 divergence scope) are documented with machine-checked counterexamples and amended statements in `## Formalization Notes` and [`Papers/arxiv_1810_13276/NotableParametrizations.lean`](Papers/arxiv_1810_13276/NotableParametrizations.lean).
  - The qualitative numerical simulation plots in Figures 1–2 (`Balken_w_z_t`, `Balken_y_t`) are descriptive illustrations rather than formal mathematical claims and are outside theorem scope; all underlying mathematical definitions (`PhiSigma`, `referenceTrajectory`, `leastTermIndex`, `leastTermControl`) are formalized.

## Module Map

All declarations live under `namespace Papers.arxiv_1810_13276`:

- [`Papers/arxiv_1810_13276/BeamAnsatz.lean`](Papers/arxiv_1810_13276/BeamAnsatz.lean): Section 2 (Equations (1)–(7), Definition 1, Remark 2, and Footnote 1) — normalized and physical-parameter Euler–Bernoulli beam PDE and boundary conditions (`IsEulerBernoulliBeamSolution`, `IsPhysicalEulerBernoulliBeamSolution`, `physical_scaling_iff`), Gevrey regularity on $[0, \infty)$ and real-analytic equilibrium-transition obstruction at order $\gamma = 1$ (`IsGevreyOnHalfLine`, `isGevreyOnHalfLine_one_analyticOn`, `isGevreyOnHalfLine_one_eq_const_of_eqOn_Ioo`), formal differential parametrizations (`IsFormalDiffParam`, `beam_bvp_fourth_order_unique`, `formal_series_satisfies_beam`), and even-order polynomial profiles (`IsEvenFormalDiffParam`, `alphaEven_zero_eq`, `alphaEvenPoly`).
- [`Papers/arxiv_1810_13276/ConvolutionSequences.lean`](Papers/arxiv_1810_13276/ConvolutionSequences.lean): Sections 3–4 — recursive discrete convolution kernels $\eta_k$ (`beamEta`, Equation (16)) and $\mu_k$ (`beamMu`, Equation (19)), Cauchy-product identities (Equations (21) and (24)), closed-form Bernoulli and secant/Euler number formulas (`beamEta_eq_bernoulli`, `beamMu_eq_eulerNumber`), strict positivity (`beamMu_pos`), and exponential lower bounds (`beamMu_lower_bound`).
- [`Papers/arxiv_1810_13276/ParametrizationClassification.lean`](Papers/arxiv_1810_13276/ParametrizationClassification.lean): Section 3 — stepwise and closed-form polynomial coefficient recurrences (Equations (9)–(14)), unique determination from $(c_{k,0})_{k \in \mathbb{N}}$ (`formalDiffParam_unique_of_c0`, Theorem 3), the bijection $(\mathbb{N} \to \mathbb{R}) \simeq \mathrm{EvenFormalDiffParam}$ (`evenFormalDiffParamEquiv`, Corollary 4), and discrete convolution representations for $(d_{k,0})$ and $(\beta_{2k})$ (`eq_coeffD0_of_recurrence`, `eq_coeffBetaEven_of_recurrence`, Lemmas 5–6, Equations (15)–(16) and (18)–(19)).
- [`Papers/arxiv_1810_13276/GevreyTransition.lean`](Papers/arxiv_1810_13276/GevreyTransition.lean): Section 4.2 — Gevrey-$(1 + 1/\sigma)$ bump and step functions (`phiSigma`, `PhiSigma`), finite-time transition trajectory (`referenceTrajectory`, Equation (34)), and the Baire-category divergence theorem for exponentially lower-bounded even-derivative series (`exists_subinterval_analyticOn_of_even_deriv_bound`, `not_summable_even_deriv_series_of_lower_bound`, `not_summable_referenceTrajectory`).
- [`Papers/arxiv_1810_13276/NotableParametrizations.lean`](Papers/arxiv_1810_13276/NotableParametrizations.lean): Section 4 (Equations (21)–(33)) — Rudolph's flat parametrization (`rudolphSeq`, `rudolphParam`), Gevrey-$\gamma$ ($\gamma < 2$) convergence and classical smooth beam transitions (`rudolph_summable_of_isGevreyOnHalfLine`, `rudolph_isEulerBernoulliBeamSolution`, `rudolph_flat_transition`), the clamped bending-moment parametrization (`bendingMomentSeq`, `bendingMomentParam`), non-flatness on non-analytic Gevrey trajectories (`bendingMoment_not_flat`), and least-term summation control (`leastTermIndex`, `leastTermControl`).

## Correspondence Table

Compiled theorem, definition, lemma, corollary, remark, and equation numbers follow `ECC2019_Arxiv.tex` (`arXiv:1810.13276v1`):

| Paper item | Source location | Lean declaration (`Papers.arxiv_1810_13276.*`) |
| --- | --- | --- |
| Normalized Euler–Bernoulli beam, Equations (1a)–(1b) | `ECC2019_Arxiv.tex:144-153` | `IsEulerBernoulliBeamSolution` |
| Physical beam scaling, Footnote 1 & Remark 7 | `ECC2019_Arxiv.tex:156-163`, `653-659` | `IsPhysicalEulerBernoulliBeamSolution`, `physical_scaling_iff` |
| Formal series ansatz, Equations (2a)–(2b) | `ECC2019_Arxiv.tex:167-178` | `IsFormalDiffParam`, `formal_series_satisfies_beam` |
| **Definition 1** (Gevrey class $\gamma$), Equation (3) | `ECC2019_Arxiv.tex:187-193` | `IsGevreyOnHalfLine`, `isGevreyOnHalfLine_one_analyticOn` |
| **Remark 2** (Linear span / solvability) | `ECC2019_Arxiv.tex:204-210` | `beam_bvp_fourth_order_unique`, `isFormalDiffParam_unique_of_beta` |
| Fourth-order ODE & BCs for $\alpha_k$, Equations (4a)–(4b) | `ECC2019_Arxiv.tex:218-230` | `IsFormalDiffParam`, `isFormalDiffParam_odd_eq_zero` |
| Even-order ansatz & polynomials, Equations (5a)–(7) | `ECC2019_Arxiv.tex:246-271` | `IsEvenFormalDiffParam`, `alphaEven_zero_eq`, `alphaEvenPoly` |
| Stepwise recurrences, Equations (8)–(11) | `ECC2019_Arxiv.tex:289-307` | `coeffC_recurrence_var1`, `coeffD_recurrence_var1`, `coeffD_zero_recurrence_var1`, `coeffC_zero_recurrence_var1` |
| Closed-form coefficients & recurrences, Equations (12)–(14) | `ECC2019_Arxiv.tex:322-334` | `coeffC`, `coeffD`, `coeffD_zero_recurrence_var2`, `coeffC_zero_recurrence_var2`, `isEvenFormalDiffParam_alphaEvenOfC0` |
| **Theorem 3** (Unique determination from $(c_{k,0})$) | `ECC2019_Arxiv.tex:336-350` | `formalDiffParam_unique_of_c0` |
| **Corollary 4** (Bijection with $\mathbb{N} \to \mathbb{R}$) | `ECC2019_Arxiv.tex:353-366` | `EvenFormalDiffParam`, `evenFormalDiffParamEquiv` |
| **Lemma 5** (Convolution for $(d_{k,0})$), Equations (15)–(17) | `ECC2019_Arxiv.tex:392-421` | `beamEta`, `coeffD0`, `eq_coeffD0_of_recurrence`, `sum_beamEta_mul_alt_inv_factorial` |
| **Lemma 6** (Convolution for $(\beta_{2k})$), Equations (18)–(20) | `ECC2019_Arxiv.tex:424-458` | `beamMu`, `coeffBetaEven`, `eq_coeffBetaEven_of_recurrence`, `sum_beamMu_mul_alt_inv_factorial` |
| Bernoulli & Euler closed forms for $\eta_k, \mu_k$ | `ECC2019_Arxiv.tex:459-471` | `beamEta_eq_bernoulli`, `beamMu_eq_eulerNumber` |
| Flat parametrization & coefficients, Equations (21)–(27) | `ECC2019_Arxiv.tex:492-537` | `rudolphSeq`, `rudolphParam`, `coeffD0_rudolphSeq`, `coeffBetaEven_rudolphSeq`, `coeffC_rudolphSeq`, `coeffD_rudolphSeq`, `erratum_rudolph_coeff_scaling_counterexample` |
| Flat beam series & Gevrey $\gamma < 2$ convergence, Equations (28a)–(28b) | `ECC2019_Arxiv.tex:538-551` | `rudolphSeriesDeflection`, `rudolphSeriesInput`, `rudolph_summable_of_isGevreyOnHalfLine`, `rudolph_isEulerBernoulliBeamSolution`, `rudolph_flat_transition` |
| Clamped bending moment interpretation, Equations (29)–(31) | `ECC2019_Arxiv.tex:575-587` | `bendingMomentSeq`, `bendingMomentParam`, `iteratedDeriv_two_alphaEvenOfC0_zero`, `iteratedDeriv_two_alphaEvenOfC0_bendingMomentSeq_zero` |
| Clamped bending-moment series & non-flatness, Equations (32a)–(32b) | `ECC2019_Arxiv.tex:590-607` | `bendingMomentSeriesDeflection`, `bendingMomentSeriesInputRepaired`, `erratum_bendingMoment_paper_bc_counterexample`, `not_summable_even_deriv_series_of_lower_bound`, `bendingMoment_not_flat` |
| Least-term summation & transition trajectory, Equations (33)–(34) | `ECC2019_Arxiv.tex:621-652` | `leastTermIndex`, `leastTermControl`, `leastTermIndex_spec`, `leastTermControl_const`, `phiSigma`, `PhiSigma`, `referenceTrajectory` |
