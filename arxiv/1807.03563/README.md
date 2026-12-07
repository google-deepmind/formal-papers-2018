# Adaptive IGA-BEM with Hierarchical B-Splines and Quasi-Interpolation Quadrature Schemes (`arXiv:1807.03563v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, error estimates, and benchmark B-spline/PDE constructions in Antonella Falini, Carlotta Giannelli, Tadej Kanduč, Maria Lucia Sampoli, and Alessandra Sestini, *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature schemes* (`arXiv:1807.03563v2`, published as DOI `10.1002/nme.5990`).

## Scope

- **Source coverage**: Formalizes all compiled mathematical definitions, variational formulations, B-spline and hierarchical B-spline constructions, adaptive error estimators and Dörfler marking, parametric kernel splittings, modified-moment recurrences and analytical closed forms, quasi-interpolation quadrature rules (Q1)–(Q3), convergence bounds (Proposition 1 of Section 4.5 and the even-$p$ superconvergence remark), and the exact B-spline boundary geometries, harmonic potentials, boundary fluxes, energy identity, and singularity analyses of Section 5 (`BIE.tex`, `Cagd.tex`, `Hierarchical.tex`, `Igabem.tex`, `ErrorEstimator.tex`, `Quadrature.tex`, `Examples.tex`). For the exterior open-arc problem (`BIE.tex:16–23`, where prose refers to $H^1(\Omega)$), `IsExteriorArcDirichletSolution` models classical exterior harmonicity (`HarmonicOnNhd u Γᶜ`), global continuity, and Dirichlet boundary trace (`Set.EqOn u uD Γ`), matching $H^1_{\mathrm{loc}}(\mathbb{R}^2)$ logarithmic crack potentials such as `slitExteriorPotential` (whose $O(\|x\|^{-1})$ decay to $0$ at infinity is proved in `tendsto_slitExteriorPotential_cocompact`). Joint continuity of the double-layer normal-derivative kernel `beta2ExtendedKernel` (`Quadrature.tex:191–194`) holds on $[a, b]^2$ for both regular $C^2$ open curves (`isClosed = false`) and periodic $C^2$ closed curves (`isClosed = true`, under endpoint derivative compatibility $\mathbf{F}'(a) = \mathbf{F}'(b)$ and $\mathbf{F}''(a) = \mathbf{F}''(b)$); Sobolev–Slobodeckij $H^{1/2}(\Gamma)$ membership of hierarchical B-splines is established for open chord-arc curves in `Discretization.lean` and for interior hierarchical B-splines and merged periodic endpoint pairs $B_0 + B_{N-1}$ on closed chord-arc curves in `ClosedCurveRegularity.lean`. Empirical convergence plots, mesh plots, and Mathematica floating-point experiments in Sections 4.5 and 5 lie outside formal theorem statements; un-included `Intro.tex` and post-document / commented-out LaTeX fragments are excluded.
- **Formalization notes**: Seven statement discrepancies discovered during formalization are proved via genuine-carrier counterexamples and adjusted formulations under standard Lean axioms in [`Errata.lean`](Papers/arxiv_1807_03563/Errata.lean) and documented in `## Formalization Notes`.

## Formalization Notes

During formalization of *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature schemes* (`arXiv:1807.03563v2`, DOI `10.1002/nme.5990`), seven compiled statement discrepancies were identified and verified with concrete counterexamples and adjusted formulations under standard Lean axioms in [`Errata.lean`](Papers/arxiv_1807_03563/Errata.lean).

### 1. Logarithmic Capacity / Diameter Hypothesis for Ellipticity of $V$ (`BIE.tex:72`, `ErrorEstimator.tex:7`)

- **Compiled statement (`arXiv:1807.03563v2`)**: `BIE.tex:72` and `ErrorEstimator.tex:7` state without a geometric scaling qualification on $\Gamma$ that the single-layer operator $V : H^{-1/2}(\Gamma) \to H^{1/2}(\Gamma)$ is an elliptic isomorphism on bounded regular curves (and simply connected weakly Lipschitz domains).
- **Note**: For the planar logarithmic kernel $-\frac{1}{2\pi}\log\|\mathbf{x} - \mathbf{y}\|_2$, coercivity fails when the logarithmic capacity $\mathrm{cap}(\Gamma) \ge 1$.
  - On the unit circle $\Gamma = S^1$ ($\mathrm{cap}(S^1) = 1$), the constant density $\phi \equiv 1$ satisfies $\|\phi\|_{L^2(S^1)}^2 = 2\pi > 0$ yet yields $V 1 \equiv 0$ on $\overline{B_1(0)}$ and bilinear energy $\mathcal{A}(1, 1) = 0$ (`Papers.arxiv_1807_03563.symmBilinearForm_unitCircle_const_one_eq_zero`, `Papers.arxiv_1807_03563.unitCircle_const_one_not_coercive`).
  - On any circle of radius $R > 1$, $\mathcal{A}(1, 1) < 0$; specifically at $R = 2$, $\mathcal{A}(1, 1) = -8\pi\log 2 < 0$ (`Papers.arxiv_1807_03563.symmBilinearForm_circle_two_const_one_neg`, `Papers.arxiv_1807_03563.symmBilinearForm_circle_const_one_neg`).
- **Formalization**: Assuming $\mathrm{cap}(\Gamma) < 1$ (for instance $\mathrm{diam}(\Gamma) < 1$) restores positivity/ellipticity; `Papers.arxiv_1807_03563.symmBilinearForm_pos_of_diam_lt_one` proves $\mathcal{A}(\phi, \phi) > 0$ for every nontrivial continuous nonnegative density $\phi$ on any regular injective curve with $\mathrm{diam}(\Gamma) < 1$.

### 2. Sign of the Logarithmic Kernel Matrix $A$ vs $-\frac{1}{2\pi} A$ (`Igabem.tex:49–54`)

- **Compiled statement (`arXiv:1807.03563v2`)**: Following the Galerkin linear system $-\frac{1}{2\pi} A \boldsymbol{\alpha} = \boldsymbol{\beta}$ (`Igabem.tex:43`), `Igabem.tex:49` states *"The system matrix $A$ is symmetric and positive definite"* and defines the matrix entries $A^{(i,j)}$ (`Igabem.tex:52–54`) with kernel $U(\mathbf{x}, \mathbf{y}) = \log\|\mathbf{x} - \mathbf{y}\|_2$ (omitting the $-\frac{1}{2\pi}$ factor).
- **Note**: On domains where $V$ is elliptic (e.g. $[0, 1/2] \times \{0\}$, which has diameter $1/2 < 1$), $A$ (`igaLogMatrix`) is symmetric *negative* definite rather than positive definite. Both the two-panel piecewise-constant BEM matrix `BoundaryElement.twoPanelLogMatrix` (`Papers.arxiv_1807_03563.twoPanelLogMatrix_not_posSemidef_and_galerkin_posDef`) and the quadratic hierarchical IgA-BEM matrix `igaLogMatrix` on `halfUnitKnot` satisfy $\mathbf{e}^\top A \mathbf{e} < 0$ for the all-ones vector $\mathbf{e} \ne 0$, so neither is positive semidefinite or positive definite (`Papers.arxiv_1807_03563.dotProduct_igaLogMatrix_mulVec_halfUnit_allOnes_neg`, `Papers.arxiv_1807_03563.igaLogMatrix_halfUnit_not_posSemidef`).
- **Formalization**: Under coercivity of $\mathcal{A}$ on $S_{\mathcal{H}}$, the rescaled Galerkin system matrix $-\frac{1}{2\pi} A$ (`igaGalerkinMatrix`) is symmetric positive definite (`Papers.arxiv_1807_03563.dotProduct_igaGalerkinMatrix_mulVec_halfUnit_allOnes_pos`, `Papers.arxiv_1807_03563.igaGalerkinMatrix_posDef_repaired`), and $-A$ is positive definite.

### 3. Summation Exponent in Open-Curve Monomial Moments (`Quadrature.tex:217`, open-curve moment formula)

- **Compiled statement (`arXiv:1807.03563v2`)**: In the open-curve monomial moment formula (`Quadrature.tex:217`), the antiderivative inside the inner summation $\sum_{j=0}^k \binom{k}{j} s^{k-j} \int_{c_1-s}^{c_2-s} \log|z| \cdot z^j \, dz$ is printed as $\left.\frac{z^{k+1}}{k+1}\left(\log|z| - \frac{1}{k+1}\right)\right|_{c_1-s}^{c_2-s}$ using the outer degree $k+1$ instead of the summation index $j+1$.
- **Note**: At $k = 1$, $[c_1, c_2] = [0, 1]$, and $s = 1/2 \in [0, 1]$, the printed formula (`printedMomentsValuesFormula`) evaluates to $0$ (`Papers.arxiv_1807_03563.printedMomentsValuesFormula_zero_one_one_half`), whereas the true integral `monomialLogIntegral false 0 1 0 1 1 (1 / 2)` equals $-\frac{\log 2 + 1}{2} < 0$ (`Papers.arxiv_1807_03563.monomialLogIntegral_open_zero_one_one_half`, `Papers.arxiv_1807_03563.printedMomentsValuesFormula_ne_monomialLogIntegral`).
- **Formalization**: Replacing $k + 1$ by the summation index $j + 1$ (`logPowPrimitive j`) recovers the exact identity for all $k \in \mathbb{N}$ and all $s, c_1, c_2 \in \mathbb{R}$ (`Papers.arxiv_1807_03563.monomialLogIntegral_open_repaired`, `Papers.arxiv_1807_03563.monomialLogIntegral_open_eq_sum`).

### 4. L-Shaped Domain Knot Vector and Singularity Sign (`Examples.tex:250–252, 368, 384`)

- **4(a) Truncated knot vector (`Examples.tex:250–252`, `arXiv:1807.03563v2`)**:
  - **Compiled statement**: Section 5.3 prints a 14-entry uniform extended knot vector $\mathbf{T} = (-13/10, -12/10, \dots, -1/10, 0)$ (the positive knots $1/10, \dots, 13/10$ on `Examples.tex:258` were commented out in the source) together with 23 cubic control points on $[-1, 1]$.
  - **Note**: 14 knots support only $14 - 3 - 1 = 10$ cubic B-splines (fewer than 23) and terminate at $0 < 1$, causing the curve to vanish identically on $(0, 1]$ and fail to close (`Papers.arxiv_1807_03563.lshapeTruncKnotVec_insufficient`, `Papers.arxiv_1807_03563.bsplineCurve_lshapeTruncKnot_eq_zero_of_pos`).
  - **Formalization**: Restoring the full 27-knot periodic-compatible uniform vector `lshapeKnot` ($t_j = (-13 + j)/10$ for $0 \le j \le 26$) yields `[lshapeKnot 3, lshapeKnot 23] = [-1, 1]` and smooth periodic closure (`Papers.arxiv_1807_03563.bsplineCurve_lshapeKnot_closed`).
- **4(b) Sign of the singularity location (`Examples.tex:368, 371, 384`, `arXiv:1807.03563v2`)**:
  - **Compiled statement**: With $u(\mathbf{x}) = \frac{1}{2}\log\|\mathbf{x} + \boldsymbol{\delta}\|_2^2$ and $\boldsymbol{\delta} = -\frac{1}{250}(1, 1)^\top$, `Examples.tex:368, 384` write the domain of $u$ as $\mathbb{R}^2 \setminus \{\boldsymbol{\delta}\}$ and refer to $\mathbf{x} = \boldsymbol{\delta}$ as the singular point outside $\Omega$.
  - **Note**: The point $\boldsymbol{\delta} = (-1/250, -1/250)^\top$ lies strictly in the third-quadrant square $(-1, 0)^2 \subset \Omega$ (`Papers.arxiv_1807_03563.lshapeShift_mem_third_quadrant`), where $u$ is continuous, differentiable, and harmonic (`Papers.arxiv_1807_03563.lshapeExactSol_smooth_at_lshapeShift`).
  - **Formalization**: The actual pole of $\frac{1}{2}\log\|\mathbf{x} + \boldsymbol{\delta}\|_2^2$ is at $-\boldsymbol{\delta} = \frac{1}{250}(1, 1)^\top \in (0, 1)^2$ outside the L-shaped domain (`Papers.arxiv_1807_03563.not_continuousAt_lshapeExactSol_neg_lshapeShift`), and $u$ is harmonic and smooth on $\mathbb{R}^2 \setminus \{-\boldsymbol{\delta}\}$ (`Papers.arxiv_1807_03563.harmonicOnNhd_lshapeExactSol_compl_neg_lshapeShift`).

### 5. Quadratic ($p = 2$) Hermite Quasi-Interpolation Step Factor (`Quadrature.tex:106`)

- **Compiled statement (`arXiv:1807.03563v2`)**: For $p = 2$ on the open knot vector $\boldsymbol{\tau} = (\tau_{-2}, \dots, \tau_{n+2})$ with $\tau_{-2} = \tau_{-1} = \tau_0 = 0 < \dots < \tau_n = \tau_{n+1} = \tau_{n+2} = 1$, `Quadrature.tex:106` prints $\lambda_j(g) = \frac{1}{2}(g(\tau_{j+1}) + g(\tau_{j+2})) - \frac{\tau_{j+1} - \tau_j}{4}(-g'(\tau_{j+1}) + g'(\tau_{j+2}))$ for $j = -1, \dots, n - 2$ (`printedHermiteQuadraticQICoeff`, `printedHermiteQuadraticQI`).
- **Note**: At $j = -1$ (`m = j + 2 = 1`), the printed step width $\tau_0 - \tau_{-1}$ vanishes identically, so quadratic polynomial exactness fails: for $n = 2$ on $[0, 1]$ and $g(t) = t^2$, the printed coefficient at $m = 1$ equals $1/8 \ne 0$ (`Papers.arxiv_1807_03563.printedHermiteQuadraticQICoeff_neg_one_ne`) and the resulting spline evaluates to $5/16 \ne 1/4 = (1/2)^2$ at $x = 1/2$ (`Papers.arxiv_1807_03563.printedHermiteQuadraticQI_two_sq_ne`).
- **Formalization**: Using the active interval width $(\tau_{j+2} - \tau_{j+1}) / 4$ in `hermiteQuadraticQICoeff` yields exact degree-$\le 2$ polynomial reproduction across $[a, b]$ (`Papers.arxiv_1807_03563.hermiteQuadraticQI_eval_poly`).

### 6. Uniform Spline Basis Dimension $n + p$ and Indirect RHS Pullback (`Quadrature.tex:123, 137, 168, 189`)

- **6(a) Basis dimension $n + p$ vs $n + p + 1$ (`Quadrature.tex:123, 137, 168`, `arXiv:1807.03563v2`)**:
  - **Compiled statement**: While `Quadrature.tex:92, 95` define $S_{\boldsymbol{\tau}} = \langle B_{-p,p}^{(\boldsymbol{\tau})}, \dots, B_{n-1,p}^{(\boldsymbol{\tau})} \rangle$ on $n + 2p + 1$ knots, `Quadrature.tex:123, 137, 168` state $\mathbf{K}^{(p)} \in \mathbb{R}^{n+p+1}$, $\hat{C}^{(p)} \in \mathbb{R}^{(n+1)\times(n+p+1)}$, and $G^{(p,d)} \in \mathbb{R}^{(n+p+1)\times P}$.
  - **Discrepancy & repair**: On `Quadrature.uniformOpenKnotVector n p a b` (`1 ≤ n`, `a < b`), the knot count is $n + 2p + 1$ and the basis dimension `numBasis` and `Module.finrank ℝ (BSpline.splineSpace Ξ)` both equal $n + p \ne n + p + 1$ (`Papers.arxiv_1807_03563.uniformOpenKnotVector_numBasis_eq_and_ne_succ`).
- **6(b) Indirect RHS pullback $u_D \circ \mathbf{F}$ vs $u_D \circ \mathbf{F}^{-1}$ (`Quadrature.tex:189`, `arXiv:1807.03563v2`)**:
  - **Compiled statement**: `Quadrature.tex:189` writes $g(\cdot) = J(\cdot)(u_D \circ \mathbf{F}^{-1})(\cdot)$ for the parametric integrand of $\boldsymbol{\beta}_1$ (`Igabem.tex:58`).
  - **Discrepancy & repair**: Because $u_D$ is defined on the physical boundary $\Gamma$ and $\mathbf{F} : [a, b] \to \Gamma$, the parametric integrand in `igaRhsIndirectVec` and `rhsIndirectQuad` is $J(s)(u_D \circ \mathbf{F})(s)$ (`Papers.arxiv_1807_03563.igaRhsIndirectVec_pullback_eq`). On the slit parametrization `slitLinearCurve` with inverse `Finv x = (x 0 + 1)/2` and $u_D(x) = x_0$, pulling back along $\mathbf{F}$ yields $-2$ at $s = 0$ and $\int_0^1 J(s)(u_D \circ \mathbf{F})(s)\,ds = 0$, whereas substituting `Finv` yields $1 \ne -2$ at $s = 0$ and $3/2 \ne 0$ over $[0, 1]$ (`Papers.arxiv_1807_03563.slit_pullback_vs_inverse_ne`).

### 7. Even-$p$ Order-Upgrade Remark for Quadrature Rules (Q2) and (Q3) (`Quadrature.tex:350–352`)

- **Compiled statement (`arXiv:1807.03563v2`)**: The remark at `Quadrature.tex:350–352` states without geometric symmetry hypotheses that when $p$ is even and uniform nodes are used, the approximation order of both rule (Q2) and rule (Q3) increases by one order (to $O(h_{\ell_i}^{p+3})$ and $O(h_{\ell_i}^{p+3}|\log h_{\ell_i}|)$).
- **Note**:
  - For rule (Q2), the nonsymmetric clamped left-boundary quadratic B-spline $B(t) = (1 - t)^2$ (`p = 2, n = 2` on `[0, 1]`) fails exactness on $t \mapsto (t - 1/2)^3$ ($\deg = p + 1 = 3$), giving `regularQuadError = 1 / 120 ≠ 0` (`Papers.arxiv_1807_03563.quadrature_even_superconv_q2_counterexample`).
  - For rule (Q3), even when $B \equiv 1$ (`d = 0`), placing the source point at endpoint $s = 0$ breaks symmetry of $\log|s - t|$, yielding `singularQuadError = -1 / 48 ≠ 0` on $[0, 1]$ and exact `-h ^ 4 / 48 = Θ(h^{p+2})` scaling for every $h > 0$ (`Papers.arxiv_1807_03563.quadrature_even_superconv_q3_endpoint_counterexample`).
- **Formalization**: Assuming reflection symmetry about $(c_1 + c_2)/2$ for $B$ (satisfied by all interior uniform hierarchical B-splines $j = d + i$) yields the $O(h_{\ell_i}^{p+3})$ upgrade for rule (Q2) (`Papers.arxiv_1807_03563.regularQuadError_even_of_symm_repaired`), and combining symmetry of $B$ with midpoint symmetry $s = (c_1 + c_2)/2$ yields the $O(h_{\ell_i}^{p+3}|\log h_{\ell_i}|)$ upgrade for rule (Q3) (`Papers.arxiv_1807_03563.singularQuadError_even_midpoint_of_symm_repaired`).

## Source & Attribution

- **Title**: *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature schemes*
- **Author(s)**: Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini
- **Copyright**: Copyright © 2018 Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.03563 (`arXiv:1807.03563`, formalized from `arXiv:1807.03563v2`); DOI: https://doi.org/10.1002/nme.5990; Int. J. Numer. Meth. Eng. 117 (2019) 1038-1058
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers.arxiv_1807_03563`)

- [`Defs.lean`](Papers/arxiv_1807_03563/Defs.lean) — Exterior/interior Dirichlet Laplace BVP formulations (`IsExteriorArcDirichletSolution`, `IsInteriorDirichletSolution`), planar logarithmic kernels, Green representation, Symm's equation and weak form, B-spline basis dimension, B-form curve properties, open/periodic knot compatibility, and hierarchical cardinal scaling (`Section 2`, `Sections 3.1–3.2`).
- [`AdaptiveScheme.lean`](Papers/arxiv_1807_03563/AdaptiveScheme.lean) — Symm residual `symmResidual`, Sobolev–Slobodeckij partition identity, Carstensen's fractional non-locality theorem, overlapping physical-domain cell patches `cellPatch`, local/global residual estimators `localResidualEstimator`, Dörfler marking characterization and minimal-cardinality existence, and dyadic refinement `refineSubdomainHierarchy` (`Section 3.4`).
- [`Discretization.lean`](Papers/arxiv_1807_03563/Discretization.lean) — Hierarchical Galerkin subspaces `hierarchicalGalerkinSubspace`, discrete Galerkin problem, linear system $-\frac{1}{2\pi} A \boldsymbol{\alpha} = \boldsymbol{\beta}$, logarithmic/Galerkin matrices `igaLogMatrix` and `igaGalerkinMatrix`, direct/indirect RHS vectors, SPD and unique solvability theorems, and Galerkin energy orthogonality (`Section 3.3`, `Section 5.1`).
- [`KernelSplitting.lean`](Papers/arxiv_1807_03563/KernelSplitting.lean) — Parametric distance factor `distSplit` (`openDistSplit`, `closedDistSplit`), additive splitting $U(\mathbf{F}(s), \mathbf{F}(t)) = K_1(s, t) + K_2(s, t)$, continuous diagonal and closed-period extensions of $K_1$, double-integral splitting $I^{(i,j)} = I_{K_1}^{(i,j)} + I_{K_2}^{(i,j)}$, and $C^2$ joint continuity of the double-layer kernel `beta2ExtendedKernel` across $s = t$ and closed-curve periodic seam corners $|s - t| = b - a$ (`Section 4.1`).
- [`ClosedCurveRegularity.lean`](Papers/arxiv_1807_03563/ClosedCurveRegularity.lean) — Closed-curve $C^2$ non-vacuity witness `continuousOn_beta2ExtendedKernel_circleCurve` on `BoundaryElement.circleCurve 0 1` (`Quadrature.tex:191–194`), closed-curve chord-arc Sobolev–Slobodeckij membership `memBoundaryHHalf_of_lipschitzOnWith_closed`, `memBoundaryHHalf_hierarchicalBasis_closed`, and `memBoundaryHHalf_hierarchicalBasis_closed_endpointPair`, and closed-curve witness `memBoundaryHHalf_circleCurve_sin` (`BIE.tex:80–84`).
- [`ModifiedMoments.lean`](Papers/arxiv_1807_03563/ModifiedMoments.lean) — Modified moments `modifiedMoment`, Cox–de Boor moment recurrence, exact analytical logarithmic monomial primitives `logPowPrimitive`, repaired open-curve moment formula, closed-curve distance and moment decompositions, and translation invariance of $M^{(i,j)}$ (`Section 4.4`).
- [`QuasiInterpQuadrature.lean`](Papers/arxiv_1807_03563/QuasiInterpQuadrature.lean) — Quadratic Hermite quasi-interpolation, nodal spline quadrature (Q1), definite B-spline integral, scaling Remark 1, regular B-spline-weighted rule (Q2) and tensor-product assembly for $I_{K_1}^{(i,j)}$, and singular modified-moment rule (Q3) (`Sections 4.2–4.4`).
- [`QuadratureLocalSpace.lean`](Papers/arxiv_1807_03563/QuadratureLocalSpace.lean) — Quadrature error functionals (`regularQuadError`, `singularQuadError`), $C^\infty$ kernel smoothness away from singularities reducing singular inner integrals to rule (Q2), clamped local spline product representations, and integral error formulas (`Section 4.5`).
- [`QuadratureAccuracy.lean`](Papers/arxiv_1807_03563/QuadratureAccuracy.lean) — Proposition 1 (`Quadrature.tex:276`) establishing index-independent constants `prop1RegularConst`, `prop1SingularConst`, $O(h_{\ell_i}^{p+2})$ regular error bound, and $O(h_{\ell_i}^{p+2} |\log h_{\ell_i}|)$ singular error bound (`Section 4.5`).
- [`QuadratureSuperconvergence.lean`](Papers/arxiv_1807_03563/QuadratureSuperconvergence.lean) — Even-$p$ reflection symmetry, polynomial exactness up to degree $p + 1$ for rule (Q2) on symmetric interior B-splines and for rule (Q3) at symmetric cell midpoints, $O(h_{\ell_i}^{p+3})$ / $O(h_{\ell_i}^{p+3}|\log h_{\ell_i}|)$ accuracy upgrades, and explicit boundary and endpoint-singularity non-exactness and $O(h^{p+2})$ scaling witnesses (`Quadrature.tex:350–352`).
- [`Examples.lean`](Papers/arxiv_1807_03563/Examples.lean) — Exact B-spline boundary geometries, analytical harmonic potentials, decay at infinity (`tendsto_slitExteriorPotential_cocompact`), normal fluxes, energy norm $\vertiii{\phi}^2 = \pi/4$, and pole locations for the three Section 5 benchmark problems: slit crack (§5.1), Pac-Man domain (§5.2), and smooth L-shaped domain (§5.3).
- [`Errata.lean`](Papers/arxiv_1807_03563/Errata.lean) — Explicit counterexamples and sharp amended theorems for all seven statement discrepancies (`## Formalization Notes`).

### Reusable Foundations Added in `PaperLib/`

Alongside existing upstream modules (`PaperLib/NumericalAnalysis/Approximation/BSplineCalculus.lean`, `PaperLib/NumericalAnalysis/Approximation/BSplineRiesz/Marsden.lean`, `TauCeti/Analysis/...`), this formalization is built on eight reusable `PaperLib/` leaf modules:

- [`PaperLib/NumericalAnalysis/Approximation/HierarchicalSpline.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/HierarchicalSpline.lean)
- [`PaperLib/NumericalAnalysis/Approximation/SplineProduct/ClampedSpace.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/SplineProduct/ClampedSpace.lean)
- [`PaperLib/NumericalAnalysis/Approximation/SplineProduct/CurrySchoenberg.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/SplineProduct/CurrySchoenberg.lean)
- [`PaperLib/NumericalAnalysis/Approximation/SplineProduct/Closure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/SplineProduct/Closure.lean)
- [`PaperLib/NumericalAnalysis/Approximation/SplineProduct/Witnesses.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Approximation/SplineProduct/Witnesses.lean)
- [`PaperLib/NumericalAnalysis/BoundaryElement/LinearDoerflerMarking.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/BoundaryElement/LinearDoerflerMarking.lean)
- [`PaperLib/NumericalAnalysis/BoundaryElement/SingleLayerPotential.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/BoundaryElement/SingleLayerPotential.lean)
- [`PaperLib/NumericalAnalysis/Quadrature/SplineQuasiInterp.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/SplineQuasiInterp.lean)

## Verification

All checks run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_1807_03563
lake exe module-system Papers.arxiv_1807_03563
lake exe axioms --module Papers.arxiv_1807_03563.Errata \
  --module Papers.arxiv_1807_03563.AdaptiveScheme \
  --module Papers.arxiv_1807_03563.ClosedCurveRegularity
```
