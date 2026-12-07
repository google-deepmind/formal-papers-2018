# Networks of Piecewise Linear Neural Mass Models (`arXiv:1801.08366v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical results in S. Coombes, Y.-M. Lai, M. Sayli, and R. Thul, *Networks of piecewise linear neural mass models* (`arXiv:1801.08366v1`).

## Formalization Notes

Formalization notes regarding `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`, S. Coombes, Y.-M. Lai, M. Sayli, and R. Thul, *Networks of piecewise linear neural mass models*).

### Section 4.2: Filippov Sliding Vector Field along $U = 0$

- **Location**: `EJAM_2018_preprint.tex`, Section 4.2 (*An unstable periodic sliding orbit*), lines 694–700, Eq. (4.17) (display equation for $\frac{\mathrm{d}}{\mathrm{d}t}\begin{bmatrix} U \\ V \end{bmatrix}$ and definition of $b_s$).
- **Note**: Along the switching manifold $U = 0$ between $D_{+-}$ and $D_{--}$ with Filippov sliding weight $\kappa_2(V) = (A_{11} I_u - A_{12} V + A_{12} I_v)/w^{uu}$ (using 1-based matrix indices $A_{ij}$, corresponding to zero-based `A (i - 1) (j - 1)` in Lean), the printed equation writes the $V$-drift matrix coefficient as $A_{22} - A_{11} w^{uv}/w^{uu}$ and the constant offset as
  $$b_s = -A_{12} I_u - A_{22} I_v + (A_{11} I_u + A_{12} I_v) \frac{w^{uv}}{w^{uu}}.$$
  Evaluating Filippov's convex combination $F_s(0, V) = \kappa_2(V) F_{+-}(0, V) + (1 - \kappa_2(V)) F_{--}(0, V)$ with $F_{+-}(0, V) = A\begin{bmatrix} -I_u \\ V - I_v \end{bmatrix} + \begin{bmatrix} w^{uu} \\ w^{uv} \end{bmatrix}$ and $F_{--}(0, V) = A\begin{bmatrix} -I_u \\ V - I_v \end{bmatrix}$ gives $\dot{U} = 0$ and
  $$\dot{V} = \left(A_{22} - A_{12} \frac{w^{uv}}{w^{uu}}\right) V + b_s^{\mathrm{rep}}, \qquad b_s^{\mathrm{rep}} = -A_{21} I_u - A_{22} I_v + (A_{11} I_u + A_{12} I_v) \frac{w^{uv}}{w^{uu}}.$$
  Furthermore, from the explicit entries of $A = -W J W^{-1}$ (`wcTransformedMatrix_eq`), whenever $|W| \neq 0$ and $w^{uu} \neq 0$, the repaired $V$-drift coefficient simplifies identically to
  $$A_{22} - A_{12} \frac{w^{uv}}{w^{uu}} = -\frac{1}{\tau}.$$
- **Formalization**:
  - Amended identities: `Papers.arxiv_1801_08366.heavSlidingDecay_eq` and `Papers.arxiv_1801_08366.heavSlidingVec_eq` in [`Papers/arxiv_1801_08366/SingleNodeHeaviside.lean`](Papers/arxiv_1801_08366/SingleNodeHeaviside.lean).
  - Compiling counterexample under the paper's benchmark parameters ($w^{uu} = 1$, $w^{vu} = 2$, $w^{uv} = 1$, $w^{vv} = 1/4$, $\tau = 3/5$, $I_u = -1/20$, $I_v = -3/10$, and interior escaping point $V = -1/5 \in (V_1, V_2)$): `Papers.arxiv_1801_08366.sec42_sliding_erratum_counterexample` in [`Papers/arxiv_1801_08366/SingleNodeHeaviside.lean`](Papers/arxiv_1801_08366/SingleNodeHeaviside.lean).

## Source & Attribution

- **Title**: *Networks of piecewise linear neural mass models*
- **Author(s)**: S Coombes, Y-M Lai, M Sayli, R Thul
- **Copyright**: Copyright © 2018 S Coombes, Y-M Lai, M Sayli, R Thul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.08366 (`arXiv:1801.08366v1`); arXiv q-bio.NC (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live in `namespace Papers.arxiv_1801_08366` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical definitions, derivations, and stability formulas across Sections 2–5 of `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`):

1. **Single-node piecewise linear (PWL) Wilson–Cowan model (Section 2)**:
   - Affine change of variables $(u, v) \leftrightarrow (U, V) = W(u, v) + (I_u, I_v)$ with $W = \begin{bmatrix} w^{uu} & -w^{vu} \\ w^{uv} & -w^{vv} \end{bmatrix}$, $J = \operatorname{diag}(1, \tau^{-1})$, and $A = -W J W^{-1}$, establishing exact ODE equivalence (`isWCSol_iff_isWCTransformedSol`).
   - Regional affine reduction across the switching manifolds $U, V \in \{0, \varepsilon\}$, closed-form matrix-exponential trajectory on $0 \le U \le \varepsilon, V \le 0$ (`eq_pwlEq25Sol_of_mem_stripU`), eight-piece periodic orbit patching with the nine self-consistency boundary and closure equations (`IsPWLPeriodicOrbitConditions`, `continuous_pwlPeriodicOrbit`, `isWCTransformedSol_pwlPeriodicOrbit_of_mem_Ioo`), and the Hopf trace-zero condition $\tau_{\mathrm{Hopf}} = (w^{vv} + \varepsilon)/(w^{uu} - \varepsilon)$ (`trace_wcGainMatrixBoth_eq_zero_iff`).
   - Eight-piece monodromy matrix $\Gamma$, time-translation invariance $\Gamma \dot{Y}(0) = \dot{Y}(0)$ (Floquet multiplier $1$), characteristic polynomial $(X - 1)(X - \det \Gamma)$, closed-form Floquet exponent $\sigma = -(1 + \tau^{-1}) + \Delta^{-1}(\varepsilon^{-1} w^{uu}(\Delta_3 + \Delta_7) - \varepsilon^{-1}\tau^{-1} w^{vv}(\Delta_1 + \Delta_5))$, and orbital stability criterion $\sigma < 0 \iff \det \Gamma < 1$.
2. **Networks of PWL Wilson–Cowan nodes & Master Stability Function (Section 3 & Section 3.1)**:
   - $N$-node coupled ODEs (`IsWCNetworkSol`), row-sum constraints (`HasWCNetworkRowSums`) guaranteeing existence of the synchronous state (`isWCNetworkSol_sync_of_isWCSol`), and the Kronecker transformation $Y = \mathcal{W} X + C$.
   - Discrete Fourier transform (DFT) block-diagonalization of circulant couplings (`inv_blockCirculantDFT_mul_wcNetWeightMatrix_mul`, `inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul`), decoupling the $2N$-dimensional variational system into $N$ independent $2 \times 2$ mode problems (`isWCNetworkVariationalSol_iff_mode`), recovery of the single-node monodromy at mode $p = 0$ (`pwlModeMonodromy_zero`), factorization of $\det(\lambda I_{2N} - \Gamma_{\mathrm{net}})$ into $\prod_{p=0}^{N-1} \det(\lambda I_2 - \Gamma(p))$ (`charpoly_pwlNetworkMonodromy_map`), and tangent, period-doubling, and Neimark–Sacker bifurcation criteria.
   - Exponentially decaying geodesic ring network weights (Section 3.1, Eq. (3.14)), row-sum conservation (`sum_ringCirculantMatrix_row`), and concrete $N = 3$ and $N = 31$ parameter witnesses.
3. **Single-node Heaviside Wilson–Cowan model & Filippov sliding (Section 4, 4.1 & 4.2)**:
   - Switching manifolds $\Sigma_1, \Sigma_2$, quadrants $D_{\pm\pm}$, $U$- and $V$-nullclines, fixed point $(I_u, I_v) \in D_{--}$ with eigenvalues $-1, -\tau^{-1}$, and closed-form quadrant matrix-exponential trajectories (`eq_heavQuadrantSol_of_isWCTransformedSol`).
   - General saltation matrix $K = I + (n \cdot v^-)^{-1}(v^+ - v^-) n^{\mathsf{T}}$, velocity transport $K v^- = v^+$, determinant identity $\det K = (n \cdot v^+)/(n \cdot v^-)$, specialization to $K_1, K_2, K_3, K_4$, rigorous $\varepsilon \to 0^+$ strip-integral and matrix-exponential limits (`tendsto_integral_strip_perturbation`, `tendsto_exp_strip_linear_eq_saltationK1`), nonsmooth monodromy $\Gamma = K_4 e^{A\Delta_{+-}} K_3 e^{A\Delta_{--}} K_2 e^{A\Delta_{-+}} K_1 e^{A\Delta_{++}}$, multiplier $1$, and nonsmooth Floquet exponent $\sigma$ (`heavFloquetExponent_eq`).
   - Filippov convex extension along $U = 0$ on $[V_1, V_2]$ (`heavSlidingWeight_eq`, `isFilippovEscaping_heav_iff`), repaired sliding vector field with exact $V$-drift $-\tau^{-1}$ (`heavSlidingDecay_eq`, `heavSlidingVec_eq`), and a formal counterexample to the printed Section 4.2 sliding ODE (`sec42_sliding_erratum_counterexample`).
4. **Networks of Heaviside Wilson–Cowan nodes (Section 5)**:
   - Network Heaviside ODE $\dot{Y} = \mathcal{A}(Y - \mathcal{F}(Y))$ and synchronous trajectory reduction under row-sum constraints (`isWCHeavisideNetworkSol_syncNetVec_of_isWCTransformedSol`).
   - Inter-crossing matrix-exponential propagation (`eq_heavNetCrossingSol_of_isWCHeavisideNetworkSol`), linearized crossing-time perturbations $\delta T_{i,k} = -\delta Y_m / Y^{i,k}_m$, first-crossing minimality (`heavNetCrossingTimePerturb_min_noncrossing`), rank-1 sequential saltation factors $\Gamma_{i,k}$ and ordered switch products $L_i$ (`heavNetSwitchSaltation`), inter-quadrant propagators $G_i$ and $\Gamma_i$, full-period propagator $\Psi = L_4 \Gamma_4 L_3 \Gamma_3 L_2 \Gamma_2 L_1 \Gamma_1$, multi-period products $\Psi^{(m-1)} \cdots \Psi^{(0)}$, and exact commutativity characterization (`heavNetStepSaltation_comm_iff`) demonstrating dependence on switching order and initial perturbations.

**Scope note**: Numerical root-finding continuation curves, direct numerical ODE time-series simulations, and Monte Carlo random initial-condition spectral scatter plots (Figs. 1–7) are not executed as floating-point numerical integrations; instead, exact symbolic and rational witnesses verify the analytical formulas on the paper's benchmark parameter regimes.

## Module Map

- [`Papers/arxiv_1801_08366/Defs.lean`](Papers/arxiv_1801_08366/Defs.lean): Firing-rate nonlinearities, coordinate matrices `W`, `J`, `A`, gain matrices `A_±(ε)`, coordinate equivalence `(u, v) ↔ (U, V)`, and affine matrix-exponential ODE solver and uniqueness.
- [`Papers/arxiv_1801_08366/SingleNodePWL.lean`](Papers/arxiv_1801_08366/SingleNodePWL.lean): Regional affine reduction, closed-form trajectory (Eq. (2.5)), and eight-piece periodic orbit patching with the nine closure conditions.
- [`Papers/arxiv_1801_08366/SingleNodePWLFloquet.lean`](Papers/arxiv_1801_08366/SingleNodePWLFloquet.lean): Single-node PWL monodromy `Γ`, Floquet multiplier `1`, Floquet exponent `σ`, and linear stability criterion.
- [`Papers/arxiv_1801_08366/NetworkPWL.lean`](Papers/arxiv_1801_08366/NetworkPWL.lean): PWL network ODE, row-sum synchronous states, Kronecker transform, DFT mode decoupling, monodromy characteristic polynomial factorization, bifurcation criteria, and exponential ring network.
- [`Papers/arxiv_1801_08366/SingleNodeHeaviside.lean`](Papers/arxiv_1801_08366/SingleNodeHeaviside.lean): Single-node Heaviside model, quadrants, nullclines, fixed point, Filippov sliding dynamics and Section 4.2 repair/counterexample, saltation matrices `K₁`–`K₄`, `ε → 0⁺` limits, and nonsmooth Floquet exponent `σ`.
- [`Papers/arxiv_1801_08366/NetworkHeaviside.lean`](Papers/arxiv_1801_08366/NetworkHeaviside.lean): Heaviside network ODE, synchronous reduction, inter-crossing exponential propagation, sequential saltations `Γ_{i,k}` and `L_i`, quadrant propagators `G_i` and `Γ_i`, non-commutativity, and multi-period propagators `Ψ^{(m-1)} ⋯ Ψ^{(0)}`.
