# Sharp quadrature error bounds for the nearest-neighbor discretization of the regularized stokeslet boundary integral equation

Lean 4 formalization of **Meurig T. Gallagher, Debajyoti Choudhuri, and David J. Smith**, *"Sharp quadrature error bounds for the nearest-neighbor discretization of the regularized stokeslet boundary integral equation"* (`arXiv:1806.01560v1`, `main_v4.tex`).

## Formalization Notes

The notes below record three minor statement discrepancies and convention clarifications observed in `main_v4.tex` (`arXiv:1806.01560v1`) during formalization, together with formal counterexamples and amended theorem statements in `Papers.arxiv_1806_01560`.

### 1. Upper Integration Limit in Equation (11) (`main_v4.tex`, line 126)

- **Source location**: `main_v4.tex` (`arXiv:1806.01560v1`), Section 2.2, line 126 (Equation (11)).
- **Source statement**: When bounding the neglected inner circular exclusion disk $0 \le r < \delta$ around a force point in a disjoint discretization, the source writes:
  $$L(\delta,\varepsilon)=\int_0^{2\pi} \int_0^1 K(r)r\,dr\,d\theta=2\pi\left[(\delta^2+\varepsilon^2)^{1/2}-\varepsilon\right]=O(\delta).$$
- **Note**: The upper radial limit is typeset as $1$ instead of $\delta$; with upper limit $1$, the integral evaluates to $2\pi(\sqrt{1 + \varepsilon^2} - \varepsilon)$, which disagrees with $2\pi(\sqrt{\delta^2 + \varepsilon^2} - \varepsilon)$ whenever $\delta \neq 1$.
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_1806_01560.erratum_eq11_unit_upper_limit_ne` in [`QuadratureError.lean`](Papers/arxiv_1806_01560/QuadratureError.lean), showing $\int_0^{2\pi}\int_0^1 r K^1(r)\,dr\,d\theta \neq 2\pi(\sqrt{(1/2)^2 + 1^2} - 1)$ at $\delta = 1/2, \varepsilon = 1$.
  - Amended statements: `Papers.arxiv_1806_01560.innerDiskKernelIntegral_eq` and `Papers.arxiv_1806_01560.innerDiskKernelIntegral_le` in [`QuadratureError.lean`](Papers/arxiv_1806_01560/QuadratureError.lean), proving $\int_0^{2\pi}\int_0^\delta r K^\varepsilon(r)\,dr\,d\theta = 2\pi(\sqrt{\delta^2+\varepsilon^2}-\varepsilon) \le 2\pi\delta$ for all $\delta \ge 0$ and $\varepsilon > 0$.

### 2. Perturbed vs. Unperturbed Denominator in Equation (15) (`main_v4.tex`, line 177)

- **Source location**: `main_v4.tex` (`arXiv:1806.01560v1`), Section 3, line 177 (Equation (15)).
- **Source statement**: For the perturbed linear system $(A + \Delta A)(\bm{\chi} + \Delta\bm{\chi}) = \bm{b}$ with $A\bm{\chi} = \bm{b}$, the source writes:
  $$\left\|\frac{\Delta\bm{\chi}}{\bm{\chi}}\right\| \le \|A^{-1}\|\|A\|\frac{\|\Delta A\|}{\|A\|} = \mathrm{cond}(A)\,\frac{\|\Delta A\|}{\|A\|}.$$
- **Note**: Subtracting $A\bm{\chi} = \bm{b}$ from $(A + \Delta A)(\bm{\chi} + \Delta\bm{\chi}) = \bm{b}$ yields $A\,\Delta\bm{\chi} = -\Delta A(\bm{\chi} + \Delta\bm{\chi})$, and taking norms yields $\|\Delta\bm{\chi}\| / \|\bm{\chi} + \Delta\bm{\chi}\| \le \mathrm{cond}(A)\,\|\Delta A\| / \|A\|$, with the perturbed norm $\|\bm{\chi} + \Delta\bm{\chi}\|$ rather than $\|\bm{\chi}\|$ in the denominator. With $\|\bm{\chi}\|$ in the denominator, the inequality requires the standard Banach perturbation factor $(1 - \mathrm{cond}(A)\,\|\Delta A\| / \|A\|)^{-1}$ under $\mathrm{cond}(A)\,\|\Delta A\| / \|A\| < 1$.
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_1806_01560.erratum_eq15_unperturbed_denom_counterexample` in [`ConditionNumber.lean`](Papers/arxiv_1806_01560/ConditionNumber.lean), exhibiting a $2 \times 2$ invertible matrix $A = I_2$ with $\mathrm{cond}_2(A) = 1$, a nonzero right-hand side $\bm{b}$, and a perturbation $\Delta A = \mathrm{diag}(-1/2, 0)$ with $\|\Delta A\| / \|A\| = 1/2$ for which $\|\Delta\bm{\chi}\| / \|\bm{\chi}\| = 1 > 1/2 = \mathrm{cond}_2(A)\,\|\Delta A\| / \|A\|$.
  - Amended statements: `Papers.arxiv_1806_01560.linear_system_perturbed_rel_error` (with perturbed norm $\|\bm{\chi} + \Delta\bm{\chi}\|$) and `Papers.arxiv_1806_01560.linear_system_banach_rel_error` (with unperturbed denominator $\|\bm{\chi}\|$ and Banach factor $(1 - \mathrm{cond}_2(A)\,\|\Delta A\| / \|A\|)^{-1}$) in [`ConditionNumber.lean`](Papers/arxiv_1806_01560/ConditionNumber.lean).

### 3. Per-Row Assigned Distance in Equation (16) (`main_v4.tex`, lines 199–203)

- **Source location**: `main_v4.tex` (`arXiv:1806.01560v1`), Section 3, lines 199–203 (Equation (16)).
- **Source statement**: For a disjoint quadrature set, Equation (16) writes the diagonal lower bound $A_{ii} \ge \overline{A} \propto (\delta^2 + \varepsilon^2)^{-1/2}$ using the global minimum distance $\delta$ from Equation (8).
- **Note**: Because $r \mapsto (r^2 + \varepsilon^2)^{-1/2}$ is strictly decreasing in $r$, a force point $\bm{x}[m]$ whose assigned nearest-neighbor quadrature point $\bm{X}[q^*]$ lies at distance $\|\bm{x}[m] - \bm{X}[q^*]\| > \delta$ can have diagonal entry strictly below $(8\pi)^{-1}(\delta^2 + \varepsilon^2)^{-1/2}$ (and a row with no assigned quadrature points has diagonal entry $0$). Section 3 (lines 209–213) subsequently accounts for per-row distance variation via $\delta_{\min}$ and $\delta_{\max}$.
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_1806_01560.disjoint_diag_global_min_dist_counterexample` in [`ConditionNumber.lean`](Papers/arxiv_1806_01560/ConditionNumber.lean), constructing a 2-force-point disjoint discretization with a valid nearest-neighbor projection for which the second row's diagonal entry is strictly smaller than $(8\pi)^{-1}(\delta^2 + \varepsilon^2)^{-1/2}$.
  - Amended statements: `Papers.arxiv_1806_01560.nearestNeighborMatrix_diag_ge_of_assigned` (requiring an assigned quadrature point $\nu[q^*, m] = 1$ and using the row's local distance $\|\bm{x}[m] - \bm{X}[q^*]\|$) and `Papers.arxiv_1806_01560.nearestNeighborMatrix_diag_ge_contained` (when $\bm{X}[q^*] = \bm{x}[m]$) in [`ConditionNumber.lean`](Papers/arxiv_1806_01560/ConditionNumber.lean).

## Source & Attribution

- **Title**: *Sharp quadrature error bounds for the nearest-neighbor discretization of the regularized stokeslet boundary integral equation*
- **Author(s)**: Meurig T. Gallagher, Debajyoti Choudhuri, David J. Smith
- **Copyright**: Copyright © 2018 Meurig T. Gallagher, Debajyoti Choudhuri, David J. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.01560 (`arXiv:1806.01560v1`); arXiv physics.flu-dyn (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_1806_01560`:

- [`Defs.lean`](Papers/arxiv_1806_01560/Defs.lean):
  - Regularized stokeslet kernel `regStokesletKernel` ($S_{ij}^\varepsilon$, Equation (3)) and classical Oseen tensor `oseenTensor` ($S_{jk}$, Equation (4)).
  - Nyström velocity `nystromVelocity` (Equation (5)), nearest-neighbor projection predicate `IsNearestNeighborProj` ($\nu[q,n]$), system matrix `nearestNeighborMatrix`, and discretized velocity `nearestNeighborVelocity` (Equation (7)).
  - Minimum point-set separation `minSetDist` ($\delta$, Equation (8)), discretization fineness `pointSetFineness` ($h_f, h_q$, Equations (9)–(10)), and the four discretization regimes from Section 2 and Figure 1: `IsDisjointDiscretization`, `IsContainedDiscretization`, `IsGeneralDiscretization`, and `IsNystromDiscretization`.
  - Near-singular radial kernel `nearSingularKernel` ($K^\varepsilon(r)$), annulus exponent `annulusExponent` ($\phi_n$), annulus-radius schedules (`threeRegionRadius`, `disjointAnnulusRadius`, `containedAnnulusRadius`), disjoint error bound `disjointErrorBound` ($E_1$, Equation (12)), parameterized overlap bound `containedParamErrorBound` (Equation (13)), and optimal contained error bound `containedErrorBound` ($E_2$, Equation (14)).
- [`KernelProperties.lean`](Papers/arxiv_1806_01560/KernelProperties.lean):
  - Index and point symmetry (`regStokesletKernel_symm_index`, `regStokesletKernel_symm_points`), coincident-point evaluation (`regStokesletKernel_self_diag`, `regStokesletKernel_self_offDiag`), and two-sided near-field bounds (`regStokesletKernel_diag_ge`, `regStokesletKernel_diag_le`, `abs_regStokesletKernel_offDiag_le`).
  - Vector-form fundamental Stokeslet action of `oseenTensor` (`oseenTensor_mulVec_eq`, Equation (4)) and pointwise convergence `regStokesletKernel` $\to$ `oseenTensor` as $\varepsilon \to 0^+$ (`tendsto_regStokesletKernel_zero`).
  - Geometric characterization of disjointness via $\delta > 0$ (`isDisjointDiscretization_iff_minSetDist_pos`), trichotomy of discretization regimes (`discretization_trichotomy`), reduction of nearest-neighbor quadrature to Nyström quadrature when $\mathcal{F} = \mathcal{Q}$ (`nearestNeighborVelocity_eq_nystromVelocity`), and explicit 3D non-vacuity witnesses (`exists_disjoint_discretization_witness`, `exists_contained_discretization_witness`, `exists_general_discretization_witness`).
- [`QuadratureError.lean`](Papers/arxiv_1806_01560/QuadratureError.lean):
  - Exact derivative of $K^\varepsilon(r)$ (`hasDerivAt_nearSingularKernel`), sharp global bound $|(K^\varepsilon)'(r)| \le \frac{2}{3\sqrt{3}}\varepsilon^{-2}$ (`abs_deriv_nearSingularKernel_le_global`), monotone decay bound $|(K^\varepsilon)'(r)| \le |(K^\varepsilon)'(a)| \le a^{-2}$ for $\varepsilon/\sqrt{2} \le a \le r$ (`abs_deriv_nearSingularKernel_le_of_ge`), $\varepsilon$-independent far-field bound $|(K^\varepsilon)'(r)| \le a^{-2}$ for $0 < a \le r$ (`abs_deriv_nearSingularKernel_le_inv_sq`), and mean-value Lipschitz bound (`abs_nearSingularKernel_sub_le`).
  - Single- and multi-annulus radial quadrature error bounds (`annular_quadrature_cell_error_le`, `multi_annulus_quadrature_error_le`), exact inner-disk radial integral $\int_0^{2\pi}\int_0^\delta r K^\varepsilon(r)\,dr\,d\theta = 2\pi(\sqrt{\delta^2+\varepsilon^2}-\varepsilon) \le 2\pi\delta$ (`innerDiskKernelIntegral_eq`, `innerDiskKernelIntegral_le`, Equation (11)), and the full-disk $[0, 1]$ previous three-region error bound (`previous_three_region_bound`, Section 2.1).
  - Sharp annular and full-disk $[0, 1]$ quadrature and total error bounds for disjoint discretizations (`disjoint_first_annulus_bound`, `disjoint_nth_annulus_bound`, `disjoint_quadrature_error_bound`, `disjoint_total_error_bound` giving $E_1$, Section 2.2, Equation (12)).
  - Contained-case geometric annulus bound (`contained_nth_annulus_bound`), full-disk $[0, 1]$ parameterized overlap bounds (`contained_param_quadrature_error_bound`, `contained_param_error_bound`, Equation (13)), optimal crossover radius $\lambda = \sqrt{\varepsilon h_q}$ (`contained_optimal_param_eq`), full-disk $[0, 1]$ sharp contained bounds (`contained_quadrature_error_bound`, `contained_total_error_bound` giving $E_2$, Section 2.3, Equation (14)), and combined mixed general-case bound $E_1 + E_2$ (`general_mixed_error_bound`, Section 3, Section 5.3).
- [`ConditionNumber.lean`](Papers/arxiv_1806_01560/ConditionNumber.lean):
  - Euclidean $\ell_2$ condition number `l2CondNumber` and off-diagonal row sum `offDiagRowSum`, together with linear-system perturbation relative error bounds (`linear_system_perturbed_rel_error`, `linear_system_banach_rel_error`, Equation (15)) and the coupled general-case linear-system error bound (`general_mixed_linear_system_error_bound`, Section 3, line 215).
  - Diagonal lower bounds for nearest-neighbor matrices (`nearestNeighborMatrix_diag_ge_of_assigned`, `nearestNeighborMatrix_diag_ge_contained`, Equation (16)) and counterexample `disjoint_diag_global_min_dist_counterexample`.
  - Gershgorin real-eigenvalue enclosure (`gershgorin_real_eigenvalue_bounds`), real eigenvalue ratio upper bound $\mu_{\max}/\mu_{\min} \le (D_{\max} + C_Q)/(D_{\min} - C_Q)$ (`gershgorin_eigenvalue_ratio_le`), and exact algebraic identities and first-order asymptotic expansions for the Gershgorin eigenvalue-ratio bounds in Equations (17)–(18) (`contained_gershgorin_cond_eq_and_bound`, `disjoint_gershgorin_cond_eq_and_bound`; scoped to real eigenvalue ratios since `nearestNeighborMatrix` is generally non-symmetric), together with a concrete single-point witness (`nearestNeighborMatrix_one_point_gershgorin_witness`).

## Scope

- Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- All analytical derivations, definitions, full-disk radial quadrature inequalities, and Gershgorin/perturbation estimates in `main_v4.tex` are formalized. Numerical experiments and figures benchmarking the prolate spheroid test problem (Section 4, Figures 2–6, and Table 1) are empirical simulations outside the analytical theorems and are not formalized.
- Three minor discrepancies and convention clarifications in `arXiv:1806.01560v1` (`main_v4.tex`, Equations (11), (15), and (16)) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.
