# A Priori Error Analysis for Transient Problems Using Enhanced Velocity in Discrete Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yerlan Amanbek and Mary F. Wheeler, *"A priori error analysis for transient problems using Enhanced Velocity approach in the discrete-time setting"* (`arXiv:1812.04809v1`, submitted 2018-12-12; DOI `10.1016/j.cam.2019.05.009`).

## Scope

All mathematical definitions, intermediate lemmas, and main convergence theorems in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Continuous & Discrete Variational Formulation (`Section 2`, `Sections 3.1`–`3.3`)**: Linearized slightly compressible flow density relation (`Eq. (2)`), strong transient Darcy problem (`Eqs. (6)`–`(9)`), continuous weak flux formulation (`Eq. (11)`), Enhanced Velocity mixed finite element spaces and projections on non-matching rectangular meshes (`Eqs. (19)`–`(29)`, including the unnumbered Section 3.1 Lemma, `Eq. (25)`), discrete-time norms and Taylor truncation bounds (`Eqs. (30)`–`(33)`), and the fully discrete $\theta$-scheme with initial $L^2$-projection (`Eqs. (36)`–`(38)`).
- **Error Equations, Energy Identity & Stepwise Bounds (`Section 3.4`)**: Discrete error equations (`Eqs. (42)`–`(43)`), discrete error energy identity (`Eq. (44)`), discrete time-difference inner product coercivity (`Eq. (45)`), interface-strip reduction (`Eq. (46)`) and Remark 1, and stepwise energy bounds on the permeability consistency term $\mathbb{T}_1$, time-truncation residual term $\mathbb{T}_2$, and non-matching interface strip term $\mathbb{T}_3$.
- **Main Convergence Theorems (`Section 3.4`)**:
  - **Theorem 1 (Auxiliary error estimate, `Eq. (41)`)**: Auxiliary error estimate in $l^\infty(L^2(\Omega))$ for pressure and $l^2(L^2(\Omega))$ for velocity, yielding $\mathcal{O}(h^2 + h + \Delta t^2)$ for Backward Euler ($\theta = 1$) and $\mathcal{O}(h^2 + h + \Delta t^4)$ for Crank–Nicolson ($\theta = 0$).
  - **Theorem 2 (Error estimate, `Eq. (47)`)**: Total a priori error estimate combining Theorem 1 with $L^2$-projection (`Eq. (26)`) and $\Pi^*$ interpolation (`Eq. (27)`) bounds.
- **Numerical Examples 1 & 2 (`Sections 4.1`–`4.2`)**: Explicit construction of the four-subdomain non-matching grid on $(0, 1)^2$ with global mesh size $H = 1/(2m)$ (fine cells $h = 1/(4m)$), quasi-uniformity parameters $(\gamma, \sigma) = (1, 2)$, interface strip area bound $|\Omega^*| \le 2H$, verification that the manufactured solutions satisfy the strong PDE, boundary, and initial conditions, and instantiation of Theorem 2 for both examples. (Floating-point finite-element solver runs, empirical convergence tables/plots, and grid/DOF illustrations in Tables 1–2 and Figures 1–4 are numerical experiments and visualizations rather than mathematical theorems and are outside the scope of formal proof.)

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 4 (Non-matching grid) | [`FourBlockGridDefs.lean`](Papers/arxiv_1812_04809/FourBlockGridDefs.lean) | `FourBlockElem`, `fourBlockCell`, `fourBlockNonMatchingMesh` |
| Section 4 (Grid regularity & strip) | [`FourBlockGridProps.lean`](Papers/arxiv_1812_04809/FourBlockGridProps.lean) | `fourBlockNonMatchingMesh_meshSize`, `fourBlockNonMatchingMesh_isQuasiUniform`, `fourBlockNonMatchingMesh_interfaceStripMeasure_le` |
| Sections 3.2 & 3.4 (Time stepping & Gronwall) | [`TimeDiscretization.lean`](Papers/arxiv_1812_04809/TimeDiscretization.lean) | `timeStep`, `timeNode`, `thetaEval`, `linfL2NormSq`, `l2L2NormSq`, `discrete_time_diff_inner_ge`, `discrete_gronwall_le`, `taylor_truncation_backward_euler`, `taylor_truncation_crank_nicolson` |
| Sections 2, 3.1, 3.3 & 3.4 (Formulation & error eqs) | [`VariationalFormulation.lean`](Papers/arxiv_1812_04809/VariationalFormulation.lean) | `StrongTransientProblem`, `strong_to_weak_flux`, `StrongTransientProblem.deriv_errInterpP_inner_eq_zero`, `StrongTransientProblem.pt_errInterpP_inner_eq_zero`, `time_diff_errInterpP_inner_eq_zero`, `ThetaDiscreteScheme`, `errAuxP_zero`, `discrete_error_flux_eq`, `discrete_error_mass_eq` |
| Sections 4.1–4.2 (Manufactured solutions) | [`ManufacturedExamples.lean`](Papers/arxiv_1812_04809/ManufacturedExamples.lean) | `example1Pressure`, `example1Velocity`, `example1StrongProblem`, `example2Pressure`, `example2Velocity`, `example2StrongProblem` |
| Section 3.4 (Energy identity, Remark 1 & $\mathbb{T}_1, \mathbb{T}_2, \mathbb{T}_3$) | [`AuxiliaryError.lean`](Papers/arxiv_1812_04809/AuxiliaryError.lean) | `ThetaDiscreteScheme.error_energy_identity`, `ThetaDiscreteScheme.bound_T1_step`, `ThetaDiscreteScheme.bound_T2_step`, `ThetaDiscreteScheme.bound_T3_step` |
| Sections 3.4 & 4 (Theorems 1–2 & examples) | [`ErrorEstimates.lean`](Papers/arxiv_1812_04809/ErrorEstimates.lean) | `ThetaDiscreteScheme.auxiliary_error_estimate_general`, `ThetaDiscreteScheme.auxiliary_error_estimate_backward_euler`, `ThetaDiscreteScheme.auxiliary_error_estimate_crank_nicolson`, `priori_error_estimate_backward_euler`, `priori_error_estimate_crank_nicolson`, `example1_priori_error_estimate`, `example2_priori_error_estimate` |

## Source & Attribution

- **Title**: *A priori error analysis for transient problems using Enhanced Velocity approach in the discrete-time setting*
- **Author(s)**: Yerlan Amanbek, Mary F. Wheeler
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1812.04809 (`arXiv:1812.04809v1`, submitted 2018-12-12); DOI: https://doi.org/10.1016/j.cam.2019.05.009; Published (math.NA, DOI 10.1016/j.cam.2019.05.009)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
