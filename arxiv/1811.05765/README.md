# Koopman-Based Non-Intrusive Projection-Based Reduced-Order Modeling (Part II: Application)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, geometric operator interpolation, compressible
Euler observable lifting, airfoil parameterization, Gaussian process baseline, and hyper-reduction
methods from `arXiv:1811.05765v2`.

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in
`arXiv:1811.05765v2` (S. Ashwin Renganathan, *"Koopman-Based Approach to Non-intrusive
Projection-Based Reduced-Order Modeling with Black-Box High-Fidelity Models. Part II:
Application"*, submitted November 10, 2018; DOI: `10.2514/1.J058744`), together with their
formalized counterexamples and amended statements in Lean 4.

---

### 1. Subspace Condition for Positive Definiteness of the Reduced Normal Matrix

- **Location**: `arXiv:1811.05765v2`, Section II.B, `main.tex` lines
  221–222.
- **Printed statement**: Following Equation `\eqref{e:conmin}`, the text notes that
  $\mathbf{A}^\top \mathbf{A}$ is symmetric positive semidefinite and states that *"multiplication
  by orthogonal matrix $\mathbf{\Phi}$ of rank $k$ where $k < \mathrm{rank}(A)$ ensures
  $\tilde{\mathbf{B}}$ is SPD"*, where $\tilde{\mathbf{B}} = \mathbf{\Phi}^\top \mathbf{A}^\top
  \mathbf{A} \mathbf{\Phi}$.
- **Note**: In the paper's Koopman-lifted setting, $\mathbf{A} \in
  \mathbb{R}^{4N \times 8N}$ is an underdetermined finite-volume block operator whose nullspace has
  dimension at least $4N$ (`four_mul_le_finrank_ker_eulerDiscreteMatrix`). Consequently, a
  block-diagonal trial basis $\mathbf{\Phi} = \mathrm{blkdiag}(\Phi_1, \dots, \Phi_8)$ with
  orthonormal columns can satisfy $0 < k < \mathrm{rank}(\mathbf{A})$ while a nonzero linear
  combination of its columns lies in $\ker(\mathbf{A})$, making $\tilde{\mathbf{B}}$ singular rather
  than positive definite. For example, in the second momentum row of Equation `\eqref{e:Euler_FOM}`
  ($\mathbf{G}_y \mathbf{y}_3 + \mathbf{G}_x \mathbf{y}_4 + \mathbf{G}_x \mathbf{y}_5$), equal
  orthonormal modes on $y_4 = p$ and $y_5 = \rho u^2$ with opposite signs produce a nonzero vector
  in $\ker(\mathbf{A}) \cap \mathrm{range}(\mathbf{\Phi})$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_1811_05765.not_posDef_reducedNormalMatrix_eulerFin2`
    (`Papers/arxiv_1811_05765/SpdInterpolation.lean`): on a two-cell ($N = 2$) 2D compressible Euler
    discrete operator $\mathbf{A} = \mathtt{eulerDiscreteMatrix}\;\mathbf{I}_2\;\mathbf{I}_2$ of
    rank $8$, constructs an orthonormal block-diagonal POD basis of rank $k = 3 < 8$ for which
    `¬ (reducedNormalMatrix A (podBlockBasis Φ)).PosDef`.
  - `Papers.arxiv_1811_05765.not_posDef_reducedNormalMatrix_eulerAllActive`
    (`Papers/arxiv_1811_05765/SpdInterpolation.lean`): on a three-cell ($N = 3$) 2D compressible
    Euler discrete operator of rank $12$ with every observable block active ($k_i = 1$ for all
    $i \in \{1, \dots, 8\}$, total rank $k = 8 < 12$), proves that `podBlockBasis` has orthonormal
    columns yet `reducedNormalMatrix` is not positive definite.
- **Formalized statement**:
  - `Papers.arxiv_1811_05765.posDef_reducedNormalMatrix_iff_disjoint_ker_range` and
    `Papers.arxiv_1811_05765.posDef_reducedNormalMatrix_iff_of_isOrthonormalCols` prove that for
    general $\mathbf{A}$ and $\mathbf{\Phi}$, $\tilde{\mathbf{B}} \succ 0$ holds if and only if
    $\ker(\mathbf{A}) \cap \mathrm{range}(\mathbf{\Phi}) = \{0\}$ and $\mathbf{\Phi}$ has full
    column rank (which implies $k \le \mathrm{rank}(\mathbf{A})$ via
    `le_rank_of_posDef_reducedNormalMatrix`, including the $k = \mathrm{rank}(\mathbf{A})$ boundary
    case). Positive companion witnesses on the same 2D Euler operators are verified in
    `posDef_reducedNormalMatrix_eulerFin2` and `posDef_reducedNormalMatrix_eulerAllActive`.

---

### 2. Parenthesization of the Anchored SPD Exponential Map

- **Location**: `arXiv:1811.05765v2`, Section II.B, Equation (13)
  (, `main.tex` line 230) and Equation (14) (, `main.tex` line
  236).
- **Printed statement**: Equation (13) writes the Riemannian exponential map at an SPD anchor
  $\tilde{\mathbf{B}}_0 \in \mathcal{M}$ applied to a symmetric tangent matrix $\tilde{\mathbf{B}}'$
  as
  $$\mathbf{Exp}_{\tilde{\mathbf{B}}_0} \tilde{\mathbf{B}} = \tilde{\mathbf{B}}_0^{1/2} \left(\tilde{\mathbf{B}}_0^{-1/2} \exp(\tilde{\mathbf{B}}') \tilde{\mathbf{B}}_0^{-1/2}\right) \tilde{\mathbf{B}}_0^{1/2}.$$
- **Note**: Placing the whitening factors $\tilde{\mathbf{B}}_0^{-1/2}$ outside
  $\exp(\cdot)$ rather than inside its argument causes the outer $\tilde{\mathbf{B}}_0^{1/2}$ and
  inner $\tilde{\mathbf{B}}_0^{-1/2}$ factors to cancel identically by matrix associativity,
  reducing the right-hand side to the unanchored matrix exponential $\exp(\tilde{\mathbf{B}}')$
  regardless of $\tilde{\mathbf{B}}_0$. Whenever $\tilde{\mathbf{B}}_0 \neq \mathbf{I}$ (for
  example $\tilde{\mathbf{B}}_0 = 2 \mathbf{I}_2$), the printed formula evaluates at the zero
  tangent matrix to $\mathbf{I}_2 \neq \tilde{\mathbf{B}}_0$ and fails to invert the logarithmic map
  of Equation (14). (Additionally, the left-hand sides $\mathbf{Exp}_{\tilde{\mathbf{B}}_0}
  \tilde{\mathbf{B}}$ and $\mathbf{Log}_{\tilde{\mathbf{B}}_0} \tilde{\mathbf{B}}'$ in Equations
  13–14 interchange the manifold symbol $\tilde{\mathbf{B}}$ and tangent symbol
  $\tilde{\mathbf{B}}'$ relative to the right-hand sides.)
- **Counterexamples in Lean**:
  - `Papers.arxiv_1811_05765.spdExpPrinted_eq_exp`
    (`Papers/arxiv_1811_05765/SpdInterpolation.lean`): proves `spdExpPrinted B₀ B' =
    NormedSpace.exp B'` for every SPD matrix `B₀`.
  - `Papers.arxiv_1811_05765.spdExpPrinted_zero_ne_erratumAnchorFin2` and
    `Papers.arxiv_1811_05765.spdExpPrinted_spdLog_self_ne_erratumAnchorFin2`: for the $2 \times 2$
    SPD anchor `erratumAnchorFin2 = (2 : ℝ) • 1`, prove `spdExpPrinted B₀ 0 ≠ B₀` and
    `spdExpPrinted B₀ (spdLog B₀ B₀) ≠ B₀`.
- **Formalized statement**:
  - `Papers.arxiv_1811_05765.spdExp` defines the standard affine-invariant exponential map
    $$\mathrm{Exp}_{\tilde{\mathbf{B}}_0}(\tilde{\mathbf{B}}') = \tilde{\mathbf{B}}_0^{1/2} \exp\!\left(\tilde{\mathbf{B}}_0^{-1/2} \tilde{\mathbf{B}}' \tilde{\mathbf{B}}_0^{-1/2}\right) \tilde{\mathbf{B}}_0^{1/2},$$
    matching Equation `\eqref{e:SPD_f}` (`spdFunctionalMap`) and reference `[Rahman2005]`. Mutual
    inverse identities, basepoint preservation, smooth manifold diffeomorphism structure, and
    compatibility with affine-invariant geodesics are proved in `spdExp_zero`, `spdExp_spdLog`,
    `spdLog_spdExp`, `spdExpDiffeomorph`, and `coe_geodesic_eq_spdExp_smul_spdLog`.

---

### 3. Process Variance Factor in the Kriging Log Marginal Likelihood

- **Location**: `arXiv:1811.05765v2`, Section V.A, Equation (27)
  (, `main.tex` lines 572–576).
- **Printed statement**: Under the homoscedastic zero-mean Gaussian process model
  $\tilde{\mathbf{y}}^j \sim \mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{R})$ of Equations
  `\eqref{e:krig_underlying_fn}`–`\eqref{e:Krig_joint_normal}`, the text states that the
  hyperparameters $(\ell, \sigma^2)$ are determined by maximizing the log marginal likelihood
  $$\log p\!\left(\tilde{\mathbf{y}}^j \mid \boldsymbol{\Theta}, \ell, \sigma^2\right) = -\frac{1}{2} (\tilde{\mathbf{y}}^j)^\top \mathbf{R}^{-1} \tilde{\mathbf{y}}^j - \frac{1}{2} \log |\mathbf{R}| - \frac{M}{2} \log(2\pi).$$
- **Note**: Because the $M \times M$ covariance matrix is $\mathbf{C} =
  \sigma^2 \mathbf{R}$ rather than $\mathbf{R}$, one has $\mathbf{C}^{-1} = \sigma^{-2}
  \mathbf{R}^{-1}$ and $|\mathbf{C}| = \sigma^{2M} |\mathbf{R}|$. The printed right-hand side
  contains no dependence on $\sigma^2$ and agrees with the log-density of
  $\mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{R})$ only when $\sigma^2 = 1$ (or when $\mathbf{R}$ on
  the right-hand side is replaced by $\mathbf{C} = \sigma^2 \mathbf{R}$).
- **Counterexample in Lean**:
  - `Papers.arxiv_1811_05765.erratum3_logML_discrepancy`
    (`Papers/arxiv_1811_05765/KrigingAndDesign.lean`): for $M = 2$ distinct parameter snapshots,
    lengthscale $\ell = 1$, squared-exponential correlation matrix $\mathbf{R} =
    \mathtt{krigCorrMatrix}\;1\;\Theta \succ 0$, process standard deviation $\sigma = 2$
    ($\sigma^2 = 4$), and observation vector $\tilde{\mathbf{y}}^j = [1, 0]^\top$, proves that the
    multivariate Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R) y`
    is strictly positive and its logarithm differs strictly from the printed formula
    `krigLogMLPrinted R y`.
- **Formalized statement**:
  - `Papers.arxiv_1811_05765.krigLogML` and
    `Papers.arxiv_1811_05765.log_multivariateGaussianPDFReal_eq_krigLogML` prove that for all
    $\sigma > 0$ and $\mathbf{R} \succ 0$,
    $$\log p\!\left(\tilde{\mathbf{y}}^j \mid \boldsymbol{\Theta}, \ell, \sigma^2\right) = -\frac{1}{2\sigma^2} (\tilde{\mathbf{y}}^j)^\top \mathbf{R}^{-1} \tilde{\mathbf{y}}^j - \frac{1}{2} \log |\mathbf{R}| - \frac{M}{2} \log(\sigma^2) - \frac{M}{2} \log(2\pi),$$
    which specializes to the printed formula at $\sigma^2 = 1$ (`krigLogML_one`) and equals the
    printed formula evaluated at $\mathbf{C} = \sigma^2 \mathbf{R}$
    (`krigLogML_eq_krigLogMLPrinted_cov`). Moreover, for $M > 0$ and $\tilde{\mathbf{y}}^j \neq
    \mathbf{0}$, `isMaxOn_krigLogML_iff_eq_varianceMLE` proves that
    $\hat{\sigma}^2 = \frac{1}{M} (\tilde{\mathbf{y}}^j)^\top \mathbf{R}^{-1} \tilde{\mathbf{y}}^j$
    (`krigVarianceMLE`) is the unique global maximizer of `krigLogML` over $\sigma^2 > 0$.

## Source & Attribution

- **Title**: *Koopman-Based Approach to Non-intrusive Projection-Based Reduced-Order Modeling with Black-Box High-Fidelity Models. Part II: Application*
- **Author(s)**: S. Ashwin Renganathan
- **Copyright**: Copyright © 2018 S. Ashwin Renganathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.05765 (`arXiv:1811.05765v2`, submitted November 10, 2018); DOI: https://doi.org/10.2514/1.J058744; *AIAA Journal* (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, equations, operator identities, optimization formulations,
and probabilistic/geometric properties across Sections I–V and Appendices A and C of
`arXiv:1811.05765v2` are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

**Empirical and black-box CFD benchmarks outside formal scope**:
- Commercial black-box CFD solver (`STARCCM+`) simulations on unstructured NACA0012 and RAE2822
  grids and the resulting empirical validation plots and error tables (Section IV and Appendix B,
  Tables 6–7).
- Heuristic Genetic Algorithm optimization convergence histories (Section V.B, Figure 10) and SQP
  iteration counts.
- Empirical 4,000-sample Monte Carlo CFD/ROM executions and output moment tables (Section V.C,
  Table 3).
- Serial desktop / HPC wall-clock timing comparisons and asymptotic FLOPS summary tables
  (Section V.D, Tables 4–5).

## Module Overview

All paper-specific declarations reside in `namespace Papers.arxiv_1811_05765` and are re-exported
by `Papers/arxiv_1811_05765.lean`:

| Module | Paper Section(s) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_1811_05765/KoopmanRom.lean` | Section II, Section II.A (`\eqref{e:nl_static_FOM}`–`\eqref{e:conmin}`, line 415) | Koopman observable lifting, underdetermined linear FOM + nonlinear algebraic closure equivalence, thin-SVD POD basis extraction, singular-value vs. squared Frobenius energy retention bound, block-diagonal POD trial basis, Petrov–Galerkin $\Psi = A \Phi$ / normal-equation Galerkin equivalence, and constrained ROM nonlinear programming. |
| `Papers/arxiv_1811_05765/SpdInterpolation.lean` | Section II.B (`\eqref{e:SPD_f}`–`\eqref{e:LogSPD}`, Figure 2 ), Section IV (line 479) | Sharp $\ker(A) \cap \mathrm{range}(\Phi) = \{0\}$ criterion for SPD reduced normal matrices, affine-invariant functional calculus, global $C^k$ anchored `spdExp`/`spdLog` manifold diffeomorphism on `Matrix.posDefOpens` and trace-metric geodesic compatibility, standardized Euclidean nearest-snapshot selection, multivariate Lagrange tangent-space ROM interpolation preserving `PosDef` at all real weights, and quadratic Lagrange counterexample leaving $\mathrm{SPD}(2)$ under direct Euclidean interpolation. |
| `Papers/arxiv_1811_05765/CompressibleEuler.lean` | Section I (line 95), Section III.A (`\eqref{e:Euler_cons}`–`\eqref{e:error_metrics}`, Table 1) | 2D steady compressible inviscid Euler fluxes bridged to conservative variables, 8-observable continuous Fréchet-derivative PDE equivalence, discrete $4N \times 8N$ finite-volume block operator, kernel dimension $\ge 4N$ and full row rank $4N$ under invertible gradient blocks, 4 rational closure equations, bijective primitive-state recovery (`eulerStateObsEquiv`), aerodynamic relative error metrics, and NACA0012 / RAE2822 freestream states. |
| `Papers/arxiv_1811_05765/CstParameterization.lean` | Section III.B, Appendix A (`\eqref{e:class_fn}`–`\eqref{e:CST_param}`) | CST class function $c_{n_1}^{n_2}(\psi) = \psi^{n_1}(1-\psi)^{n_2}$, monomial and Bernstein shape bases, unit shape partition of unity, unique Bernstein basis peak at $i/n$, monomial–Bernstein `LinearEquiv`, chord-symmetry characterization, NACA0012 symmetry and interior thickness positivity, RAE2822 camber asymmetry, compact convex $\pm 30\%$ perturbation boxes, and nodal least-squares CST fitting. |
| `Papers/arxiv_1811_05765/KrigingAndDesign.lean` | Section I (line 95), Section V.A–V.C (`\eqref{e:krig_underlying_fn}`–`\eqref{e:Inverse_design_ROM}`) | Stationary squared-exponential kernel strict positive definiteness, augmented joint correlation PSD/PD structure, measure-theoretic regular conditional Gaussian posterior (`condDistrib_krigJointCov`) with exact nodal interpolation, log marginal likelihood density theorem and unique closed-form variance MLE, midpoint violation of $p = \rho R T$ and Euler observable closure under POD + Kriging, Weierstrass existence for Petrov–Galerkin ROM inverse design over CST boxes, and Epanechnikov Parzen–Rosenblatt KDE probability measures. |
| `Papers/arxiv_1811_05765/Deim.lean` | Appendix C (Eqs. 34–40) & End-to-End Synthesis | DEIM row selection and $q \times q$ coefficient solve, oblique projection and greedy Chaturantabut–Sorensen Euclidean error bound, state-independent $k \times q$ precomputation for componentwise nonlinearities, discrete Euler $h_1$ hyper-reduction and orthonormal co-basis collapse $\Phi_5^\top \Phi_5 [\Phi_5(\varrho_5, :)]^{-1} = [\Phi_5(\varrho_5, :)]^{-1}$, and a non-degenerate multi-cell ($N = 2$, $\gamma = 7/5$, $S = 4$, $O = 8$) 2D Euler + Koopman-ROM + CST + DEIM synthesis (`euler_koopman_rom_deim_joint_witness`). |
