> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Recovery of a potential in a fractional diffusion equation*
- **Author(s)**: William Rundell, Masahiro Yamamoto
- **Copyright**: Copyright © 2018 William Rundell, Masahiro Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.05971 (`arXiv:1811.05971v1`); arXiv math-ph (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

# Formalization of `arXiv:1811.05971v1`

This folder contains the Lean 4 formalization (under `namespace Papers.arxiv_1811_05971`, across the five modules in [Papers/arxiv_1811_05971/](Papers/arxiv_1811_05971/)) of William Rundell and Masahiro Yamamoto, *"Recovery of a potential in a fractional diffusion equation"* (`arXiv:1811.05971v1`, `math-ph`).

All sound mathematical definitions, lemmas, identities, inverse Sturm–Liouville uniqueness results, and analytical sensitivity/asymptotic derivations from the compiled preprint are formalized without `sorry`. In addition:

- **Theorem 2.1 (`pot_paper.tex:358-363`, `arXiv:1811.05971v1`)**: Under the compiled formulation of Equations (1) and (2) (`pot_paper.tex:138-144` and `pot_paper.tex:179-181`), both conditions prescribe or measure the same right-endpoint flux $u_x(1, t)$, so the stated uniqueness claim does not hold as printed. This is verified in Lean under **standard Lean axioms** by `Papers.arxiv_1811_05971.not_thm_uniquness` (together with smooth-forcing witness `thm_uniquness_refuted`, `not_thm_uniquness_smooth`, and `nonuniqueness_of_zero_forcing`). Downstream restatements depending on that literal formulation are omitted, while Sections 3–5 consistently analyze the intended Dirichlet-excitation ($u(0, t) = 0$, $u(1, t) = a(t)$) and Neumann-flux ($-u_x(1, t) = b(t)$) problem (see [Formalization Notes](#formalization-notes)).
- **Discrepancies with Sharp Repairs**: Five local formula/asymptotic discrepancies (Equation (4), Equation (6), the large-`t` decay of `K_\alpha`, the delta-kernel leading asymptotic, and the Equation (27) Jacobian derivative) are disproved and paired with repaired, proved theorems under **standard Lean axioms** (details in [Formalization Notes](#formalization-notes)).
- **Axiom Scope**: The entire formalization uses **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`. The Section 3 inverse uniqueness theorems (`lem_isl_nc_endpt*`, `cor_isl_nc_endpt*`, `lem_isl_two_spec*`, `remark_leftmost_reflection`) build on the proved theorem `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness` in [PaperLib/Analysis/SingularSturmLiouville/InverseDirichlet.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SingularSturmLiouville/InverseDirichlet.lean), which likewise uses standard Lean axioms only.

## Paper-to-Lean Coverage

| Source Item | Location (`pot_paper.tex`) | Lean Declaration(s) | Module | Notes / Axioms |
| :--- | :--- | :--- | :--- | :--- |
| Equations (1), (2) | `L138-181` | `CaputoBounded`, `IsDirectProblemSol`, `SatisfiesOverposedData`, `thm_uniquness_nonvacuity` | [FractionalDiffusionDirect.lean](Papers/arxiv_1811_05971/FractionalDiffusionDirect.lean) | Classical PDE carrier; standard Lean axioms |
| Theorem 2.1 | `L358-363` | `not_thm_uniquness`, `not_thm_uniquness_smooth`, `thm_uniquness_refuted`, `nonuniqueness_of_zero_forcing` | [FractionalDiffusionDirect.lean](Papers/arxiv_1811_05971/FractionalDiffusionDirect.lean) | Counterexample & refutation for literal Eqs. (1)–(2); standard Lean axioms |
| Equation (3), Lemma 2.1 | `L190-200` | `orderType`, `lem_mlf_entire`, `mittagLeffler_entireOrder_eq`, `mittagLeffler_orderType_eq_one` | [MittagLefflerProps.lean](Papers/arxiv_1811_05971/MittagLefflerProps.lean) | Standard Lean axioms |
| Lemma 2.2 (Equations (4)–(6)) | `L202-218` | `not_eqn_ML_recur1`, `eqn_ML_recur1_repaired`, `eqn_ML_recur1_rpow`, `eqn_ML_recur2`, `not_eqn_ML_recur3`, `eqn_ML_recur3_repaired` | [MittagLefflerProps.lean](Papers/arxiv_1811_05971/MittagLefflerProps.lean) | Disproofs + sharp repairs (Equations (4), (6)); standard Lean axioms |
| Lemma 2.3, Equation (7) | `L220-228` | `lem_mlf_asymptotic` | [MittagLefflerProps.lean](Papers/arxiv_1811_05971/MittagLefflerProps.lean) | Standard Lean axioms |
| Equation (16) & analytic bridge | `L373-382` | `potentialPrimitive`, `ae_eq_of_potentialPrimitive_eq_add_const`, `slSol`, `slSolDeriv`, `eq_slSol_of_hasDerivWithinAt`, `orderLE_slSol_end`, `slSol_neg_sq_asymptotic`, `slSol_end_eq_of_same_dirichlet_spectrum`, `slSolDeriv_end_eq_of_same_neumann_spectrum` | [SturmLiouvilleBridge.lean](Papers/arxiv_1811_05971/SturmLiouvilleBridge.lean) | Carathéodory ODE + growth order `1/2` + Hadamard; standard Lean axioms |
| Equations (20), (21) | `L471-496` | `slNormingConstant`, `eqn_rh_data_mul`, `eqn_rh_data_div`, `eqn_rh_data_div_complex`, `slNormingConstant_eq_of_same_dirichlet_endpt_deriv`, `slSolDeriv_end_eq_of_same_dirichlet_norming` | [InverseSturmLiouville.lean](Papers/arxiv_1811_05971/InverseSturmLiouville.lean) | Standard Lean axioms |
| Lemma 3.2 (1) & (2) | `L499-510` | `lem_isl_nc_endpt_part1`, `lem_isl_nc_endpt_part2`, `lem_isl_nc_endpt` | [InverseSturmLiouville.lean](Papers/arxiv_1811_05971/InverseSturmLiouville.lean) | Uses `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness`; standard Lean axioms |
| Corollary 3.1 | `L513-517` | `cor_isl_nc_endpt`, `cor_isl_nc_endpt_complex` | [InverseSturmLiouville.lean](Papers/arxiv_1811_05971/InverseSturmLiouville.lean) | Uses `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness`; standard Lean axioms |
| Lemma 3.1 (Borg 1946) | `L384-392` | `IsDirichletEigenvalueSeqL2`, `IsNeumannEigenvalueSeqL2`, `lem_isl_two_spec`, `lem_isl_two_spec_of_neumann_zeros` | [InverseSturmLiouville.lean](Papers/arxiv_1811_05971/InverseSturmLiouville.lean) | Uses `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness`; standard Lean axioms |
| Reflection duality (Remark 3.1), non-vacuity | `L519-522` | `reflectedPotential`, `slSolDeriv_reflectedPotential_end_mul`, `remark_leftmost_reflection`, `isl_joint_nonvacuity` | [InverseSturmLiouville.lean](Papers/arxiv_1811_05971/InverseSturmLiouville.lean) | `remark_leftmost_reflection` uses `hrynivMykytyuk_dirichlet_uniqueness`; standard Lean axioms |
| Equation (22) | `L559-565` | `parabolicDirichletSingle`, `eqn_lambda_residue_parabolic_single`, `eqn_lambda_residue_parabolic` | [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean) | Standard Lean axioms |
| Equations (23), (24) | `L604-627` | `kernelK`, `forwardMap`, `eqn_forward_map_single`, `eqn_forward_map_tsum` | [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean) | Standard Lean axioms |
| Decay of `K_\alpha` | `L642-650` | `tendsto_rpow_mul_kernelK`, `kernelK_asymp_const_pos`, `kernelK_isBigO_inv_rpow`, `not_kernelK_isBigO_inv_sq` | [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean) | Disproof of `O(t^{-2})` + sharp `\Theta(t^{-(1+\alpha)})`; standard Lean axioms |
| Equation (26) (`a = \delta_T`) | `L671-685` | `deltaKernel`, `tendsto_kernelK_div_width`, `deltaKernel_asymptotic`, `not_eqn_delta_asymptotic_literal` | [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean) | Disproof + sign/scale repair; standard Lean axioms |
| Equation (27) (`\partial_\lambda` Jacobian) | `L718-724` | `eqn_lambda_residue_delta_deriv_repaired`, `not_eqn_lambda_residue_delta_deriv` | [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean) | Disproof + repair; standard Lean axioms |
| Equation (29), `J_\alpha` | `L806-837` | `IsLinearizedSensitivitySol`, `IsLinearizedSensitivitySol.zero`, `.add`, `.smul`, `exists_nontrivial_linearizedSensitivitySol`, `frozenJacobianEntry` | [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean) | Sensitivity PDE carrier + nontrivial witness; standard Lean axioms |

## Module Map

- [MittagLefflerProps.lean](Papers/arxiv_1811_05971/MittagLefflerProps.lean): Section 2 Mittag-Leffler order/type, differential recurrences (Equations (4)–(6) disproofs/repairs), and Poincaré asymptotics.
- [FractionalDiffusionDirect.lean](Papers/arxiv_1811_05971/FractionalDiffusionDirect.lean): direct Caputo/parabolic Neumann IBVP carrier, non-vacuity witness, and refutation of the literal Theorem 2.1 statement.
- [SturmLiouvilleBridge.lean](Papers/arxiv_1811_05971/SturmLiouvilleBridge.lean): Carathéodory Sturm–Liouville bridge, `L²` potential-primitive recovery, order-`1/2` energy bound, negative-axis asymptotics, zero simplicity, and Hadamard uniqueness.
- [InverseSturmLiouville.lean](Papers/arxiv_1811_05971/InverseSturmLiouville.lean): Section 3 inverse Sturm–Liouville uniqueness results (Equation (20), Lemma 3.2, Corollary 3.1, Lemma 3.1), reflection duality, and `q = 0` joint non-vacuity.
- [ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean): Section 4–5 forward maps, sharp kernel asymptotics, Jacobian entry derivative repairs, and linearized potential sensitivity IBVP.
- [Formalization Notes](#formalization-notes): source discrepancy and convention log for `arXiv:1811.05971v1`.

## Scope Notes

- **Empirical figures**: `svfigs.tex` (Figure 1, `pot_paper.tex:857-935`) records numerical singular-value scatter plots of `J_\alpha` for `\alpha \in \{1/4, 1/2, 3/4, 1\}` and contains no theorem statements.

## Formalization Notes

This section records verified mathematical discrepancies and convention clarifications noted while formalizing William Rundell and Masahiro Yamamoto, *"Recovery of a potential in a fractional diffusion equation"* (`arXiv:1811.05971v1`, `pot_paper.tex`), together with the corresponding Lean 4 disproofs and sharp repairs in `Papers.arxiv_1811_05971`.

### 1. Overposed Neumann-to-Neumann Uniqueness (Theorem 2.1, `pot_paper.tex:358-363`)

- **Compiled claim (`pot_paper.tex:358-363`)**: Under the direct IBVP Equation (1) (`pot_paper.tex:138-144`, prescribing `u_x(0, t) = 0`, `u_x(1, t) = a(t)` for all `t > 0`, `u(x, 0) = 0`) with `\mathrm{supp}(a) \subseteq [0, T]` and `D_t^\alpha a \in L^\infty[0, T]`, measuring the overposed boundary condition Equation (2) (`pot_paper.tex:179-181`, `u_x(1, t) = b(t)` for `t > T`) is stated to determine `\{q(x), u(x, t)\}` uniquely.
- **Why the literal compiled formulation does not hold**: Both Equation (1) (for all `t > 0`) and Equation (2) (for `t > T`) prescribe or measure the right-endpoint Neumann flux `u_x(1, t)`. Since `\mathrm{supp}(a) \subseteq [0, T]`, every direct solution satisfies `u_x(1, t) = a(t) = 0` for all `t > T`, so `b(t) \equiv 0` identically for every potential `q`.
- **Relation to the intended formulation in Sections 3–5**: The subsequent separation-of-variables derivation (`pot_paper.tex:233-316`) sets `v(x, t) = u(x, t) - a(t)` (note that with `u_x(1, t) = a(t)`, `v_x = u_x` gives `v_x(1, t) = a(t)` rather than homogeneous `v_x(1, t) = 0` at `L238`), then takes Dirichlet eigenfunctions `\phi_j(1) = 0` (`L258`) and expands the Dirichlet trace `u(1, t)` (`L280`). Throughout Sections 3–5, the analysis consistently follows the intended Dirichlet-excitation (`u(0, t) = 0`, `u(1, t) = a(t)`) and Neumann-flux (`-u_x(1, t) = b(t)`) formulation, matching the coupling weights `\gamma_j = [\phi_j'(1) / \|\phi_j\|]^2` (`pot_paper.tex:727`) and the linearized sensitivity IBVP Equation (29) with `v(0, t) = v(1, t) = 0` (`pot_paper.tex:806-813`).
- **Lean formalization** (using **standard Lean axioms only** in [FractionalDiffusionDirect.lean](Papers/arxiv_1811_05971/FractionalDiffusionDirect.lean)):
  - `Papers.arxiv_1811_05971.thm_uniquness_nonvacuity`: proves all standing and local hypotheses of Theorem 2.1 hold jointly on a classical solution (`\alpha = 1/2`, `T = 1`, `a(t) = t^3(1 - t)^3 \mathbf{1}_{[0, 1]}(t)`).
  - `Papers.arxiv_1811_05971.thm_uniquness_refuted`: constructs explicit classical Fourier–Mittag-Leffler solutions for `q_1 \equiv 1` and `q_2 \equiv 2` sharing `a(t) = t^3(1 - t)^3 \mathbf{1}_{[0, 1]}(t)`, `\alpha = 1/2`, `T = 1`, and `b \equiv 0`, with `\neg (q_1 =ᵐ q_2)`.
  - `Papers.arxiv_1811_05971.not_thm_uniquness` and `Papers.arxiv_1811_05971.not_thm_uniquness_smooth`: formally refute the literal statement of Theorem 2.1 under all standing/local hypotheses.
  - `Papers.arxiv_1811_05971.nonuniqueness_of_zero_forcing`: exhibits non-uniqueness for all `\alpha \in (0, 1]` and `T > 0` with `a \equiv 0`, `b \equiv 0`.
- **Downstream restatements not formalized**: the uniqueness assertions for the literal pair Equations (1) and (2) restated in Section 3 (`pot_paper.tex:547-550`) and in the Conclusion (`pot_paper.tex:936-937`) depend directly on Theorem 2.1 and are omitted. All independent Section 3 inverse Sturm–Liouville uniqueness results and Section 4–5 analytical representations remain sound and are fully formalized.

---

### 2. First Mittag-Leffler Derivative Factor (Lemma 2.2, Equation (4), `pot_paper.tex:205`)

- **Compiled claim (`pot_paper.tex:203-206`)**: `\alpha \lambda \frac{d}{dx} E_{\alpha,1}(-\lambda x) = -E_{\alpha,\alpha}(-\lambda x)` for `0 < \alpha \le 1`, `x > 0`, `\lambda > 0`.
- **Discrepancy and repair**: Since `\frac{d}{dx} E_{\alpha,1}(-\lambda x) = -(\lambda / \alpha) E_{\alpha,\alpha}(-\lambda x)`, the left-hand multiplier is `\alpha / \lambda`, not `\alpha \lambda` (at `\alpha = 1, x = 1, \lambda = 2`, the stated LHS gives `-4 e^{-2}` instead of `-e^{-2}`). The paper's downstream integration by parts (`pot_paper.tex:288`) instead differentiates `E_{\alpha,1}(-\lambda s^\alpha)`, whose derivative is `-\lambda s^{\alpha-1} E_{\alpha,\alpha}(-\lambda s^\alpha)`.
- **Lean formalization** ([MittagLefflerProps.lean](Papers/arxiv_1811_05971/MittagLefflerProps.lean), standard Lean axioms):
  - Disproof: `Papers.arxiv_1811_05971.not_eqn_ML_recur1`.
  - Repairs: `Papers.arxiv_1811_05971.eqn_ML_recur1_repaired`, `eqn_ML_recur1_deriv_repaired`, and `eqn_ML_recur1_rpow`.

---

### 3. Spurious Factor in Lemma 2.2 Equation (6) (`pot_paper.tex:213-217`) and Section 4 Jacobian Derivative Equation (27) (`pot_paper.tex:718-724`)

- **Compiled claims**:
  - Equation (6) (`pot_paper.tex:213-217`): states `\frac{d}{dz} E_{\alpha,\beta}(az) = \frac{a}{\alpha z} (E_{\alpha,\beta-1}(az) - (\beta - 1) E_{\alpha,\beta}(az))`, containing a spurious numerator factor `a`.
  - Equation (27) (`pot_paper.tex:718-724`, which reuses the same TeX label as Equation (26) at `pot_paper.tex:671`): substituting `\beta = 1 + \alpha` and `z = -\lambda` with `a = s^\alpha` writes `\frac{\partial}{\partial \lambda} E_{\alpha,\alpha+1}(-\lambda s^\alpha) = \frac{s^\alpha}{\alpha \lambda} (\alpha E_{\alpha,\alpha+1}(-\lambda s^\alpha) - E_{\alpha,\alpha}(-\lambda s^\alpha))`, inheriting the spurious `s^\alpha` factor and reversing the sign.
- **Repairs**:
  - `\frac{d}{dz} E_{\alpha,\beta}(az) = \frac{1}{\alpha z} (E_{\alpha,\beta-1}(az) - (\beta - 1) E_{\alpha,\beta}(az))`.
  - `\frac{\partial}{\partial \lambda} E_{\alpha,\alpha+1}(-\lambda s^\alpha) = \frac{1}{\alpha \lambda} (E_{\alpha,\alpha}(-\lambda s^\alpha) - \alpha E_{\alpha,\alpha+1}(-\lambda s^\alpha))`.
- **Lean formalization** (standard Lean axioms):
  - `Papers.arxiv_1811_05971.not_eqn_ML_recur3`, `eqn_ML_recur3_repaired`, `eqn_ML_recur3_deriv_repaired` ([MittagLefflerProps.lean](Papers/arxiv_1811_05971/MittagLefflerProps.lean)).
  - `Papers.arxiv_1811_05971.not_eqn_lambda_residue_delta_deriv`, `eqn_lambda_residue_delta_deriv_repaired` ([ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean)).

---

### 4. Large-`t` Asymptotic Decay of `K_\alpha(t, \lambda)` (`pot_paper.tex:642-650`)

- **Compiled claim (`pot_paper.tex:646-650`)**: The step-forcing kernel `K_\alpha(t, \lambda) = t^\alpha E_{\alpha,\alpha+1}(-\lambda t^\alpha) - (t - T)^\alpha E_{\alpha,\alpha+1}(-\lambda(t - T)^\alpha)` is stated to decay as `O(t^{-2})` for `t \gg T` and every `0 < \alpha < 1`, independently of `\alpha`.
- **Discrepancy and repair**: From `E_{\alpha,\alpha+1}(-z) = z^{-1} - \Gamma(1 - \alpha)^{-1} z^{-2} + O(z^{-3})`, multiplying by `t^\alpha` gives `\lambda^{-1} - \lambda^{-2} \Gamma(1 - \alpha)^{-1} t^{-\alpha} + O(t^{-2\alpha})`. Subtracting the `(t - T)` contribution cancels the leading `\lambda^{-1}` constants and leaves `\lambda^{-2} \Gamma(1 - \alpha)^{-1} ((t - T)^{-\alpha} - t^{-\alpha}) = \frac{\alpha T}{\lambda^2 \Gamma(1 - \alpha)} t^{-1-\alpha} + O(t^{-1-2\alpha}) + O(t^{-2-\alpha})`. Hence `t^{1+\alpha} K_\alpha(t, \lambda) \to \frac{\alpha T}{\lambda^2 \Gamma(1 - \alpha)} > 0`, so `K_\alpha(\cdot, \lambda) = O(t^{-(1+\alpha)})` and `K_\alpha(\cdot, \lambda) \notin O(t^{-2})` whenever `0 < \alpha < 1`, `T > 0`, and `\lambda > 0`.
- **Lean formalization** ([ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean), standard Lean axioms):
  - `Papers.arxiv_1811_05971.tendsto_rpow_mul_kernelK`, `kernelK_asymp_const_pos`, `kernelK_isBigO_inv_rpow`, and disproof `Papers.arxiv_1811_05971.not_kernelK_isBigO_inv_sq`.

---

### 5. Delta-Forcing Kernel Leading Asymptotic (`pot_paper.tex:683`)

- **Compiled claim (`pot_paper.tex:683`, for Equation (26) at `pot_paper.tex:671-675`)**: For `a(t) = \delta_T(t)`, the kernel `\tilde t^{\alpha - 1} E_{\alpha,\alpha}(-\lambda \tilde t^\alpha)` is stated to have asymptotic behavior `\frac{1}{\Gamma(-\alpha)} t^{-1-\alpha} + O(t^{-1-2\alpha})`.
- **Discrepancy and repair**: From Lemma 2.3 (`N = 2`, `\beta = \alpha`) with `z = \lambda \tilde t^\alpha` and `1/\Gamma(0) = 0`, the `k = 2` term is `-\frac{1}{\Gamma(-\alpha) (\lambda \tilde t^\alpha)^2}`, giving `-\frac{1}{\lambda^2 \Gamma(-\alpha)} \tilde t^{-1-\alpha} + O(\tilde t^{-1-2\alpha})`. Since `\Gamma(-\alpha) < 0` for `0 < \alpha < 1`, the paper's stated leading coefficient has the opposite sign (negative instead of positive) and omits `\lambda^{-2}`.
- **Lean formalization** ([ReconstructionAnalysis.lean](Papers/arxiv_1811_05971/ReconstructionAnalysis.lean), standard Lean axioms):
  - Disproof: `Papers.arxiv_1811_05971.not_eqn_delta_asymptotic_literal`.
  - Repair: `Papers.arxiv_1811_05971.deltaKernel_asymptotic`.

---

### 6. Convention Clarification: Norming Constant in Lemma 3.2 (`pot_paper.tex:499-510`)

- In Lemma 3.2(2) (`pot_paper.tex:506`), the manuscript writes `\rho_n = \|\phi(1.; q, \lambda_n)\|`. Following the paper's earlier definition at `pot_paper.tex:447` (`\rho_n := \|\phi(x; q, \lambda_n)\|^2`) and `pot_paper.tex:469-474` (Equation (20), `\int_0^1 \phi_n^2\,dx = \dot\phi_n(1)\phi_n'(1)`), `Papers.arxiv_1811_05971.slNormingConstant` formalizes `\rho_n = \int_0^1 \phi(x; q, \lambda_n)^2\,dx > 0` (which uniquely determines `\|\phi_n\|_{L^2(0,1)} = \sqrt{\rho_n}`).
