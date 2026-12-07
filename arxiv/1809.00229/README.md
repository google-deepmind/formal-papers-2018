# Formalization of `arXiv:1809.00229`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes recorded while formalizing `main.tex` (`arXiv:1809.00229`).

### Note

#### 1. Separated-Boundary Energy Space vs. $W^{1,2}_0(0, \pi)$ (Remark 3, L207; Section 3, L419)

In `main.tex` (Remark 3 at L207 and Section 3 at L419), eigenfunctions and weak solutions of $(NP_\delta)$ under general separated boundary conditions $u(0)\cos\alpha + u'(0)\sin\alpha = 0$, $u(\pi)\cos\alpha + u'(\pi)\sin\alpha = 0$ are described as belonging to $W^{1,2}_0(0, \pi)$. When $\sin\alpha \neq 0$, eigenfunctions and weak solutions do not satisfy zero Dirichlet boundary conditions $u(0) = u(\pi) = 0$; rather, they belong to the separated-boundary Sobolev subspace $V_{\alpha,\alpha}(0, \pi) \subseteq W^{1,2}(0, \pi)$ (`SturmLiouville.EnergySpace Real.pi_pos α α`), with $V_{\alpha,\alpha}(0, \pi) = W^{1,2}_0(0, \pi)$ only when $\sin\alpha = 0$.

- **Formalization**: `Papers.arxiv_1809_00229.IsWeakNonlinearSol` and `Papers.arxiv_1809_00229.slEigvec` use `SturmLiouville.EnergySpace Real.pi_pos α α`.
- **Lean counterexample**: `Papers.arxiv_1809_00229.neumann_weakSol_not_mem_w1p0` (`Papers/arxiv_1809_00229/MainResults.lean`) constructs the constant function $u \equiv 1$ at $\alpha = \pi/2$, $q_0 = 0$, $\lambda = 1$, proving it is a nonzero weak solution of $(NP_{-1})$ satisfying all standing assumptions of the paper while lying outside $W^{1,2}_0(0, \pi)$.

### Minor Notation and Typographical Notes

- **Interval $[0, 1]$ vs. $[0, \pi]$** (`L207`, `L262–277`, `L312`, `L426–432`, `L447`): the source occasionally writes $[0, 1]$, $\int_0^1$, or $C[0, 1]$ in place of $[0, \pi]$, $\int_0^\pi$, and $C[0, \pi]$. All Lean declarations consistently use $(0, \pi)$ and $[0, \pi]$.
- **Cross-reference and subscript typos**: `L222` writes $\sigma_p(\mathcal{L}[q])$ where $\sigma_p(\mathcal{L}[q_0])$ is intended; `L359` writes $D\lambda_1(q)$ where $D\lambda_k(q)$ is intended; `L415` cites `Corollary \ref{cor1}` where `Corollary \ref{cor2}` (Corollary 2, uniform lower bound on $\lambda_1(q_j)$) is used.
- **Hölder exponent in Remark 3** (`L207`): the paper writes $C^{1,\beta}[0,1]$-regularity with $\beta \in (0, 1)$. By the one-dimensional Sobolev embedding $W^{2,2}(0, \pi) \hookrightarrow C^{1, 1/2}([0, \pi])$ (`Cauchy–Schwarz` on $\int_x^y |u''|$), $C^{1,\beta}([0, \pi])$ holds unconditionally for $\beta = 1/2$ and all $\beta \in (0, 1/2]$ (`Papers.arxiv_1809_00229.remark2_c1_half_regularity_slEigvec` and `remark2_c1_half_regularity_nonlinear`).

## Source & Attribution

- **Title**: *On an inverse spectral problem and a generalized Sturm's nodal theorem for nonlinear boundary value problems*
- **Author(s)**: Y. Sh. Ilyasov, N. F. Valeev
- **Copyright**: Copyright © 2018 Y. Sh. Ilyasov, N. F. Valeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.00229 (`arXiv:1809.00229v1`); arXiv math.AP (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Y. Sh. Ilyasov and N. F. Valeev's paper (`arXiv:1809.00229`) on the 1-parameter inverse optimization spectral problem $P(k)$ for the regular Sturm–Liouville operator $\mathcal{L}[q] u = -u'' + q(x) u$ on $(0, \pi)$ with separated boundary conditions
$$u(0)\cos\alpha + u'(0)\sin\alpha = 0, \qquad u(\pi)\cos\alpha + u'(\pi)\sin\alpha = 0,$$
and the generalized Sturm's nodal theorem for the cubic nonlinear boundary value problem $(NP_\delta)$:
$$-u'' + q_0(x) u = \lambda u + \delta u^3, \quad x \in (0, \pi), \qquad \delta \in \{1, -1\}.$$

Every theorem, proposition, lemma, corollary, and remark in the compiled source (`main.tex`) is proved in full inside `namespace Papers.arxiv_1809_00229` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. In particular, Theorem 1 `(1°)–(3°)` is proved for every `k ≥ 1` (generalizing the paper's Section 3 exposition for `k = 2`) and every boundary angle `α ∈ ℝ`.

## Module and Declaration Map

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Operator, separated BCs, problem $P(k)$, $(NP_\delta)$ (L120–168) | `slEigval`, `slEigvec`, `slEigvecWkp`, `spectralLevelSet`, `IsInverseSpectralMin`, `nonlinearShiftPotential`, `IsWeakNonlinearSol`, `exists_wkp_two_of_isWeakNonlinearSol` | `Defs.lean` |
| Proposition 1 (, L256–258): $W^{2,2}$ eigenfunction bound | `prop2_eigenfunction_wkp_two_le`, `prop2_eigenfunction_wkp_two_bounded` | `Preliminaries.lean` |
| Lemma 2 (L290–295): uniform lower semi-boundedness | `lem2_uniformly_semibounded_below`, `lem2_wkp_uniformly_semibounded_below` | `Preliminaries.lean` |
| Corollary 2 (L345–347): uniform lower bound on $\lambda_1(q)$ | `cor2_eigval_one_bounded_below` | `Preliminaries.lean` |
| Lemma 3 & `\eqref{eq:Val}` (L349–355): $C^1$ Fréchet derivative | `lem3_hasStrictFDerivAt_slEigval`, `lem3_contDiff_slEigval`, `lem3_unnormalized_deriv` | `Preliminaries.lean` |
| Remark 2 (L203–205): trivial case $\lambda = \lambda_k(q_0)$ | `remark1_trivial_case` | `Preliminaries.lean` |
| Remark 3 (L206–208): $C^{1, 1/2}([0, \pi])$ regularity | `remark2_wkp_two_holder_deriv`, `remark2_c1_half_regularity_slEigvec`, `remark2_c1_half_regularity_nonlinear` | `Preliminaries.lean` |
| Lemma 1 `(i)` & `(ii)` (L210–217): nodal nonexistence | `lem1_i`, `lem1_ii`, `lem1` | `NodalNonexistence.lean` |
| Theorem 1 `(1°)` (L187–188, Section 3): existence of minimizer | `thm1_part1` | `SpectralMinimization.lean` |
| Theorem 1 `(2°)`, `(3°)` & full Theorem 1 (L183–201) | `thm1_lagrange_of_min`, `thm1_part2_and_part3`, `thm1` | `MainResults.lean` |
| Corollary 1 `(1°)–(3°)` (L219–231): generalized Sturm nodal theorem | `cor1_part1`, `cor1_part2`, `cor1_part3`, `cor1` | `MainResults.lean` |
| Concrete Dirichlet & Neumann witnesses on `(0, π)` | `dirichlet_joint_nonvacuity_witness`, `neumann_weakSol_not_mem_w1p0` | `MainResults.lean` |

## Verification

Build and audit the full formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1809_00229'
lake exe axioms --module 'Papers.arxiv_1809_00229'
```

See `## Formalization Notes` for minor typographical notes and the separated-boundary domain discrepancy in `main.tex`.
