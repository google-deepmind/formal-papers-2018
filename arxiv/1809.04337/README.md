# Adaptive Newton-Type Schemes Based on Projections (`arXiv:1809.04337v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mario Amrein's paper *Adaptive Newton-Type Schemes Based on Projections* (`arXiv:1809.04337v2`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Newton-Type Schemes Based on Projections*
- **Author(s)**: Mario Amrein
- **Copyright**: Copyright © 2018 Mario Amrein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.04337 (`arXiv:1809.04337v2`); arXiv math.NA (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, analytical derivations, adaptive step-size control algorithms, local convergence results, and benchmark systems in `arXiv:1809.04337v2` in real normed and inner product spaces (with finite-dimensional specializations to `EuclideanSpace ℝ (Fin 2)` and `ℂ`):

- **Continuous & Preconditioned Newton Dynamics (Sections 1–2)**: Preconditioned vector fields $\mathsf{F}(x) = \mathsf{A}(x) f(x)$, continuous Newton flow $\dot{x}(t) = -\mathsf{J}_f(x(t))^{-1} f(x(t))$, forward Euler discretization $x_{n+1} = x_n + t_n \mathsf{F}(x_n)$, asymptotic root characterization for convergent continuous and discrete trajectories, exact closed-form solution for the linear field $x \mapsto x_\infty - x$, Fréchet derivative $\mathsf{D}\mathsf{F}(x_\infty) = \mathsf{A}(x_\infty)\mathsf{J}_f(x_\infty) = -\mathsf{Id}$ at a regular root with quadratic Taylor remainder, exponential residual decay $f(x(t)) = e^{-t} f(x_0)$, and second-order Taylor initial step-size selection $t_{\mathrm{init}} = \min\bigl(1, \sqrt{2\tau / \|\mathsf{F}(x_0)\|}\bigr)$.
- **Projection-Based Error Analysis & Algorithm 1 (Section 3)**: Orthogonal projection $\mathrm{proj}_v(\mathsf{F}(x_0))$ onto $v = \mathsf{F}(x_0) + \mathsf{F}(x_1)$, the error indicator $\gamma(x_0, x_1) = \|v/2 - \mathrm{proj}_v(\mathsf{F}(x_0))\|$, quantitative cubic local truncation bound $\|x(t) - \tilde{x}_1\| \le t\,\gamma(x_0, x_1) + O(t^3)$, finite termination and acceptance guarantees for the inner step-size reduction loop of Algorithm 1, outer iteration invariants, and preservation of local quadratic convergence near a simple root.
- **Section 4 Benchmark Systems (Examples 4.1–4.3)**:
  1. $f(z) = z^3 - 1$ on $\mathbb{C} \simeq \mathbb{R}^2$: exact three cube roots of unity, Jacobian determinant $9(x^2 + y^2)^2$, singularity exclusively at $(0, 0)$, and regularity at all roots.
  2. $f(x, y) = (\exp(x^2 + y^2) - 3,\, x + y - \sin(3(x + y)))$ on $[-1.5, 1.5]^2$: exact singular locus $y = x$ and $y = -x \pm \frac{1}{3}\arccos(1/3) + \frac{2}{3}\pi k$, and exact count of six regular zeros in $[-1.5, 1.5]^2$.
  3. $f(x, y) = (-x^2 + y + 3,\, -xy - x + 4)$ on $[-10, 10]^2$: unique zero $(2, 1)$, singular parabola $y = -2x^2 - 1$, and local Hurwitz attractiveness ($\det \mathsf{J}_f(2, 1) = 10 > 0$, $\mathrm{tr}\,\mathsf{J}_f(2, 1) = -6 < 0$).

Empirical grid-sampling percentages and plots in Figures 1–11 and Tables 1–2 are numerical simulation outputs rather than formal mathematical claims and are outside the theorem scope.

## Module Map

- `Papers/arxiv_1809_04337/Defs.lean`: Core definitions for preconditioned and continuous Newton vector fields, forward Euler steps, ODE solution predicates, orthogonal vector projection, adaptive projection updates, error indicators, and 2D Euclidean bridges.
- `Papers/arxiv_1809_04337/ContinuousNewton.lean`: Root equivalence, continuous and discrete asymptotic root limits, purely linear model, Jacobian linearization at a regular root, exponential residual decay, and initial step-size derivation.
- `Papers/arxiv_1809_04337/AdaptiveErrorAnalysis.lean`: Affine-field projection identities, second-order Taylor error bounds, Algorithm 1 backtracking termination and outer state machine, and local quadratic convergence near a simple root.
- `Papers/arxiv_1809_04337/NumericalExamples.lean`: Formal analysis of the three nonlinear systems in Section 4 (Examples 4.1, 4.2, and 4.3).

## Formalization Notes

The following formalization choices make implicit hypotheses explicit and clarify minor algebraic or notational details in `arXiv:1809.04337v2` (`Adaptive-Newton.tex`):

1. **Forward Euler asymptotic root limit (Section 1, Eq. (2), `Adaptive-Newton.tex` lines 69–73)**: The source text allows step sizes $t_n \in (0, 1]$ and remarks that convergent iterates satisfy $\mathsf{F}(x_n) \approx 0$ for large $n$. Because a sequence with summable step sizes (such as $t_n = 2^{-(n+1)}$) can converge without driving $\mathsf{F}(x_n)$ to $0$, `tendsto_eulerIter_eq_zero` and `tendsto_eulerIter_precondField_apply_eq_zero` include an explicit uniform positive lower bound $0 < t_{\min} \le t_n$ (matching Algorithm 1's lower step-size threshold $t_{\mathrm{lower}} > 0$).
2. **Trapezoidal remainder coefficient in the local truncation expansion (Section 3, Eq. (14), `Adaptive-Newton.tex` lines 271 and 292–293)**: Substituting Eq. (13) into Eq. (12) yields $x(t) - x_1 = \frac{t}{2}(\mathsf{F}(x_1) - \mathsf{F}(x_0)) - \frac{t}{2}\mathcal{R}_{\mathsf{F}}(t\mathsf{F}(x_0)) + \mathcal{R}_x(t)$ rather than $+t\,\mathcal{R}_{\mathsf{F}}(t\mathsf{F}(x_0))$. The formalization uses this exact algebraic sign and factor $-\frac{t}{2}$ in `norm_trapezoidal_quad_err_le` and `norm_sub_adaptiveProjStep_cubic_bound`, giving the quantitative cubic constant $M_3 / 6 + L_2 \|\mathsf{F}(x_0)\|^2 / 4$ in Eq. (15).
3. **Inner step-size reduction and zero-indicator prediction (Section 3.1, Algorithm 1 & Remarks 3.2–3.3, `Adaptive-Newton.tex` lines 359, 374, 417–419, and 435)**:
   - Remark 3.2 specifies $0 < \mathsf{R}(t) < t$ for the step-size reduction map; to ensure finite termination below $t_{\mathrm{lower}} > 0$ (and finite acceptance for continuous $\mathsf{F}$), `exists_inner_termination` and `innerBacktrack_accepts_of_continuousAt` assume a uniform contraction factor $0 < \mathsf{R}(t) \le \rho t$ with $\rho \in (0, 1)$, which is satisfied by the halving map $\mathsf{R}(t) = t/2$ used throughout Section 4 (line 435).
   - In Algorithm 1, Step 25 (`predictedStepSize`), when $\gamma(x_0, x_1) = 0$ the formalization explicitly sets the predicted step size to $1$, aligning with Remark 3.3's convention of selecting $t = 1$ whenever possible near a root.
4. **Minor notational and typographical clarifications**:
   - In Section 1 prose (`Adaptive-Newton.tex` lines 77 and 83), $\mathsf{A}(x) := \mathsf{J}_f(x)^{-1}$ and $\mathsf{F}(x) := \mathsf{J}_f(x)^{-1} f(x)$ omit the leading minus sign that is consistently present in Eqs. (3), (5), and (7); the formalization uses the signed continuous Newton field $\mathsf{F}(x) = -\mathsf{J}_f(x)^{-1} f(x)$ throughout.
   - In Section 3 (`Adaptive-Newton.tex` line 216), the shorthand $\mathrm{proj}_{\mathsf{L}(x)} = \mathrm{Id}$ when $\mathsf{F}(x) = \mathsf{L}(x)$ is formalized as the pointwise vector identity $\mathrm{proj}_{\mathsf{L}(x)}(\mathsf{L}(x)) = \mathsf{L}(x)$ for $x \ne x_\infty$ (`orthoProjVec_sub_self_of_ne`).
   - In Section 4, Example 4.1 (`Adaptive-Newton.tex` line 449), the prose mentions $(0, 1) \in Z_f$ where the root listed in the display above (line 446) is $(1, 0)$; `ex1Fun_eq_zero_iff` characterizes the exact roots $(1, 0)$ and $(-1/2, \pm\sqrt{3}/2)$.
   - In Section 4, Example 4.2 (`Adaptive-Newton.tex` line 487), the two $\pm$ signs in the singular-line family $\{y = -x \pm \frac{1}{3}\arccos(1/3) \pm \frac{2}{3}\pi k,\, k \in \mathbb{N}_{\ge 0}\}$ are parameterized cleanly over $k \in \mathbb{Z}$ in `det_ex2JacMatrix_eq_zero_iff`.
   - In Section 4 (`Adaptive-Newton.tex` line 615), the discussion of Figure 11 refers to Example 4.2 while using the initial point $(0.08, 0.55)$ and root $(-1/2, \sqrt{3}/2)$ of Example 4.1 (as stated on line 617); this affects only the simulation commentary and not the formal theorems.
