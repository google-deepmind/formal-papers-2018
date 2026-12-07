# Construction of Quasi-Potentials for Stochastic Dynamical Systems: An Optimization Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. D. Brackston, A. Wynn, and M. P. H. Stumpf, *"Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach"*, *Phys. Rev. E*
**98**, 022136 (2018), `arXiv:1805.07273v1`.

All formalized theorems are proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The following clarifications and minor statement adjustments were recorded while formalizing the
preprint source `LandscapeFormation.tex` (`arXiv:1805.07273v1`, submitted 2018-05-18):

### 1. Orthogonal Quasi-Potential Equality Requires Reverse-Time MAP Convergence (Section II.A)

* **Source location**: `LandscapeFormation.tex` (`arXiv:1805.07273v1`), Section II.A (Footnote 1
  and text immediately following Eq. (8)) and Section V.C (Eq. (35)).
* **Note**: The text states that when the decomposition $f = -\nabla U + f_U$ is orthogonal,
  the lower bound $Q_a(x) \geq \frac{4}{\sigma^2}(U(x) - U(a))$ of Eq. (8) becomes an equality.
  In general, orthogonality alone does not exclude degenerate orthogonal potentials (such as
  $U \equiv 0$, even when $x$ lies in the deterministic basin of attraction of $a$) or points $x$
  outside the basin of attraction of $a$. Equality holds once $a$ is a fixed point ($f(a) = 0$)
  and the reverse-time predicted minimum-action trajectory $\dot{\psi} = -(\nabla U(\psi) +
  f_U(\psi))$ starting at $\psi(0) = x$ converges to $a$ as $t \to \infty$.
* **Sharpness witnesses and formalization**:
  `Papers.arxiv_1805_07273.quasiPotential_eq_of_isOrthogonal_of_tendsto` in
  [`Decomposition.lean`](Papers/arxiv_1805_07273/Decomposition.lean) proves the exact equality under these explicit
  fixed-point and convergence hypotheses. Two sharpness witnesses confirm that neither condition
  can be dropped:
  `Papers.arxiv_1805_07273.quasiPotential_strict_lt_witness_zero_potential` exhibits $f(x) = -x$
  and $U \equiv 0$ on $\mathbb{R}$, where $U$ is globally orthogonal yet $Q_0(1) > 0$; and
  `Papers.arxiv_1805_07273.quasiPotential_strict_lt_witness_bistable` exhibits the bistable
  gradient system $f(x) = x - x^3$, $U(x) = \frac{1}{4}x^4 - \frac{1}{2}x^2 + \frac{1}{4}$ with
  $Q_{-1}(1) \geq \frac{1}{\sigma^2} > 0 = \frac{4}{\sigma^2}(U(1) - U(-1))$.

### 2. Monomial Count for `n = 4`, `d = 4` (Section III.C)

* **Source location**: `LandscapeFormation.tex` (`arXiv:1805.07273v1`), Section III.C.
* **Note**: After stating the general binomial formula $m = \binom{n+d}{d}$ for monomials
  of total degree at most $d$ in $n$ variables, the text reports $40$ monomials for $d = 4$ and
  $n = 4$; the actual count is $\binom{4+4}{4} = \binom{8}{4} = 70$.
* **Lean witness and repair**:
  `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_four_four` in
  [`MonomialBasis.lean`](Papers/arxiv_1805_07273/MonomialBasis.lean) verifies `(4 + 4).choose 4 = 70` (with `70 ≠ 40`)
  and `Fintype.card (BoundedDegreeIndex (Fin 4) 4) = 70`.

### 3. Sign Reversal in Iterative Improvement Monotonicity (Section III.D)

* **Source location**: `LandscapeFormation.tex` (`arXiv:1805.07273v1`), Section III.D (discussion
  following Eq. (22)).
* **Note**: For feasible $(U_2, \alpha)$ with $0 < \alpha < 1$, the text states
  $\nabla U_2 \cdot f_{U_2} \leq \nabla U_1 \cdot f_{U_1}$. Because both inner products are
  nonpositive under sub-orthogonality, Appendix B, Lemma 2 instead yields
  $\alpha (\nabla U_1 \cdot f_{U_1}) \leq \nabla U_2 \cdot f_{U_2} \leq 0$, so
  $\nabla U_2 \cdot f_{U_2}$ increases toward $0$ (shrinking in magnitude:
  $|\nabla U_2 \cdot f_{U_2}| \leq \alpha |\nabla U_1 \cdot f_{U_1}|$).
* **Counterexample and formalization**:
  `Papers.arxiv_1805_07273.iterImprove_paper_sign_counterexample` in
  [`IterativeImprovement.lean`](Papers/arxiv_1805_07273/IterativeImprovement.lean) exhibits $f(x) = -x$,
  $U_1(x) = \frac{3}{8}x^2$, $U_2(x) = \frac{1}{2}x^2$, and $\alpha = \frac{1}{2}$, where all
  optimization constraints (including quadratic lower-bound positivity on $U_1$ and $U_2$ and
  sub-orthogonality) hold yet $\nabla U_1(1) \cdot f_{U_1}(1) = -3/16 < 0 = \nabla U_2(1) \cdot f_{U_2}(1)$.
  The repaired monotonicity and magnitude-reduction statement is proved in
  `Papers.arxiv_1805_07273.iterImprove_abs_curl_le`.

### 4. Purely Imaginary Eigenvalues of $A_c$ Require Positive-Definite $-A_g$ (Section IV.A)

* **Source location**: `LandscapeFormation.tex` (`arXiv:1805.07273v1`), Section IV.A (discussion
  following Eq. (25)).
* **Note**: The text states that whenever $A = A_g + A_c$ is an orthogonal decomposition
  with $A_g$ symmetric and $A_g A_c$ antisymmetric, $A_c$ has purely imaginary eigenvalues. If
  $A_g$ is merely negative semidefinite (singular), $A_c$ can have nonzero real eigenvalues.
* **Counterexample and formalization**:
  `Papers.arxiv_1805_07273.linear_ac_eigenval_singular_ag_counterexample` in
  [`LinearSystems.lean`](Papers/arxiv_1805_07273/LinearSystems.lean) constructs the $2 \times 2$ Hurwitz-stable
  orthogonal decomposition $A = -I_2$, $A_g = \mathrm{diag}(-1, 0)$, $A_c = \mathrm{diag}(0, -1)$,
  for which $A_c$ has real eigenvalue $-1$. Under the standing hypothesis $(-A_g).\mathrm{PosDef}$,
  purely imaginary eigenvalues ($\mathrm{Re}(\lambda) = 0$) are proved in
  `Papers.arxiv_1805_07273.eigval_re_eq_zero_of_isOrthogonal_posDef`.

### 5. Sign of $A_g$ and Typographical Variable $x$ in Normal Simplification (Section IV.A, Eqs. (26)–(27))

* **Source location**: `LandscapeFormation.tex` (`arXiv:1805.07273v1`), Section IV.A,
  Eqs. (26)–(27).
* **Note**: With the paper's sign convention $U(x) = -\frac{1}{2} x^\top A_g x$ and
  $f(x) = A x = -\nabla U(x) + A_c x = A_g x + A_c x$, the controllability Gramian
  $W = \int_0^\infty e^{At} e^{A^\top t}\,\mathrm{d}t \succ 0$ solving $AW + WA^\top = -I$
  gives $P_+ = \frac{1}{2} W^{-1} \succ 0$ and $A_g = -P_+ = -\frac{1}{2} W^{-1}$, rather than
  $A_g = +\frac{1}{2} W^{-1}$ printed in Eq. (26). In addition, Eq. (27) writes
  $A_g = \frac{1}{2}(A + A^*) x$ with a stray trailing vector $x$.
* **Counterexample and formalization**:
  `Papers.arxiv_1805_07273.gramianRiccatiSol_sign_counterexample` in
  [`RiccatiOptimality.lean`](Papers/arxiv_1805_07273/RiccatiOptimality.lean) evaluates $n = 1$, $A = -1$ ($W = 1/2$),
  showing that $A_g = +\frac{1}{2} W^{-1} = 1$ yields $U(1) = -1/2 < 0$ and positive curl inner
  product. The positive-definite solution `Papers.arxiv_1805_07273.gramianRiccatiSol`
  ($P_+ = \frac{1}{2} W^{-1}$) and its normal-matrix simplification
  $P_+ = -\frac{1}{2}(A + A^\top)$ (i.e., $A_g = \frac{1}{2}(A + A^\top)$ without $x$) are proved
  in `Papers.arxiv_1805_07273.gramianRiccatiSol_riccati_eq` and
  `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_normal`.

### 6. Additive Constant Ambiguity when $\alpha = 0$ (Appendix B, Remark 2(iii))

* **Source location**: `LandscapeFormation.tex` (`arXiv:1805.07273v1`), Appendix B,
  Remark 2(iii).
* **Note**: The constraints of Eq. (B1) at $\alpha = 0$ force
  $\lVert \nabla U - \nabla V \rVert^2 \leq 0$, which gives $\nabla V = \nabla U$ and
  $\nabla U \cdot f_U = 0$, hence $V = U + c$ for a real constant $c$ (for differentiable $U, V$),
  rather than $V = U$ verbatim without an extra normalization such as $V(0) = U(0)$.
* **Counterexample and formalization**:
  `Papers.arxiv_1805_07273.iterImprove_zero_alpha_shift_counterexample` in
  [`IterativeImprovement.lean`](Papers/arxiv_1805_07273/IterativeImprovement.lean) exhibits $f(x) = -x$,
  $U(x) = \frac{1}{2}x^2$, and $V(x) = \frac{1}{2}x^2 + 1$, satisfying all constraints of
  Eq. (B1) at $\alpha = 0$ (including quadratic lower-bound positivity) with $V \neq U$.
  The repaired uniqueness up to a constant shift (and $V = U$ under $V(0) = U(0)$) is proved in
  `Papers.arxiv_1805_07273.iterImprove_zero_alpha_eq`.

## Source & Attribution

* **Title**: Construction of quasi-potentials for stochastic dynamical systems: an optimization
  approach
* **Author(s)**: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf
* **Copyright**: Copyright © 2018 Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf (the
  authors), retained under the Creative Commons license below
* **Source**: <https://arxiv.org/abs/1805.07273v1> (`arXiv:1805.07273v1`, submitted 2018-05-18;
  published in *Phys. Rev. E* 98, 022136 (2018), DOI `10.1103/PhysRevE.98.022136`,
  <https://doi.org/10.1103/PhysRevE.98.022136>)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or conditions of
  any kind, as set out in Section 5 of the CC BY 4.0 license
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (all `.lean` modules under
  `Papers/arxiv_1805_07273/`, together with `README.md`) is an AI-generated adaptation translating
  the mathematical definitions, lemmas, theorems, and proofs from `LandscapeFormation.tex`
  (`arXiv:1805.07273v1`) into Lean 4, with six statement clarifications and minor adjustments
  documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

* **Formalized**:
  * **Section II** (Sections II.A–II.B, Eqs. (2)–(10), Footnote 1) and **Section V.C** (Eq. (35)):
    sub-orthogonal vector-field decomposition `f = -∇ U + f_U`, Lyapunov sufficiency, trajectory
    monotonicity, Freidlin–Wentzell action `S(φ)` and quasi-potential `Q_a(x)` lower bound and
    orthogonal equality along reverse-time predicted MAP flows, plus sharpness counterexamples
    ([`Decomposition.lean`](Papers/arxiv_1805_07273/Decomposition.lean)).
  * **Sections III.A–III.B** (Eqs. (11)–(15), Footnote 2):
    bounded-degree Sum-of-Squares Lyapunov feasibility and Schur-complement matrix inequality
    `M_U(x) ⪰ 0`, together with `IsOrthProgramFeasible` Lyapunov and quasi-potential bounds
    ([`OptimizationMethod.lean`](Papers/arxiv_1805_07273/OptimizationMethod.lean)).
  * **Section III.C** (Sections III.C.1–III.C.2, Eqs. (16)–(21)): polynomial degree upper bound
    `deg U ≤ deg f + 1`, full monomial basis counts (`35` and `70`), 3D minimal-basis feasibility
    witnesses, and 1D lower-bound pressure/feasibility analysis (`q = 2, 6, 4`)
    ([`MonomialBasis.lean`](Papers/arxiv_1805_07273/MonomialBasis.lean)).
  * **Section III.D** (Eq. (22)) and **Appendix B** (Lemma 2, Eq. (B1), Remark 2(i)–(iii)):
    iterative refinement feasibility, Schur-complement equivalence, curl bounds, magnitude
    reduction, and `α = 0` uniqueness up to constant shift
    ([`IterativeImprovement.lean`](Papers/arxiv_1805_07273/IterativeImprovement.lean)).
  * **Section IV.A (parts 1–2)** (Eqs. (23)–(25)): linear drift and quadratic potential
    decomposition, Riccati and antisymmetric orthogonality characterizations, and eigenvalue
    properties of `A_g` and `A_c` ([`LinearSystems.lean`](Papers/arxiv_1805_07273/LinearSystems.lean)).
  * **Section III.C.3 (Footnote 3)**, **Section IV.A (part 3)** (Eqs. (26)–(27)), and
    **Appendix A** (Lemma 1, Eq. (A1); Remark 1, Eq. (A4)):
    controllability-Gramian Riccati solution `P₊ = (1/2) W⁻¹`, normal-matrix simplification and
    sparsity preservation, uniqueness, trace-maximization optimality, and diagonal-bound trace
    estimate ([`RiccatiOptimality.lean`](Papers/arxiv_1805_07273/RiccatiOptimality.lean)).
  * **Section IV.B** (Eqs. (28)–(30)): Hurwitz stability, negative eigenvalues of `A_g`,
    exact rational orthogonal solution, and off-diagonal fill-in of the 3D linear system
    ([`Linear3DExample.lean`](Papers/arxiv_1805_07273/Linear3DExample.lean)).
  * **Sections V.A–V.B** (Eqs. (31)–(34), Footnote 4, Table I ansatz): global
    orthogonality and quasi-potential lower bound for the 2D multistable quartic system, plus the
    exact gradient vs. non-gradient characterization `γ = μ` and four-term ansatz of the
    Maier–Stein model ([`NonlinearExamples.lean`](Papers/arxiv_1805_07273/NonlinearExamples.lean)).
* **Outside formal scope**: numerical SDP/SOS solver executions, Section IV.C empirical runtime
  scaling benchmarks, Table I numerical solver coefficient outputs, Section V.C discretized
  numerical MAP computations, and the four figure PDFs omitted from the source archive.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Section V.C | [`Decomposition.lean`](Papers/arxiv_1805_07273/Decomposition.lean) | `Papers.arxiv_1805_07273.curlComponent`, `Papers.arxiv_1805_07273.IsSubOrthogonal`, `Papers.arxiv_1805_07273.IsOrthogonal`, `Papers.arxiv_1805_07273.IsLyapunovPotential`, `Papers.arxiv_1805_07273.fwAction`, `Papers.arxiv_1805_07273.quasiPotential`, `Papers.arxiv_1805_07273.le_quasiPotential_of_isSubOrthogonal`, `Papers.arxiv_1805_07273.fwAction_reversed_predMAP`, `Papers.arxiv_1805_07273.quasiPotential_eq_of_isOrthogonal_of_tendsto` |
| Sections III.A–III.B | [`OptimizationMethod.lean`](Papers/arxiv_1805_07273/OptimizationMethod.lean) | `Papers.arxiv_1805_07273.polyGrad`, `Papers.arxiv_1805_07273.IsSOSLyapunovFeasible`, `Papers.arxiv_1805_07273.IsSOSLyapunovFeasible.isLyapunovPotential`, `Papers.arxiv_1805_07273.orthMatrix`, `Papers.arxiv_1805_07273.orthMatrix_posSemidef_iff`, `Papers.arxiv_1805_07273.IsOrthProgramFeasible`, `Papers.arxiv_1805_07273.IsOrthProgramFeasible.le_quasiPotential` |
| Section III.C | [`MonomialBasis.lean`](Papers/arxiv_1805_07273/MonomialBasis.lean) | `Papers.arxiv_1805_07273.totalDegree_le_max_drift_degree_add_one`, `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_three_four`, `Papers.arxiv_1805_07273.card_boundedDegreeIndex_fin_four_four`, `Papers.arxiv_1805_07273.minimalBasis3DDrift`, `Papers.arxiv_1805_07273.isSOSLyapunovFeasible_minimalBasis3DDrift`, `Papers.arxiv_1805_07273.isOrthProgramFeasible_minimalBasis3DDrift`, `Papers.arxiv_1805_07273.sufficient_pressure_failure_q2`, `Papers.arxiv_1805_07273.infeasible_q6`, `Papers.arxiv_1805_07273.valid_bound_q4` |
| Section III.D, Appendix B | [`IterativeImprovement.lean`](Papers/arxiv_1805_07273/IterativeImprovement.lean) | `Papers.arxiv_1805_07273.IsIterImproveFeasible`, `Papers.arxiv_1805_07273.isIterImproveFeasible_iff_orthMatrix`, `Papers.arxiv_1805_07273.iterImprove_curl_bound`, `Papers.arxiv_1805_07273.iterImprove_self_feasible`, `Papers.arxiv_1805_07273.iterImprove_abs_curl_le`, `Papers.arxiv_1805_07273.iterImprove_paper_sign_counterexample`, `Papers.arxiv_1805_07273.iterImprove_zero_alpha_eq`, `Papers.arxiv_1805_07273.iterImprove_zero_alpha_shift_counterexample` |
| Section IV.A (parts 1–2) | [`LinearSystems.lean`](Papers/arxiv_1805_07273/LinearSystems.lean) | `Papers.arxiv_1805_07273.linearDrift`, `Papers.arxiv_1805_07273.quadPotential`, `Papers.arxiv_1805_07273.isSubOrthogonal_linear_quadPotential_iff`, `Papers.arxiv_1805_07273.isOrthogonal_linear_quadPotential_iff`, `Papers.arxiv_1805_07273.isOrthogonal_linear_quadPotential_iff_antisymm`, `Papers.arxiv_1805_07273.isHermitian_real_eigval_re`, `Papers.arxiv_1805_07273.eigval_re_eq_zero_of_isOrthogonal_posDef`, `Papers.arxiv_1805_07273.linear_ac_eigenval_singular_ag_counterexample` |
| Section III.C.3 (Fn. 3), Section IV.A (part 3), Appendix A | [`RiccatiOptimality.lean`](Papers/arxiv_1805_07273/RiccatiOptimality.lean) | `Papers.arxiv_1805_07273.gramianRiccatiSol`, `Papers.arxiv_1805_07273.gramianRiccatiSol_riccati_eq`, `Papers.arxiv_1805_07273.gramianRiccatiSol_sign_counterexample`, `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_normal`, `Papers.arxiv_1805_07273.gramianRiccatiSol_eq_of_isOrthogonal_posDef`, `Papers.arxiv_1805_07273.IsRiccatiOptFeasible`, `Papers.arxiv_1805_07273.gramianRiccatiSol_sub_posSemidef`, `Papers.arxiv_1805_07273.riccatiOpt_eq_gramianRiccatiSol`, `Papers.arxiv_1805_07273.riccatiRealOpt_trace_bound` |
| Section IV.B | [`Linear3DExample.lean`](Papers/arxiv_1805_07273/Linear3DExample.lean) | `Papers.arxiv_1805_07273.example3DA`, `Papers.arxiv_1805_07273.example3DAg`, `Papers.arxiv_1805_07273.example3DAc`, `Papers.arxiv_1805_07273.isHurwitzStable_example3DA`, `Papers.arxiv_1805_07273.neg_example3DAg_posDef`, `Papers.arxiv_1805_07273.example3DAg_eigval_neg`, `Papers.arxiv_1805_07273.exists_orthogonal_example3DA`, `Papers.arxiv_1805_07273.example3DA_orthogonal_posDef_entry_ne_zero` |
| Sections V.A–V.B | [`NonlinearExamples.lean`](Papers/arxiv_1805_07273/NonlinearExamples.lean) | `Papers.arxiv_1805_07273.quarticDrift`, `Papers.arxiv_1805_07273.quarticPotential`, `Papers.arxiv_1805_07273.isOrthogonal_quarticDrift`, `Papers.arxiv_1805_07273.maierSteinDrift`, `Papers.arxiv_1805_07273.maierSteinPotential`, `Papers.arxiv_1805_07273.maierSteinAnsatz`, `Papers.arxiv_1805_07273.maierSteinDrift_eq_neg_gradient_iff`, `Papers.arxiv_1805_07273.not_exists_potential_maierStein_of_ne` |
