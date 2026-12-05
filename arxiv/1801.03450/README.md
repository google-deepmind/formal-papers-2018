# Formalization of Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v1`)

This directory contains a complete Lean 4 formalization of Mohammad Niksirat's paper *"A new generalization of Browder's degree"* (`arXiv:1801.03450v1`, `math.AP`, 2018), isolated inside `namespace Papers.arxiv_1801_03450`.

## Formalization Notes

The notes below record five discrepancies and clarified domain hypotheses identified while formalizing the compiled LaTeX source `main.tex` of Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v1`), together with their Lean 4 counterexamples and resolutions.

### 1. Remark 2.4 (`main.tex:202–207`): Value of the Index Without Condition `(H)`

- **Source statement**: In Remark 2.4 (`main.tex:202–207`, where the preamble declares `remark` on the shared theorem counter so this remark compiles as Remark 2.4 and the following proposition compiles as Proposition 2.5), the paper sets $X = Y \oplus \{u\}$, lets $J : X \to X^*$ be the duality map, defines $A : Y \to X^*$ by
  $$\langle A[x], y + t u \rangle = \langle J(x), y \rangle + t,$$
  and writes:
  > It is simply seen that the Browder degree of the map $A : Y \to Y^*$ equals $1$ but the index of the map $A : Y \to X^*$ is $0$ by Definition 2.3.
- **Note**: While $A[x] \ne 0$ in $X^*$ for every $x \in Y$ (since $\langle A[x], u \rangle = 1 \ne 0$, illustrating that Condition `(H)` cannot be omitted from the zero-existence property), the Galerkin approximations $A_n : \Omega_n \to \mathbb{R}^n$ have coordinates $(A_n(x))_k = \langle A[x], i(y_k) \rangle = \langle J(x), y_k \rangle$ independent of the $u$-component, so $\deg_B(A_n, \Omega_n, 0) = 1$ for every $n$ on any bounded open neighborhood $\Omega \subset Y$ of $0$, and therefore $\mathrm{ind}(A, \Omega) = 1 \ne 0$.
- **Lean counterexample**: In [DegreeProperties.lean](Papers/arxiv_1801_03450/DegreeProperties.lean), `sPlusDegree_eq_one_and_forall_ne_zero_without_conditionH` formalizes this exact construction for any real inner-product space $Y$ with a Galerkin filtration $F$ and any open bounded neighborhood $\Omega \subset Y$ of $0$, taking $X = Y \times \mathbb{R}$, $i(y) = (y, 0)$, and $\langle A(x), (y, t) \rangle = \langle x, y \rangle + t$, and proves:
  1. `sPlusDegree i F A Ω = 1` (via `sPlusDegree_hilbertDual_eq_one`);
  2. `A x ≠ 0` in `StrongDual ℝ (Y × ℝ)` for every `x : Y` (evaluating at `(0, 1)` gives `1 ≠ 0`);
  3. `¬ SatisfiesConditionHOn i A (closure Ω)` (at `0 ∈ closure Ω`, `A 0 (i y) = 0` for all `y : Y`, yet `A 0 ≠ 0`).

### 2. Section 4 (`main.tex:407–410`): Class `(S)_+` Admissibility of $A : Y \to X^*$ vs. $A : Y \to Y^*$

- **Source statement**: In Section 4 (`main.tex:407–410`), the paper notes that $A : Y \to Y$ is continuous and of class $(S)_+$, and writes:
  > In order to simplify calculations for the degree argument, we employ the constructed degree above and study the map $A : Y \to X$ where $X$ is the Hilbert space $X = \{ u \in L^2([0, 2\pi]), \dots \}$.
- **Note**: Because the Rellich–Kondrachov embedding $i : Y \hookrightarrow X$ (`doiEmbed`) is compact (`isCompactOperator_doiEmbed`) and $\dim Y = \infty$, any weakly convergent sequence $u_n \rightharpoonup u$ in $Y$ satisfies $i(u_n) \to i(u)$ strongly in $X$. Consequently, for every bounded map $A : Y \to X^*$, $\langle A[u_n], i(u_n - u) \rangle_X \to 0$ holds automatically even when $u_n \not\to u$ in $Y$, so $A : Y \to X^*$ cannot satisfy the $(S)_+$ condition of Section 2 on any open ball in $Y$.
- **Lean counterexample and resolution**: In [DoiOnsagerOperator.lean](Papers/arxiv_1801_03450/DoiOnsagerOperator.lean), `not_isAdmissibleMap_doiOpAsXDual_ball` verifies on the $Y$-unit sequence $u_n = (1 + 4(n+1)^2)^{-1/2} \phi_n$ that $u_n \rightharpoonup 0$ weakly in `DoiY` and $\langle A_0[u_n], i(u_n) \rangle_X = (1 + 4(n+1)^2)^{-1} \to 0$ while $\|u_n\|_Y = 1$, proving `¬ IsAdmissibleMap doiEmbed (doiOpAsXDual onsagerKernel 0) (Metric.ball (0 : DoiY) 2)`. On the other hand, the dualized map $A : Y \to Y^*$ (`doiOpAsYDual`) is genuinely admissible of class $(S)_+$ (`isAdmissibleMap_doiOpAsYDual`), and Lemma 4.3 (`sPlusDegree_doiOpAsYDual_eq_doiOpAsXDual`) proves directly along the cosine Galerkin filtration `doiGalerkinFiltration` that the finite-rank approximations $\tilde{A}_n$ of $A : Y \to Y^*$ and $A_n$ of $A : Y \to X^*$ satisfy $\tilde{A}_n = \mathrm{diag}(1 + 4(k+1)^2)\,A_n$ and therefore have identical stabilized Brouwer degrees. All degree arguments in Theorem 4.4 route cleanly through `doiOpAsYDual`.

### 3. Proposition 4.2 (`main.tex:418–435`): Integrability Domain Hypothesis for $e^{-u}$

- **Source statement**: Proposition 4.2 (`main.tex:418–420`) states:
  > Assume $u \in X$ and $A[u] = 0$, then $u \in Y$.
- **Note**: Membership $u \in X \subset L^2(0, 2\pi)$ alone does not guarantee $e^{-u} \in L^1(0, 2\pi)$, which is required for the normalization denominator $\int_0^{2\pi} e^{-u(\theta)}\,d\theta$ and the integral operator $\Gamma[u]$ in Eq. (4.2) to be well-defined.
- **Lean resolution**: In [DoiOnsagerOperator.lean](Papers/arxiv_1801_03450/DoiOnsagerOperator.lean), `mem_doiY_of_doiOp_eq_zero` makes this domain-of-definition condition explicit via the hypothesis `hint : Integrable (fun θ ↦ Real.exp (-u θ)) (volume.restrict (Ioo 0 (2 * Real.pi)))`, and then proves $u \in Y$ and $A[u] = 0$ in `DoiY`.

### 4. Lemma 4.6 (`main.tex:501–525`): Symmetric Parameter Guard $|\lambda| < \|\hat{K}\|_\infty^{-1}$

- **Source statement**: Lemma 4.6 (`main.tex:501–504`) states that if $\lambda < \|\hat{K}\|_\infty^{-1}$, then all solutions to $A[u] = 0$ are isolated.
- **Note**: The one-sided inequality $\lambda < \|\hat{K}\|_\infty^{-1}$ leaves negative $\lambda$ unbounded, whereas the proof (`main.tex:518–524`) applies Grüss's inequality (Lemma 4.5) to obtain $|v| \le |\lambda| \|\hat{K}\|_\infty \|v\|_\infty$, which requires $|\lambda| \|\hat{K}\|_\infty < 1$ (matching the positive physical regime $0 < \lambda < \lambda_0 := \|\hat{K}\|_\infty^{-1}$ of Theorem 4.4, `main.tex:488`).
- **Lean resolution**: `isolated_zeros_doiOpY` in [DoiOnsagerDerivative.lean](Papers/arxiv_1801_03450/DoiOnsagerDerivative.lean) and `unique_trivial_solution_doiOpY` in [DoiOnsagerBifurcation.lean](Papers/arxiv_1801_03450/DoiOnsagerBifurcation.lean) state the symmetric condition $|\lambda| < \|\hat{K}\|_\infty^{-1}$, which covers the entire physical regime $0 \le \lambda < \|\hat{K}\|_\infty^{-1}$.

### 5. Theorem 4.4 Proof (`main.tex:566`): Sign of the Characteristic Values $\lambda_n$

- **Source statement**: Theorem 4.4 (`main.tex:490`) states that solutions bifurcate from the trivial branch $u \equiv 0$ at $\lambda_n := -\frac{2}{k_n}$ for $n \ge 1$ (where $k_n < 0$, so $\lambda_n > 0$). Inside the proof (`main.tex:562–566`), after computing $A_0 := (a_{nm}(0)) = \mathrm{diag}\!\left(-\frac{k_n}{2}\right)$, line `main.tex:566` writes:
  > Therefore $\det(\mathrm{Id} - \lambda A_0)$ changes its signs at $\lambda_n = 2 k_n^{-1}$.
- **Note**: Because $A_0$ has diagonal entries $-k_n/2$, the diagonal entries of $\mathrm{Id} - \lambda A_0$ are
  $$1 - \lambda \left(-\frac{k_n}{2}\right) = 1 + \frac{\lambda k_n}{2},$$
  which vanish at $\lambda_n = -2 k_n^{-1} > 0$ (matching Theorem 4.4 at `main.tex:490`), whereas at $\lambda = 2 k_n^{-1} < 0$ one has $1 - (2 k_n^{-1})(-k_n/2) = 2 \ne 0$.
- **Lean resolution**: In [DoiOnsagerBifurcation.lean](Papers/arxiv_1801_03450/DoiOnsagerBifurcation.lean), `isCrandallRabinowitzAt_doiOpY` and `exists_bifurcation_branch_doiOpY` establish Crandall–Rabinowitz simple-eigenvalue bifurcation at the positive characteristic values $\lambda_n = -2 k_{n+1}^{-1}$ (indexed by `n : ℕ`), and `linear_stability_trivial_doiOpY` / `linear_instability_trivial_doiOpY` verify the sign change of the first eigenvalue $1 + \frac{\lambda k_1}{2}$ across $\lambda_1 = -2 k_1^{-1}$.

## Source & Attribution

- **Title**: A new generalization of Browder's degree
- **Author**: Mohammad Niksirat
- **Public Domain Dedication**: Dedicated to the public domain by the author under **CC0 1.0 Universal** (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Source**: <https://arxiv.org/abs/1801.03450> (`arXiv:1801.03450v1`, submitted 2018-01-10, `math.AP`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 4(b) of CC0 1.0 at <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1801_03450/*.lean` and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:1801.03450v1` into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

- Every formalizable definition, lemma, proposition, and theorem in the compiled LaTeX source `main.tex` (`arXiv:1801.03450v1`) is formalized with zero `sorry`s.
- All declarations are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Five verified discrepancies and domain-hypothesis clarifications (Remark 2.4, Section 4 `(S)_+` admissibility for $A : Y \to X^*$, Proposition 4.2 integrability of $e^{-u}$, Lemma 4.6 symmetric parameter bound $|\lambda| < \|\hat{K}\|_\infty^{-1}$, and the sign typo at `main.tex:566` inside the proof of Theorem 4.4) are documented with formal Lean counterexamples and resolutions in `## Formalization Notes`.

## Module Structure & Source Correspondence

| Source item (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 setup, Definition 2.1 (Eq. (2.1)), & Lemma 2.2 (`main.tex:118–192`) | [DegreeDefs.lean](Papers/arxiv_1801_03450/DegreeDefs.lean) | `GalerkinFiltration`, `finiteRankApprox`, `IsBoundedOn`, `VanishesOnSubspace`, `IsDemiContinuousOn`, `IsSPlusOn`, `SatisfiesConditionHOn`, `IsAdmissibleMap`, `exists_zero_of_finiteRank_zeros`, `exists_zero_frontier_of_finiteRank_zeros` |
| Definition 2.3 (Eq. (2.8), `main.tex:194–201`) & Proposition 2.5 (Eq. (2.9), `main.tex:209–281`) | [DegreeProperties.lean](Papers/arxiv_1801_03450/DegreeProperties.lean) | `galerkinDomain`, `galerkinMap`, `auxSuspension`, `brouwerDegree_auxSuspension_eq`, `brouwerDegree_galerkinMap_succ_eq`, `HasStableGalerkinDegree`, `sPlusDegree` |
| Remark 2.4 (`main.tex:202–207`) | [DegreeProperties.lean](Papers/arxiv_1801_03450/DegreeProperties.lean) | `sPlusDegree_eq_one_and_forall_ne_zero_without_conditionH` (see `## Formalization Notes`) |
| Definition 3.1 (`main.tex:289–313`) & Theorem 3.2 (`main.tex:315–384`) | [DegreeProperties.lean](Papers/arxiv_1801_03450/DegreeProperties.lean) | `IsAdmissibleHomotopy`, `exists_zero_of_sPlusDegree_ne_zero`, `sPlusDegree_union_of_disjoint`, `IsAdmissibleHomotopy.sPlusDegree_eq`, `sPlusDegree_hilbertDual_eq_one`, `sPlusDegree_eq_sum_sign_det_galerkin` |
| Theorem 1.1 (`main.tex:67–109`) & Lemma 4.5 (`main.tex:494–499`) | [GrussAndSphere.lean](Papers/arxiv_1801_03450/GrussAndSphere.lean) | `abs_integral_mul_sub_integral_le`, `abs_integral_mul_sub_integral_le_eLpNorm`, `S2`, `sphereH0`, `sphereOmega`, `sphereGamma`, `continuousOn_sphereGamma`, `isCompact_closure_image_sphereGamma` |
| Section 4 spaces $X = L^2(0, 2\pi)$ and $Y = W^{1,2}(0, 2\pi)$ (`main.tex:403–410, 476, 539`) | [DoiOnsagerSpace.lean](Papers/arxiv_1801_03450/DoiOnsagerSpace.lean) | `DoiX`, `DoiY`, `doiEmbed`, `doiRep`, `doiBasisX`, `doiBasisY`, `dense_span_doiBasisX`, `dense_span_doiBasisY`, `doiGalerkinFiltration`, `isCompactOperator_doiEmbed` |
| Section 4 interaction kernel $\hat{K}$ and operator $\Gamma$ (`main.tex:387–403`) | [DoiOnsagerKernel.lean](Papers/arxiv_1801_03450/DoiOnsagerKernel.lean) | `DoiKernel`, `onsagerCoeff`, `onsagerSeries_eq_abs_sin_sub`, `onsagerKernel`, `doiDenom`, `doiGammaY`, `norm_doiGammaY_le` |
| Section 4 `(S)_+` analysis (`main.tex:407–410`), Theorem 4.1 (`[Niksirat14]`), Proposition 4.2, & Lemma 4.3 (`main.tex:412–481`) | [DoiOnsagerOperator.lean](Papers/arxiv_1801_03450/DoiOnsagerOperator.lean) | `continuous_doiGammaY`, `isCompact_closure_image_doiGammaY`, `doiOpY`, `doiOpAsYDual`, `doiOpAsXDual`, `mem_doiY_of_doiOp_eq_zero`, `isAdmissibleMap_doiOpAsYDual`, `not_isAdmissibleMap_doiOpAsXDual_ball`, `sPlusDegree_doiOpAsYDual_eq_doiOpAsXDual` |
| Eq. (4.9) & Lemma 4.6 (`main.tex:501–525`) | [DoiOnsagerDerivative.lean](Papers/arxiv_1801_03450/DoiOnsagerDerivative.lean) | `contDiff_doiGammaY`, `doiGammaFDeriv`, `hasFDerivAt_doiGammaY`, `isCompactOperator_doiGammaFDeriv`, `doiGibbsMeasure`, `ker_sub_smul_doiGammaFDeriv_eq_bot`, `isolated_zeros_doiOpY` |
| Section 4 Jacobian matrix $a_{nm}(u)$ (`main.tex:538–565`) | [DoiOnsagerJacobian.lean](Papers/arxiv_1801_03450/DoiOnsagerJacobian.lean) | `doiJacobianEntry`, `doiJacobianEntry_eq`, `abs_doiJacobianEntry_le`, `doiJacobianEntry_zero`, `doiGammaFDeriv_zero_doiBasisY`, `inner_doiGammaFDeriv_zero_symm`, `doiGammaY_zero` |
| Theorem 4.4 (`main.tex:485–491, 527–581`) | [DoiOnsagerBifurcation.lean](Papers/arxiv_1801_03450/DoiOnsagerBifurcation.lean) | `sPlusDegree_doiOpAsYDual_ball_eq_one`, `unique_trivial_solution_doiOpY`, `isCrandallRabinowitzAt_doiOpY`, `exists_bifurcation_branch_doiOpY`, `linear_stability_trivial_doiOpY`, `linear_instability_trivial_doiOpY` |
