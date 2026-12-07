# Operational Methods in the Study of Sobolev-Jacobi Polynomials (`arXiv:1810.09793v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicolas Behr, Giuseppe Dattoli, Gérard H. E. Duchamp, Silvia Licciardi, and Karol A. Penson, *"Operational Methods in the Study of Sobolev-Jacobi Polynomials"*, `arXiv:1810.09793v2` (*Mathematics*, vol. 7, no. 2, p. 124, Jan. 2019).

## Source & Attribution

- **Title**: *Operational Methods in the Study of Sobolev-Jacobi Polynomials*
- **Author(s)**: Nicolas Behr, Giuseppe Dattoli, Gérard H. E. Duchamp, Silvia Licciardi, Karol A. Penson
- **Copyright**: Copyright © 2019 by the authors
- **Source**: https://arxiv.org/abs/1810.09793 (`arXiv:1810.09793v2`); DOI: https://doi.org/10.3390/math7020124; *Mathematics*, vol. 7, no. 2, p. 124, Jan. 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes 100% of the mathematical definitions, lemmas, propositions, theorems, corollaries, examples, Tables A1 and A2, and Appendices A–D of `arXiv:1810.09793v2` in `namespace Papers.arxiv_1810_09793`. Eight statement discrepancies and domain or index clarifications identified during formalization are documented with verified Lean witnesses and repaired statements in [Formalization Notes](#formalization-notes).
- **Domain and analytic precision notes**:
  - In Section 2 (Equation (12)), $\hat{\mathbb{I}}(v^\beta) = 1/\Gamma(\beta)$ assumes $\beta \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ (Equation (10)); at $\beta = 0$, $v^0 = 1$ has empty support and evaluates to $1 \neq 0 = 1/\Gamma(0)$ (`umbralEval_vVar_zero_ne_inv_Gamma_zero`).
  - In Section 5.6 (Equation (103)) and Appendix D (Equation (A15)), convergence of the planar Gaussian integrals requires $\|y\| < 1$ (`planar_gaussian_hermiteConnGen_integral`) and $\|\rho\| < 1$ (`planar_gaussian_exp_integral`).
  - Non-singular kernel completions in Equation (46), Lemma 2, Proposition 3 (Equation (61)), Proposition 4, Theorem 1, and the $T = 0$ case of Theorem 2 (Equation (93)) are proved uniformly; in `HermiteAndLacunary.lean`, out-of-support terms $2\beta > Ks$ of `hermiteLacunaryEvenTerm` and `hermiteLacunaryOddTerm` vanish identically via `hermiteMatchingCoeff (K * s) β = 0`, matching the explicit $2\beta \le Ks$ guard in `LacunarySJ.lean`.
  - Minor typographical slips in non-binding intermediate displays (such as $G_{\mathbb{C}}(\mathcal{X})$ in Definition 1, $k$ vs $K$ in Section 5.4, the right-hand side of Equation (A3) in Appendix B, $d^w$ and $|W|^2$ in Equation (103), $(2(M-p))!p!$ in Equation (106), and $\Gamma(n/2 - 1/2)$ / $(n + 1/4)_m$ in Appendix B Equation (A8)) are resolved cleanly in the corresponding Lean definitions and proofs.

## Module Map

- [`UmbralIntegral.lean`](Papers/arxiv_1810_09793/UmbralIntegral.lean): Section 2 — generalized monomials in `AddMonoidAlgebra ℂ (𝒜 →₀ ℂ)` (Definition 1), formal integration operator $\hat{\mathbb{I}}$ (`umbralInt`, `umbralEval`, `umbralIntPS`, `umbralIntSeries`), admissibility domain (Definition 2, Equation (10)), Gamma integral representation (Equations (4) and (11)), and disjoint subalphabet factorization (Lemma 1).
- [`UmbralExamples.lean`](Papers/arxiv_1810_09793/UmbralExamples.lean): Section 2 examples and Section 5.5 Gauss–Legendre multiplication — Pochhammer identities (Equation (15)), Gauss–Legendre multiplication (Equations (84)–(85)), generalized hypergeometric series $_pF_q$ (`hypergeomSeries`, Equation (17)), Bessel $J_n$ umbral representation (Equation (19)), $u$/$v$ shift identities (Equation (20), Note 1), and the Euler Beta umbral tower (Equations (22)–(27b)).
- [`SobolevJacobi.lean`](Papers/arxiv_1810_09793/SobolevJacobi.lean): Section 3 and Appendix A — Heisenberg–Weyl representation (Equation (33)), Jacobi operator and `jacobiPoly` bridge (Equations (34)–(38b)), Kwon–Littlejohn Sobolev inner products and orthogonality (Proposition 1 / Equations (41)–(45), Note 2), Appendix A operator splitting (Equations (46) and (A1)), exact kernel characterization (Note 3), and the Gurappa–Panigrahi construction (Proposition 2 / Equation (53)).
- [`TricomiEGF.lean`](Papers/arxiv_1810_09793/TricomiEGF.lean): Section 4 — Gamma-rewriting and umbral representation of $\tilde{P}_n^{(-1,\beta)}$ and rescaled $P_n^{(-1,\beta)}$ (Equations (55)–(56)), Tricomi–Bessel functions $C_\alpha$ linked to `Complex.besselI` and $\hat{\mathbb{I}}$ (Equations (57a)–(58)), 1-shifted exponential generating function via Lemma 1 (Equation (59a)), and the non-shifted exponential generating function with Note 4 witness and $u v^2$ repair (Equation (59b), `rescaledSJEGF_eq_repaired_umbralEvalPS`, `hasSum_rescaledSJEGF_repaired`).
- [`EulerNormalOrdering.lean`](Papers/arxiv_1810_09793/EulerNormalOrdering.lean): Section 5.1 — diagonal Euler functional calculus, Euler normal ordering (Lemma 2, Equations (60a)–(60b)), and the exponential formula for $\tilde{P}_n^{(-1,-1)}$ (Proposition 3, Equation (61)).
- [`BivariateSJEGF.lean`](Papers/arxiv_1810_09793/BivariateSJEGF.lean): Section 5.2 and Appendix B — bivariate operators (Equation (63)), Appendix B commutation relations (Lemma A1, Equations (A3)–(A4)), bivariate polynomials $P_n(x, y)$ (Equation (62)), and the bivariate exponential generating function (Proposition 4, Equations (64)–(65b)).
- [`HermiteAndLacunary.lean`](Papers/arxiv_1810_09793/HermiteAndLacunary.lean): Section 5.3 Hermite identities (`bivHermite`, Equations (68)–(71), Table A1 $H_n$), Section 5.4 operational lacunary generating functions (Definition 3 / Equation (75), Lemma 3 / Equations (76)–(79)), and Appendix C (Theorem A1, Equations (A9)–(A12), generalized to all $T \in \mathbb{N}$).
- [`SJSeriesTransform.lean`](Papers/arxiv_1810_09793/SJSeriesTransform.lean): Section 5.3 (Equation (67), Theorem 1 / Equations (72)–(73)) and Appendix A Table A1 — series transform technique, umbral and Gamma-ratio closed form of $\tilde{P}_n^{(-1,-1)}(x)$, and explicit Table A1 checks for $n = 0, \dots, 10$.
- [`HermiteConnection.lean`](Papers/arxiv_1810_09793/HermiteConnection.lean): Section 5.6 (Equations (99)–(104)) and Appendix D (Equation (A15)) — Hermite connection coefficients $a_{M,n}(y)$, generating functions $A_H, B_H$, and normalized planar Gaussian integral orthogonality using `Complex.gaussianPlanarMeasure`.
- [`SJConnectionGen.lean`](Papers/arxiv_1810_09793/SJConnectionGen.lean): Section 5.6 (Equations (105)–(107)) — Sobolev–Jacobi connection coefficients $A_{M,n}$, Gamma-ratio and umbral forms, and the $_0F_1$ generating function $A(\lambda, \mu)$.
- [`ConnectionCoefficients.lean`](Papers/arxiv_1810_09793/ConnectionCoefficients.lean): Section 5.6 (Equation (98), Proposition 5 / Equation (108)) and Appendix D (Equations (A14)–(A17)) — generating function $B(\lambda, \mu)$, Appendix D auxiliary umbral identities (Note 8 witness at $N = -1$ and `IsNotNonposInt N` domain refinement), $x^M = \sum_{n=0}^M A_{M,n} \tilde{P}_n^{(-1,-1)}(x)$ (Equation (98)), and Proposition 5 planar Gaussian orthogonality (Equation (108)).
- [`LacunarySJ.lean`](Papers/arxiv_1810_09793/LacunarySJ.lean): Section 5.5 — Corollary 1 (Equations (86)–(88), Note 5 witness and degree-indexed refinement), Lemma 4 (Pochhammer proliferation, Equation (89)), shift-EGF identity (Equations (90)–(91)), and Theorem 2 (Equations (92)–(93), Notes 6–7 witnesses and repaired identities).
- [`LacunarySJTable.lean`](Papers/arxiv_1810_09793/LacunarySJTable.lean): Appendix A Table A2 — explicit hypergeometric lacunary generating function identities for $\mathcal{G}_{1,0}$, $\mathcal{G}_{2,0}$, $\mathcal{G}_{2,1}$, $\mathcal{G}_{3,0}$, $\mathcal{G}_{4,0}$, $\mathcal{G}_{5,0}$, $\mathcal{G}_{6,0}$, and $\mathcal{G}_{8,0}$.

## Formalization Notes

This section records eight statement discrepancies, parameter or index typos, and domain refinements identified while formalizing Nicolas Behr, Giuseppe Dattoli, Gérard H. E. Duchamp, Silvia Licciardi, and Karol A. Penson, *"Operational Methods in the Study of Sobolev-Jacobi Polynomials"* (`arXiv:1810.09793v2`, *Mathematics*, vol. 7, no. 2, p. 124, Jan. 2019). Every item below has a verified boundary witness and repaired statement proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1810_09793`.

---

### 1. Derivative operator in the auxiliary $u$-shift identity (Section 2, Equation (20))

- **Statement in source**: The first line of Equation (20) writes
  $$\hat{\mathbb{I}}(u^{\alpha+1}) = \hat{\mathbb{I}}(\alpha u^\alpha) = \hat{\mathbb{I}}\!\left(\frac{\partial}{\partial u} u^\alpha\right),$$
  where $\frac{\partial}{\partial u} u^\alpha = \alpha u^{\alpha - 1}$.
- **Clarification**: For $\alpha \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ with $\alpha - 1 \notin \mathbb{Z}_{\le 0}$, $\hat{\mathbb{I}}(\alpha u^{\alpha-1}) = \alpha \Gamma(\alpha - 1)$, whereas $\hat{\mathbb{I}}(u^{\alpha+1}) = \Gamma(\alpha + 1) = \alpha \Gamma(\alpha)$.
- **Witness**: `Papers.arxiv_1810_09793.umbralEval_deriv_u_pow_counterexample` (`UmbralExamples.lean`) verifies at $\alpha = 3$ that
  $$\hat{\mathbb{I}}(3 u^{3-1}) = 3 \Gamma(2) = 3 \neq 6 = \Gamma(4) = \hat{\mathbb{I}}(u^{3+1}).$$
- **Repaired statement**: The identity $\hat{\mathbb{I}}(u^{\alpha+1}) = \hat{\mathbb{I}}(\alpha u^\alpha)$ holds for all $\alpha \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ (`Papers.arxiv_1810_09793.umbralEval_uVar_add_one`), corresponding to the Euler operator $u \frac{\partial}{\partial u}$ ($u \frac{\partial}{\partial u} u^\alpha = \alpha u^\alpha$) rather than $\frac{\partial}{\partial u}$.

---

### 2. Positive-definiteness criterion in Proposition 1 (Section 3, Equation (42))

- **Statement in source**: Proposition 1 (Equation (42)) states that the Sobolev inner product $\Phi_{A,B}^{(-1,-1)}$ on $\mathbb{R}[x]$ is positive definite if and only if $A + B > 0$ and
  $$A(\gamma + 1)^2 + B(\gamma - 1)^2 + 2 \neq 0, \qquad \gamma := \frac{B - A}{A + B}.$$
- **Clarification**: Requiring the quadratic discriminant term to be $\neq 0$ rather than $> 0$ permits negative values along linear polynomials $x + \gamma$.
- **Witness**: `Papers.arxiv_1810_09793.sobolevInnerMM_ne_zero_not_posDef_counterexample` (`SobolevJacobi.lean`) exhibits $A = 2$, $B = -1$, $\gamma = -3$, where $A + B = 1 > 0$ and $A(\gamma + 1)^2 + B(\gamma - 1)^2 + 2 = -6 \neq 0$, yet $\Phi_{2,-1}^{(-1,-1)}(x - 3, x - 3) = -6 < 0$.
- **Repaired statement**: Positive definiteness holds if and only if $A + B > 0$ and $A(\gamma + 1)^2 + B(\gamma - 1)^2 + 2 > 0$ (`Papers.arxiv_1810_09793.sobolevInnerMM_posDef_iff`), equivalently $A + B > 0$ and $2AB + A + B > 0$ (`Papers.arxiv_1810_09793.sobolevInnerMM_posDef_iff_mul`).

---

### 3. Kernel characterization of $(D_x - n)(D_x + n + \alpha + \beta + 1)$ (Section 3, Proposition 2 / Equation (53))

- **Statement in source**: The discussion following Proposition 2 (Equation (53)) describes $\ker\big((D_x - n)(D_x + n + \alpha + \beta + 1)\big)$ on $\mathbb{R}[x]$ as $\mathrm{span}\{x^n\}$ when $\alpha + \beta + 1 \neq 0$, and $\mathrm{span}\{x^n, x^0\}$ when $\alpha + \beta + 1 = 0$ (for $n \ge 1$).
- **Clarification**: On monomials $x^k$, the diagonal operator acts with eigenvalue $(k - n)(k + n + \alpha + \beta + 1)$. For $k \neq n$, the second factor vanishes if and only if $k + n + \alpha + \beta + 1 = 0$, rather than $\alpha + \beta + 1 = 0$. Consequently, for $\alpha, \beta \ge -1$:
  - At $\alpha = \beta = -1$ and $n = 1$, we have $\alpha + \beta + 1 = -1 \neq 0$, yet $0 + 1 - 1 - 1 + 1 = 0$, so $1 \in \ker$.
  - At $\alpha = -1$, $\beta = 0$, and $n = 1$, we have $\alpha + \beta + 1 = 0$, yet $k + 1 + 0 > 0$ for all $k \ge 0$, so $1 \notin \ker$.
- **Witnesses**: `Papers.arxiv_1810_09793.negDiagOp_ker_counterexample_mm` and `Papers.arxiv_1810_09793.negDiagOp_ker_counterexample_sum_neg_one` (`SobolevJacobi.lean`).
- **Repaired statement**: For all $\alpha, \beta \ge -1$ and $n \in \mathbb{N}$, `Papers.arxiv_1810_09793.ker_negDiagOp_eq` proves that the kernel is $\mathrm{span}\{1, x\}$ when $\alpha = \beta = -1$ and $n \le 1$, and $\mathrm{span}\{x^n\}$ otherwise. Moreover, `Papers.arxiv_1810_09793.gpJacobiPolyWith_indep_completion` shows that the Gurappa–Panigrahi construction is independent of the choice of kernel completion for all $\alpha, \beta \ge -1$.

---

### 4. Non-shifted exponential generating function prefactor for $P_n^{(-1,\beta)}(x)$ (Section 4, Equation (59b))

- **Statement in source**: Section 4 (Equation (59b)) expresses the non-shifted exponential generating function $\mathcal{G}_{P_{1,0}}^{(-1,\beta)}(\lambda; x) = \sum_{n=0}^{\infty} \frac{\lambda^n}{n!} P_n^{(-1,\beta)}(x)$ as
  $$1 + \lambda (x - 1)\,\hat{\mathbb{I}}\!\left(v\, C_1(-\lambda u v (x - 1))\, C_\beta(-\lambda u v (x + 1))\right).$$
- **Clarification**: Multiplying $u^m v^m$ by $v$ gives $u^m v^{m+1}$, whose umbral image for $m \ge 1$ is $\Gamma(m)/\Gamma(m+1) = 1/m$ rather than the factor $1/(m+1)$ needed to convert $\frac{\lambda^m}{m!} P_{m+1}$ into $\frac{\lambda^{m+1}}{(m+1)!} P_{m+1}$.
- **Witness**: `Papers.arxiv_1810_09793.rescaledSJEGF_coeff_two_paper_prefactor_ne` (`TricomiEGF.lean`) verifies at $\beta = 0$, $x = 2$ that the literal umbral integrand lies in $\mathrm{dom}(\hat{\mathbb{I}})$, while the $\lambda^2$-coefficient of the printed expression is $7/2$ compared with the true coefficient $7/4$ of $\mathcal{G}_{P_{1,0}}^{(-1,0)}(\lambda; 2)$.
- **Repaired statement**: Replacing the prefactor $v$ with $u v^2$ yields $\hat{\mathbb{I}}(u^{m+1} v^{m+2}) = \Gamma(m+1)/\Gamma(m+2) = 1/(m+1)$ for all $m \ge 0$, establishing both the formal power series identity (`Papers.arxiv_1810_09793.rescaledSJEGF_eq_repaired_umbralEvalPS`) and the convergent analytic `HasSum` identity (`Papers.arxiv_1810_09793.hasSum_rescaledSJEGF_repaired`).

---

### 5. Diagonal $(r, m)$ expansion in Corollary 1 (Section 5.5, Equations (86) and (88))

- **Statement in source**: Prior to and within Corollary 1 (Equations (86) and (88)), the lacunary generating function $\mathcal{G}_{K,L}(\lambda; x) = \sum_{n \ge 0} \frac{\lambda^n}{n!} \tilde{P}_{Kn+L}^{(-1,-1)}(x)$ is expanded as
  $$\sum_{r \ge 0} x^r \sum_{m \ge 0} \frac{\lambda^{r+m}}{(r+m)!}\,\tilde{g}_{r,m}^{(K,L)}.$$
- **Clarification**: In this diagonal sum, the coefficient of $\lambda^n$ contains only powers $x^r$ with $0 \le r \le n$, so its $x$-degree is at most $n$. However, $\deg_x \tilde{P}_{Kn+L}^{(-1,-1)}(x) = Kn + L > n$ whenever $K > 1$ or $L > 0$. (Equation (87) of Corollary 1 itself holds verbatim and is proved as `Papers.arxiv_1810_09793.sjLacunaryEGF_eq_umbralEvalPS`.)
- **Witness**: `Papers.arxiv_1810_09793.lacunaryCoeff_diagonal_sum_ne` (`LacunarySJ.lean`) verifies that for every $K > 1$ or $L > 0$ and every coefficient array $g : \mathbb{N} \to \mathbb{N} \to \mathbb{C}$, the diagonal sum differs from $\mathcal{G}_{K,L}(\lambda; x)$ (with explicit witnesses at $(K, L) = (2, 0), n = 1$ and $(K, L) = (1, 1), n = 0$).
- **Repaired statement**: Indexing coefficients directly by $(n, r)$ with $0 \le r \le Kn + L$ yields the exact expansion (`Papers.arxiv_1810_09793.coeff_sjLacunaryEGF_eq_sum_deg`) and umbral evaluation (`Papers.arxiv_1810_09793.sjLacunaryCoeff_eq_umbralEval`).

---

### 6. Upper hypergeometric parameter and support bound in Theorem 2 (Section 5.5, Equation (92))

- **Statement in source**: For even $K = 2T$, the second family of upper hypergeometric parameters in Equation (92) is printed as
  $$2s + \frac{2m - \beta - 1}{2T} \qquad (0 \le m < T),$$
  and the inner sum over $s \ge 0$ omits the support constraint $2\beta \le 2Ts$.
- **Clarification**: From the Gauss–Legendre multiplication and umbral matching step, the shifted parameter carries $-2\beta$ rather than $-\beta$ (consistent with the paper's own Table A2 entries for $\mathcal{G}_{4,0}$, $\mathcal{G}_{6,0}$, and $\mathcal{G}_{8,0}$). In addition, while $\tilde{h}_{Ks,\beta} = 0$ vanishes algebraically when $2\beta > Ks$, the factor $x^{Ks - 2\beta}$ carries a negative exponent there (singular at $x = 0$, and truncated to $x^0 = 1$ under `ℕ`-subtraction without an explicit guard), so the support bound $2\beta \le Ks$ is included explicitly. At $T = 1$ ($K = 2$), only $\beta = 0$ occurs, so $-\beta = -2\beta = 0$ and the parameter typo first manifests at $T \ge 2$.
- **Witness**: `Papers.arxiv_1810_09793.sjLacunaryEGF_even_paper_counterexample` (`LacunarySJ.lean`) evaluates the $\lambda^2$-coefficient at $K = 4$ ($T = 2$) and $x = 1$: the full literal sum evaluates to $-2/33$ ($-26/429$), whereas the true $\lambda^2$-coefficient of $\mathcal{G}_{4,0}(\lambda; 1)$ is $0 = \tilde{P}_8^{(-1,-1)}(1)/2$. Specifically, the difference arises from the single $(\beta = 1, s = 1)$ ($x^2 \lambda^2$) summand, which evaluates to $-32/143$ ($-96/429$) under $2m - \beta - 1$ rather than its true value $-70/429$ under $2m - 2\beta - 1$.
- **Repaired statement**: Replacing $2m - \beta - 1$ with $2m - 2\beta - 1$ and imposing $2\beta \le 2Ts$ makes Equation (92) hold for all $T \ge 1$ (`Papers.arxiv_1810_09793.coeff_sjLacunaryEGF_even`, `Papers.arxiv_1810_09793.sjLacunaryEGF_even`).

---

### 7. Lower summation index and support bound in Theorem 2 (Section 5.5, Equation (93))

- **Statement in source**: For odd $K = 2T + 1$, the outer sum in Equation (93) begins at $\beta = 1$ ($\sum_{\beta=1}^{2T}$), and the inner sum over $s \ge 0$ omits the support bound $2\beta \le (2T + 1)s$.
- **Clarification**: Starting at $\beta = 1$ omits the $\beta = 0$ term for every $T \ge 0$ (and $x^{Ks - 2\beta}$ again carries a negative exponent for $2\beta > Ks$, even though $\tilde{h}_{Ks,\beta} = 0$ there). Because every $\beta \ge 1$ summand vanishes at $s = 0$ (via $\tilde{h}_{0,\beta} = 0$), the $\lambda^0$-coefficient of the printed sum is $0$, whereas the constant term of $\mathcal{G}_{2T+1,0}(\lambda; x)$ is $\tilde{P}_0^{(-1,-1)}(x) = 1$. Table A2's odd-order entries ($\mathcal{G}_{1,0}, \mathcal{G}_{3,0}, \mathcal{G}_{5,0}$) include $\beta = 0$.
- **Witness**: `Papers.arxiv_1810_09793.sjLacunaryEGF_odd_paper_counterexample` (`LacunarySJ.lean`) verifies for every $T \in \mathbb{N}$ and $x \in \mathbb{C}$ that the $\lambda^0$-coefficient of the $\beta \in \{1, \dots, 2T\}$ sum is $0 \neq 1 = \mathrm{coeff}_0(\mathcal{G}_{2T+1,0}(\lambda; x))$.
- **Repaired statement**: Starting the outer sum at $\beta = 0$ ($\beta \in \{0, \dots, 2T\}$) and imposing $2\beta \le (2T + 1)s$ makes Equation (93) hold for all $T \in \mathbb{N}$ (`Papers.arxiv_1810_09793.coeff_sjLacunaryEGF_odd`, `Papers.arxiv_1810_09793.sjLacunaryEGF_odd`).

---

### 8. Parameter domain in Appendix D auxiliary umbral identities (Appendix D, Equation (A17) and preceding display)

- **Statement in source**: Appendix D states the auxiliary identities
  $$\hat{\mathbb{I}}\!\left((u_1 v_1)^{N+1} (u_2 v_2)^N v_1^p (1 - u_1^2 v_1 u_2 v_2^2)^p\right) = 0 \qquad (p \in \mathbb{Z}_{\ge 1})$$
  and Equation (A17), $\hat{\mathbb{I}}\big((u_1 v_1)^{N+1} (u_2 v_2)^N\big) = 1$, for all $N \in \mathbb{R} \setminus \{0\}$.
- **Clarification**: When $N \in \mathbb{Z}_{< 0} \subset \mathbb{R} \setminus \{0\}$ (for instance $N = -1$), the monomial $u_2^N = u_2^{-1}$ lies outside $\mathrm{dom}(\hat{\mathbb{I}})$ (Equation (10)), and the intermediate Gamma ratios in Appendix D encounter poles of $\Gamma$. Under totalized $\Gamma$ ($\Gamma(-1) = 0$), the $p = 0$ expression evaluates to $0 \neq 1$ and the $p = 1$ expression evaluates to $-1 \neq 0$ (from its surviving $k = 1$ term $-u_1^2 v_1^2 v_2$).
- **Witness**: `Papers.arxiv_1810_09793.appD_aux_neg_one_counterexample` (`ConnectionCoefficients.lean`) verifies at $N = -1$ that both the $p = 0$ and $p = 1$ integrands lie outside `InUmbralDomain`, with `umbralEval E0 ≠ 1` and `umbralEval E1 ≠ 0`.
- **Repaired statement**: Restricting $N$ to $\mathbb{C} \setminus \mathbb{Z}_{\le 0}$ (`IsNotNonposInt N`) ensures admissibility (`Papers.arxiv_1810_09793.inUmbralDomain_appD_aux`) and validates both identities (`Papers.arxiv_1810_09793.umbralEval_appD_aux_zero`, `Papers.arxiv_1810_09793.umbralEval_appD_zero`). Downstream, Proposition 5 (Equation (108), proving the planar Gaussian orthogonality supporting the connection-coefficient expansion in Equation (98)) invokes these identities exclusively at half-integers $N = M - 2p - \frac{1}{2} \notin \mathbb{Z}_{\le 0}$.
