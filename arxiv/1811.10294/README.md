# Formalization of `arXiv:1811.10294v1` — *On starlike functions related with the convex conic domain*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and proof discrepancies encountered while formalizing R. Kargar and J. Sokół, *On starlike functions related with the convex conic domain*, `arXiv:1811.10294v1` (2018-11-26; `main.tex`). Each item cites the compiled `.tex` location, summarizes the mathematical discrepancy, points to a compiling counterexample on canonical complex-analytic carriers satisfying the standing assumptions of the paper, and points to the repaired Lean 4 statements.

---

### 1. Global $p$-Valence in Theorem 2.3 (and the $(k - 1)$ vs. $(k - p)$ Weight in Its Proof)

- **Source location**: `main.tex` (`arXiv:1811.10294v1`), Section 1 lines 50–65 and Section 2, Theorem 2.3 and Eq. (2.8) (lines 242–292).
- **Note**:
  1. Section 1 (lines 50–56) defines $\mathcal{A}_p$ ($p \ge 1$) to consist of functions $f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$ that are both analytic and $p$-valent in $\Delta = \{z \in \mathbb{C} : |z| < 1\}$, and defines $\mathcal{M}_p(\alpha, \beta) \subseteq \mathcal{A}_p$ ($\alpha > 1$, $\beta \le 0$). Theorem 2.3 states that any analytic function $f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$ satisfying
     $$\sum_{k=p+1}^{\infty} [p\alpha + \beta + k(1 - \beta)] |a_k| < p(\alpha - 1)$$
     belongs to $\mathcal{M}_p(\alpha, \beta)$ (whereas line 251 of the proof begins by assuming $f \in \mathcal{A}_p$). Because the conic inequality imposes an upper bound $\mathrm{Re}(z f'(z) / f(z)) < p\alpha$ ($\alpha > 1$) rather than $\mathrm{Re}(z f'(z) / f(z)) > 0$, the coefficient condition Eq. (2.8) implies the analytic conic inequality throughout $\Delta$ (`Papers.arxiv_1811_10294.IsConicStarlikeHol`) without forcing $p$-valence on $\Delta$: for $p = 1, \alpha = 10, \beta = 0$, the quadratic polynomial $f(z) = z + \frac{7}{10} z^2$ satisfies $(10 + 2)\cdot\frac{7}{10} = \frac{42}{5} < 9 = \alpha - 1$, yet $f(-3/5) = f(-29/35)$ inside $\Delta$, so $f$ is not $1$-valent on $\Delta$.
  2. In addition, line 260 of the proof expands $\frac{z f'(z)}{f(z)} - p$ with numerator $\sum_{k=p+1}^\infty (k - 1) a_k z^{k-p}$ instead of $\sum_{k=p+1}^\infty (k - p) a_k z^{k-p}$. Since $p \ge 1$ and $-\beta \ge 0$, $(k - p)(-\beta) \le (k - 1)(-\beta)$, so the paper's weight $p\alpha + \beta + k(1 - \beta)$ dominates the exact weight $p(\alpha + \beta) + k(1 - \beta)$ and remains sufficient for the analytic conic inequality.
- **Lean 4 counterexample**: `Papers.arxiv_1811_10294.not_t23_pvalent` in [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean).
- **Lean 4 amended statements**:
  - `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq_sharp` and `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq` in [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) (proving `Papers.arxiv_1811_10294.IsConicStarlikeHol p α β f` under both the exact weight $p(\alpha + \beta) + k(1 - \beta)$ and the paper's weight $p\alpha + \beta + k(1 - \beta)$).
  - `Papers.arxiv_1811_10294.isConicStarlike_of_taylor_coeff_ineq` and `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one` in [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) (proving `Papers.arxiv_1811_10294.IsConicStarlike p α β f` under `Papers.arxiv_1811_10294.IsPValentOn p f (Metric.ball 0 1)` or, at $p = 1$, under $\sum_{k=2}^\infty k|a_k| < 1$).

---

### 2. Global $p$-Valence in Section 2 Example 2.1 (`p ≥ 2`)

- **Source location**: `main.tex` (`arXiv:1811.10294v1`), Section 2, Example 2.1 (lines 304–318).
- **Note**: Example 2.1 defines
  $$f(z) = z^p + \sum_{k=p+1}^{\infty} \frac{p(p - 1)(\alpha - 1)e^{i\theta}}{[p\alpha + \beta + k(1 - \beta)] k(k - 1)} z^k \qquad (\alpha > 1,\; \beta \le 0,\; \theta \in \mathbb{R})$$
  and applies Theorem 2.3 to conclude $f \in \mathcal{M}_p(\alpha, \beta)$ (and asserts $f \in \mathcal{A}_p$ on line 305). The telescoping weighted coefficient sum equals $(p - 1)(\alpha - 1) < p(\alpha - 1)$ for all $p \ge 1$, so $f \in \mathcal{M}_p^{\mathrm{hol}}(\alpha, \beta)$ always holds, and for $p = 1$ we have $f(z) = z \in \mathcal{M}_1(\alpha, \beta)$. However, for $p = 2, \alpha = 10000, \beta = 0, \theta = \pi$, the series attains the value $\frac{54}{100}$ at three distinct real points in $(-9/10, 0)$, $(0, 19/20)$, and $(19/20, 999/1000)$ inside $\Delta$, so $f$ is not $2$-valent on $\Delta$.
- **Lean 4 counterexample**: `Papers.arxiv_1811_10294.not_isPValent_exampleFun_witness` and `Papers.arxiv_1811_10294.not_isConicStarlike_exampleFun_witness` in [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean).
- **Lean 4 amended statements**: `Papers.arxiv_1811_10294.tsum_exampleFun_weighted`, `Papers.arxiv_1811_10294.isConicStarlikeHol_exampleFun`, and `Papers.arxiv_1811_10294.isConicStarlike_exampleFun_one` in [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean).

---

### 3. Inline Gauss Convergence Condition at $z = 1$ in Section 3

- **Source location**: `main.tex` (`arXiv:1811.10294v1`), Section 3 line 361 (cf. line 365).
- **Note**: Line 361 states in prose that $F(a, b; c; 1)$ converges for $\mathrm{Re}(a - b - c) > 0$, whereas the displayed identity immediately following on line 365 states the classical Gauss condition $\mathrm{Re}(c - a - b) > 0$. For $(a, b, c) = (3, 1, 1)$, $c \notin \{0, -1, -2, \ldots\}$ and $\mathrm{Re}(a - b - c) = 1 > 0$, yet every term of the series at $z = 1$ satisfies $\lvert (3)_k (1)_k / ((1)_k k!) \rvert \ge 1$ and the series diverges.
- **Lean 4 counterexample**: `Papers.arxiv_1811_10294.not_summable_ordinaryHypergeometricCoefficient_three_one_one` in [`Operators.lean`](Papers/arxiv_1811_10294/Operators.lean).
- **Lean 4 amended statements**: `Papers.arxiv_1811_10294.ordinaryHypergeometric_at_one_sum_eq` and `Papers.arxiv_1811_10294.ordinaryHypergeometric_one_eq` in [`Operators.lean`](Papers/arxiv_1811_10294/Operators.lean) (under $\forall n \in \mathbb{N},\; c + n \ne 0$ and $\mathrm{Re}(c - a - b) > 0$).

---

### 4. Global $p$-Valence in Theorem 3.1, Corollary 3.1, and Corollary 3.2

- **Source location**: `main.tex` (`arXiv:1811.10294v1`), Section 3, Theorem 3.1 and Eq. (3.3) (lines 386–407), Corollary 3.1 (lines 409–418), and Corollary 3.2 (lines 420–432).
- **Note**: Theorem 3.1 and Corollaries 3.1–3.2 apply Theorem 2.3 to conclude $\mathcal{I}_{c, d}^{a, b}(p, e, \delta) \in \mathcal{M}_p(\alpha, \beta)$ (respectively $\mathcal{MD}(\alpha, \beta)$ at $p = 1$ and $\mathcal{M}(\alpha)$ at $p = 1, \beta = 0$) from the weighted Pochhammer-series inequality Eq. (3.3). As in Theorem 2.3, Eq. (3.3) guarantees membership in `Papers.arxiv_1811_10294.IsConicStarlikeHol` for all parameters satisfying the hypotheses, but does not by itself force $p$-valence on $\Delta$: at $a = 1, b = 1, c = 4, p = 1, d = \frac{1}{100}, e = -1, \delta = \frac{3}{25}, \alpha = 20, \beta = 0$, all parameter conditions ($a, b \ne 0$, $\delta > 0$, $d + \frac{e+1}{2} = \frac{1}{100} > 0$, $c = 4 > |a| + |b| + 1 = 3$) and the strict series bound $< 19 = \alpha - 1$ hold, yet $\mathcal{I}_{4, 1/100}^{1, 1}(1, -1, 3/25)$ takes the value $\frac{3}{10}$ at two distinct points in $[0, 2/3)$ and $(2/3, 24/25]$ inside $\Delta$ and is therefore not $1$-valent.
- **Lean 4 counterexample**: `Papers.arxiv_1811_10294.not_isPValent_hypergeomBesselConvOp_witness` in [`Applications.lean`](Papers/arxiv_1811_10294/Applications.lean).
- **Lean 4 amended statements**:
  - `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp_of_pos`, `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlikeHol_one_hypergeomBesselConvOp`, and `Papers.arxiv_1811_10294.isConicStarlikeHol_one_zero_hypergeomBesselConvOp` in [`Applications.lean`](Papers/arxiv_1811_10294/Applications.lean) (unconditional membership in `Papers.arxiv_1811_10294.IsConicStarlikeHol`).
  - `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one`, `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp`, and `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one` in [`Applications.lean`](Papers/arxiv_1811_10294/Applications.lean) (membership in `Papers.arxiv_1811_10294.IsConicStarlike` under `Papers.arxiv_1811_10294.IsPValentOn` or the order-$1$ derivative-series bound $< 1$, verified on non-monomial concrete instances by `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp_witness` and `Papers.arxiv_1811_10294.isConicStarlike_zero_beta_hypergeomBesselConvOp_witness`).

## Source & Attribution

- **Title**: *On starlike functions related with the convex conic domain*
- **Authors**: R. Kargar and J. Sokół
- **Copyright**: Copyright © 2018 R. Kargar and J. Sokół (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/1811.10294](https://arxiv.org/abs/1811.10294) (`arXiv:1811.10294v1`, dated 2018-11-26; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1811_10294/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint `arXiv:1811.10294v1`. Mathematical definitions, theorems, corollaries, examples, and proofs have been translated into Lean 4, with statement discrepancies analyzed and repaired as documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of `arXiv:1811.10294v1` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero external pillar axioms, and zero open-conjecture hypotheses.

In Section 1 of the paper (lines 50–65), the class $\mathcal{A}_p$ ($p \ge 1$) is defined to consist of functions $f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$ that are both analytic and $p$-valent on the open unit disc $\Delta = \{z \in \mathbb{C} : |z| < 1\}$, and $\mathcal{M}_p(\alpha, \beta)$ ($\alpha > 1$, $\beta \le 0$) is defined as the subclass of $\mathcal{A}_p$ satisfying the conic starlike inequality

$$\mathrm{Re}\!\left(\frac{z f'(z)}{f(z)}\right) < \beta \left|\frac{z f'(z)}{f(z)} - p\right| + p\alpha \qquad (z \in \Delta).$$

Because the coefficient sufficiency bounds in Theorem 2.3, Example 2.1, Theorem 3.1, and Corollaries 3.1–3.2 imply the analytic conic inequality throughout $\Delta$ without forcing global $p$-valence on $\Delta$, the formalization defines both:

1. `Papers.arxiv_1811_10294.IsConicStarlike p α β f` ($\mathcal{M}_p(\alpha, \beta)$), incorporating full $p$-valence on `Metric.ball (0 : ℂ) 1` (`Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic p f`), and
2. `Papers.arxiv_1811_10294.IsConicStarlikeHol p α β f` ($\mathcal{M}_p^{\mathrm{hol}}(\alpha, \beta)$), capturing order-$p$ normalized holomorphy, nonvanishing of $f(z)/z^p$ on `Metric.ball (0 : ℂ) 1`, and the conic inequality throughout `Metric.ball (0 : ℂ) 1` without assuming global $p$-valence.

Every sufficient criterion in Sections 2 and 3 is proved unconditionally for `Papers.arxiv_1811_10294.IsConicStarlikeHol` and in repaired $p$-valent form for `Papers.arxiv_1811_10294.IsConicStarlike` (both under explicit $p$-valence and, for $p = 1$, under the Noshiro–Warschawski derivative-series univalence bound $\sum_{k=2}^\infty k|a_k| < 1$), paired with compiling counterexamples and non-monomial joint non-vacuity witnesses; see `## Formalization Notes`.

## Section-to-Module Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, lines 50–57 | $p$-valence, normalized analytic functions of order $p$, and class $\mathcal{A}_p$ ($\mathcal{A}_1 = \mathcal{A}$) | [`Defs.lean`](Papers/arxiv_1811_10294/Defs.lean) | `Papers.arxiv_1811_10294.IsPValentOn`, `Papers.arxiv_1811_10294.isPValentOn_one_iff_injOn`, `Papers.arxiv_1811_10294.isPValentOn_pow`, `Papers.arxiv_1811_10294.IsNormalizedAnalyticOfOrder`, `Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic`, `Papers.arxiv_1811_10294.isPValentNormalizedAnalytic_one_iff_isSchlicht`, `Papers.arxiv_1811_10294.isPValentNormalizedAnalytic_one_of_sum_mul_norm_lt_one` |
| Sec. 1, lines 60–65, Eq. (1.1) | Divided-power quotient $f(z)/z^p$, order-$p$ logarithmic derivative $z f'(z)/f(z)$, and classes $\mathcal{M}_p(\alpha, \beta)$ and $\mathcal{M}_p^{\mathrm{hol}}(\alpha, \beta)$ | [`Defs.lean`](Papers/arxiv_1811_10294/Defs.lean) | `Papers.arxiv_1811_10294.divPowNormalized`, `Papers.arxiv_1811_10294.IsPValentNormalizedAnalytic.divPowNormalized_ne_zero`, `Papers.arxiv_1811_10294.logDerivOrder`, `Papers.arxiv_1811_10294.logDerivOrder_eq_mul_deriv_div`, `Papers.arxiv_1811_10294.IsConicStarlikeHol`, `Papers.arxiv_1811_10294.IsConicStarlike`, `Papers.arxiv_1811_10294.isConicStarlike_iff_isConicStarlikeHol_and_isPValentOn`, `Papers.arxiv_1811_10294.isConicStarlike_pow` |
| Sec. 1, lines 66–88, Eq. (1.2) | Half-plane bound $\mathrm{Re}(z f'(z)/f(z)) < p\alpha$, focus-directrix eccentricity ratio, and convexity of the conic domain | [`Defs.lean`](Papers/arxiv_1811_10294/Defs.lean) | `Papers.arxiv_1811_10294.IsConicStarlikeHol.re_logDerivOrder_lt`, `Papers.arxiv_1811_10294.IsConicStarlike.re_logDerivOrder_lt`, `Papers.arxiv_1811_10294.inConicDomain_iff_div_lt`, `Papers.arxiv_1811_10294.convex_conicDomain` |
| Sec. 1–2, lines 94–101, 127–151, Eqs. (1.3), (2.2), (2.3) | Principal-power expansion $(z^p/f(z))^\mu = 1 - \sum_{k=p}^\infty b_k z^k$ and logarithmic-derivative series identity | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.divPowNormalized_ne_zero_of_inv_cpow_eq`, `Papers.arxiv_1811_10294.logDerivOrder_eq_of_inv_cpow_eq` |
| Sec. 2, Theorem 2.1, Eq. (2.1) (lines 110–166) | Necessary weighted coefficient bound $\sum_{k=p}^\infty [p\mu(\alpha-1) + k(1-\beta)] b_k \le p\mu(\alpha-1)$ for $b_k \ge 0$ and extremal sharpness | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.IsConicStarlikeHol.coeff_ineq`, `Papers.arxiv_1811_10294.IsConicStarlike.coeff_ineq`, `Papers.arxiv_1811_10294.coeff_ineq_sharp_witness` |
| Sec. 2, Theorem 2.2, Eq. (2.4) (lines 176–224) | Sufficient weighted coefficient bound on $\lvert b_k \rvert$ for $\mathcal{M}_p(\alpha, \beta)$ | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.isConicStarlikeHol_of_coeff_ineq`, `Papers.arxiv_1811_10294.isConicStarlike_of_coeff_ineq` |
| Sec. 2, Corollary 2.1 (lines 226–235) | Specialization $p = 1$ of Theorem 2.2 for $\mathcal{MD}(\alpha, \beta) = \mathcal{M}_1(\alpha, \beta)$ | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.isConicStarlike_one_of_coeff_ineq` |
| Sec. 2, Theorem 2.3, Eq. (2.8) (lines 242–292) | Sufficient Taylor-coefficient bound for $f(z) = z^p + \sum_{k=p+1}^\infty a_k z^k$ (both sharp $(k-p)$ weight and paper weight, plus $p$-valence analysis) | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq_sharp`, `Papers.arxiv_1811_10294.isConicStarlikeHol_of_taylor_coeff_ineq`, `Papers.arxiv_1811_10294.isConicStarlike_of_taylor_coeff_ineq`, `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq_of_sum_mul_lt_one`, `Papers.arxiv_1811_10294.not_t23_pvalent` |
| Sec. 2, Corollary 2.2 (lines 295–301) | Specialization $p = 1$ of Theorem 2.3 for $f \in \mathcal{A}_1$ | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.isConicStarlike_one_of_taylor_coeff_ineq` |
| Sec. 2, Example 2.1 (lines 304–318) | Explicit telescoping power-series family, weighted sum $(p-1)(\alpha-1)$, conic starlikeness, and $p = 2$ valence counterexample | [`CoeffBounds.lean`](Papers/arxiv_1811_10294/CoeffBounds.lean) | `Papers.arxiv_1811_10294.exampleFun`, `Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_exampleFun`, `Papers.arxiv_1811_10294.tsum_exampleFun_weighted`, `Papers.arxiv_1811_10294.isConicStarlikeHol_exampleFun`, `Papers.arxiv_1811_10294.isConicStarlike_exampleFun_one`, `Papers.arxiv_1811_10294.not_isPValent_exampleFun_witness`, `Papers.arxiv_1811_10294.not_isConicStarlike_exampleFun_witness` |
| Sec. 3, lines 325–352, Eq. (3.1) | Generalized Bessel function $w_{d,e,\delta}$ and Porwal–Dixit entire transformation $\mathcal{U}_{d,e,\delta}$ | [`Operators.lean`](Papers/arxiv_1811_10294/Operators.lean) | `Papers.arxiv_1811_10294.genBesselW`, `Papers.arxiv_1811_10294.hasSum_genBesselW`, `Papers.arxiv_1811_10294.normGenBesselU`, `Papers.arxiv_1811_10294.analyticOnNhd_normGenBesselU`, `Papers.arxiv_1811_10294.hasSum_normGenBesselU`, `Papers.arxiv_1811_10294.taylorCoeffZero_normGenBesselU`, `Papers.arxiv_1811_10294.normGenBesselU_eq_transform_genBesselW` |
| Sec. 3, lines 354–366, Eq. (3.2) | Gaussian hypergeometric function $F(a, b; c; z)$ on $\Delta$ and Gauss summation at $z = 1$ | [`Operators.lean`](Papers/arxiv_1811_10294/Operators.lean) | `Papers.arxiv_1811_10294.differentiableOn_ordinaryHypergeometric_ball`, `Papers.arxiv_1811_10294.taylorCoeffZero_ordinaryHypergeometric`, `Papers.arxiv_1811_10294.ordinaryHypergeometric_at_one_sum_eq`, `Papers.arxiv_1811_10294.ordinaryHypergeometric_one_eq`, `Papers.arxiv_1811_10294.not_summable_ordinaryHypergeometricCoefficient_three_one_one` |
| Sec. 3, lines 367–383 | Hadamard convolution function $\mathcal{I}_{c,d}^{a,b}(p, e, \delta)$ and weighted tail summability | [`Operators.lean`](Papers/arxiv_1811_10294/Operators.lean) | `Papers.arxiv_1811_10294.hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.hasSum_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.norm_taylorCoeffZero_hypergeomBesselConvOp_add`, `Papers.arxiv_1811_10294.summable_hypergeomBesselConvOp_weighted`, `Papers.arxiv_1811_10294.tsum_hypergeomBesselConvOp_weighted_eq` |
| Sec. 3, Theorem 3.1, Eq. (3.3) (lines 386–407) | Sufficient Pochhammer-series criterion for $\mathcal{I}_{c,d}^{a,b}(p, e, \delta)$ | [`Applications.lean`](Papers/arxiv_1811_10294/Applications.lean) | `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp_of_pos`, `Papers.arxiv_1811_10294.isConicStarlikeHol_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp_witness` |
| Sec. 3, Corollary 3.1 (lines 409–418) | Order-$1$ specialization for $\mathcal{I}_{c,d}^{a,b}(e, \delta)$ in $\mathcal{MD}(\alpha, \beta)$ | [`Applications.lean`](Papers/arxiv_1811_10294/Applications.lean) | `Papers.arxiv_1811_10294.isConicStarlikeHol_one_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_one_hypergeomBesselConvOp_of_sum_mul_lt_one`, `Papers.arxiv_1811_10294.isConicStarlike_hypergeomBesselConvOp_witness` |
| Sec. 3, Corollary 3.2 (lines 420–432) | Specialization $\beta = 0$ for $\mathcal{I}_{c,d}^{a,b}(e, \delta)$ in $\mathcal{M}(\alpha)$ and valence boundary witnesses | [`Applications.lean`](Papers/arxiv_1811_10294/Applications.lean) | `Papers.arxiv_1811_10294.isConicStarlikeHol_one_zero_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp`, `Papers.arxiv_1811_10294.isConicStarlike_one_zero_hypergeomBesselConvOp_of_sum_mul_lt_one`, `Papers.arxiv_1811_10294.not_isPValent_hypergeomBesselConvOp_witness`, `Papers.arxiv_1811_10294.isConicStarlike_zero_beta_hypergeomBesselConvOp_witness` |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1811_10294
```
