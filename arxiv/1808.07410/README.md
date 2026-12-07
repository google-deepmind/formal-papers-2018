# Formalization of arXiv:1808.07410v1 — *Exponentiated Inverse Power Lindley Distribution and its Applications*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad, *Exponentiated Inverse Power Lindley Distribution and its Applications*, [arXiv:1808.07410v1](https://arxiv.org/abs/1808.07410) (submitted `2018-08-22`, `eipldnew.tex`)
- **Lean module root**: `Papers.arxiv_1808_07410` (`Papers/arxiv_1808_07410/*.lean`)
- **Build**: `lake build Papers_arxiv_1808_07410`
- **Dependencies**: `Mathlib`, `TauCeti`, reusable supporting modules (`PaperLib.Analysis.SpecialFunctions.LambertLower`, `PaperLib.InformationTheory.Renyi.Differential`, `PaperLib.Statistics.Survival.LikelihoodRatio`), and intra-paper modules under `Papers/arxiv_1808_07410/`.
- **Foundation**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry` and zero custom axioms.
- **Scope**: Formalizes all mathematical definitions, proofs, and numerical data checks across Sections 1–10 (CDF/PDF, special cases, survival/hazard/reversed-hazard measures, moments, MGF existence domain, Lambert $W_{-1}$ quantile function, differential Rényi entropy, order-statistic densities, likelihood-ratio and survival-order hierarchy, MLE score/Hessian/observed Fisher information, Table 1 repair-time dataset, and rigorous Table 2–3 `-log L`, AIC, and BIC bounds) plus the inverse-CDF simulation law used in Section 11. Graphical figures in Section 2 (`density`, `gsurvival`, `ghazard`, `gprhr`) and the empirical Monte Carlo table `Table04` (referenced via an external figure not included in the staged LaTeX source) are outside the scope of deterministic theorem formalization. Six groups of formula and hypothesis discrepancies identified in the preprint are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Exponentiated Inverse Power Lindley Distribution and its Applications*
- **Author(s)**: Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad
- **Source**: [https://arxiv.org/abs/1808.07410](https://arxiv.org/abs/1808.07410) (`arXiv:1808.07410v1`, submitted `2018-08-22`)
- **Copyright**: Copyright © 2018 Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1808_07410/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, derivations, and theorems were translated into Lean 4 declarations with machine-checked proofs, and statement discrepancies in the preprint were repaired and documented in `## Formalization Notes`. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified during the
formalization of Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad, *Exponentiated Inverse Power
Lindley Distribution and its Applications* (`arXiv:1808.07410v1`, submitted
`2018-08-22`, `eipldnew.tex`). Each entry cites the exact compiled
source location, explains the discrepancy under the paper's own standing parameter assumptions
($\alpha, \beta, \theta > 0$ on $z > 0$), lists compiling Lean counterexamples on genuine
`eipldMeasure` / `eipldPDFReal` / `eipldLogLikelihood` objects, and points to the repaired
formalized statement.

---

### 1. Non-integer binomial series divergence in Theorem 1 (Moments)

1. **Exact source location**: `eipldnew.tex`, Section 3, Theorem 1,
   lines 142–166 (eq. (10) at line 163; proof line 149):
   > $\mu_r' = E(Z^r) = (\beta\theta)^{\frac{r}{\alpha}} \sum_{i=0}^{\infty} \binom{\theta - 1}{i} \frac{1}{(\theta(\beta+1))^{i+1}} \left(i + 1 - \frac{r}{\alpha} + \theta\beta\right) \Gamma\left(i + 1 - \frac{r}{\alpha}\right)$
2. **Explanation**: The proof expands $[1 + \frac{\beta}{1+\beta} z^{-\alpha}]^{\theta-1}$ as an
   infinite binomial series over all $z \in (0, \infty)$ and commutes summation with integration.
   However, the binomial series converges only for $\frac{\beta}{1+\beta} z^{-\alpha} < 1$ unless
   $\theta - 1 \in \mathbb{N}$. For any non-integer $\theta > 0$, the resulting series terms satisfy
   $|a_{i+1}/a_i| \sim i / (\theta(\beta + 1)) \to \infty$, so the series diverges. (Line 149 also
   prints $z^a$ in place of $z^\alpha$.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_1808_07410/MomentsEntropy.lean`):
   - `Papers.arxiv_1808_07410.not_summable_eipldMomentTerm_half`: at valid parameters
     $(\alpha, \beta, \theta, r) = (2, 1, 1/2, 1)$ (where $r < \alpha$ holds so $E[Z]$ is finite
     and positive), `eipldMomentTerm 2 1 (1 / 2) 1` is not summable.
   - `Papers.arxiv_1808_07410.integral_rpow_eipldMeasure_half_ne_tsum`: the true first moment differs from
     the formal `tsum` of Theorem 1.
4. **Amended statements**:
   - `Papers.arxiv_1808_07410.integrable_rpow_eipldMeasure_iff`: proves the sharp existence threshold
     $E[|Z|^r] < \infty \iff r < \alpha$ for all $\alpha, \beta, \theta > 0$.
   - `Papers.arxiv_1808_07410.integral_rpow_eipldMeasure_nat_succ` and `integral_rpow_ipldMeasure`: prove
     Theorem 1 as an exact finite sum whenever $\theta = m + 1 \in \mathbb{N}_{\ge 1}$ and $r < \alpha$.

---

### 2. Moment Generating Function existence domain and series failure (Theorem 2)

1. **Exact source location**: `eipldnew.tex`, Section 4, Theorem 2,
   lines 167–197 (series display at lines 170 and 196; integral eqs. (11)–(12)):
   > $M_Z(t) = \sum_{i=0}^{\infty} \sum_{n=0}^{\infty} \frac{t^n}{n!} (\beta\theta)^{\frac{n}{\alpha}} \binom{\theta-1}{i} \frac{1}{(\theta(\beta+1))^{i+1}} \left(i + 1 - \frac{n}{\alpha} + \theta\beta\right)\Gamma\left(i + 1 - \frac{n}{\alpha}\right)$
2. **Explanation**: Because $g_\theta(z) \sim \frac{\alpha\beta^2\theta}{1+\beta} z^{-\alpha-1}$
   as $z \to +\infty$, the integrand $e^{tz} g_\theta(z) \to +\infty$ for every $t > 0$, so the MGF
   does not exist on $(0, \infty)$. Moreover, even for $t < 0$, expanding $e^{tz}$ termwise
   interchanges integration with infinite summation despite $\int_0^\infty z^n g_\theta(z)\,dz = \infty$
   for all $n \ge \alpha$, and the inner terms evaluate $\Gamma(i + 1 - n/\alpha)$ at nonpositive
   integers whenever $n/\alpha \ge i + 1$ is an integer.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1808_07410/MomentsEntropy.lean`):
   - `Papers.arxiv_1808_07410.not_integrable_exp_mul_eipldMeasure`: `z ↦ Real.exp (t * z)` is not
     integrable against `eipldMeasure α β θ` for any $t > 0$.
   - `Papers.arxiv_1808_07410.tsum_eipldMomentTerm_one_neg_one_ne_mgf` and
     `Papers.arxiv_1808_07410.tsum_double_eipldMomentTerm_one_neg_one_ne_mgf`: at
     $(\alpha, \beta, \theta, t) = (1, 1, 1, -1)$, $0 < M_Z(-1) < 1$ whereas every $n \ge 1$ term
     evaluates $\Gamma(1 - n)$ at a nonpositive integer (yielding $1$ in the totalized sum).
4. **Amended statements**: `Papers.arxiv_1808_07410.integrableExpSet_id_eipldMeasure` (proving the exact
   exponential-integrability domain is $(-\infty, 0]$) and `Papers.arxiv_1808_07410.mgf_id_eipldMeasure_zero`
   ($M_Z(0) = 1$).

---

### 3. Rényi entropy integrability threshold, logarithm placement, and series divergence

1. **Exact source location**: `eipldnew.tex`, Section 6, lines
   244–257 (eq. (14) at line 250; final display at line 256):
   > $e(\gamma) = \frac{1}{1-\gamma}\log\left(\frac{\alpha^{\gamma-1}\beta^{2\gamma}\theta^\gamma}{(1+\beta)^\gamma}\right)\sum_{i=0}^{\infty}\sum_{j=0}^{\infty} \binom{\gamma\theta-\gamma}{i}\binom{\gamma}{j}\left(\frac{\beta}{1+\beta}\right)^i \frac{\Gamma(i+j+\gamma+\frac{\gamma-1}{\alpha})}{(\theta\beta\gamma)^{i+j+\gamma+\frac{\gamma-1}{\alpha}}}$
2. **Explanation**:
   - Integrability of $g_\theta(z)^\gamma$ on $(0, \infty)$ holds if and only if
     $\gamma > \frac{1}{\alpha + 1}$ (for instance, at $\alpha = 1, \gamma = 1/2$, $g_\theta(z)^{1/2} \sim C z^{-1}$ is not integrable).
   - Line 256 closes `\log(\dots)` before the double sum rather than enclosing the product
     `prefactor * doubleSum` inside `\log`.
   - As in Theorem 1, the unsplit binomial series over $i$ and $j$ diverge whenever
     $\gamma \notin \mathbb{N}$ or $\gamma(\theta - 1) \notin \mathbb{N}$.
   - Line 245 prints the exponent $\gamma$ outside the integral brackets, and line 250 prints
     $(\alpha\beta^2\gamma/(1+\beta))^\gamma$ and $\exp(-\gamma\beta\alpha/z^\alpha)$ in place of
     $\theta$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1808_07410/MomentsEntropy.lean`):
   - `Papers.arxiv_1808_07410.not_integrable_rpow_eipldPDFReal_half`: non-integrability at
     $(\alpha, \beta, \theta, \gamma) = (1, 1, 1, 1/2)$.
   - `Papers.arxiv_1808_07410.eipldRenyiEntropy_log_outside_ne`: mismatch from the misplaced closing
     parenthesis on line 256 at $(\alpha, \beta, \theta, \gamma) = (1, 1, 1, 2)$.
   - `Papers.arxiv_1808_07410.not_summable_eipldRenyi_nonint_gamma`: divergence of the $j$-series at
     $(\alpha, \beta, \theta, \gamma) = (1, 1, 1, 3/2)$.
4. **Amended statements**: `Papers.arxiv_1808_07410.integrable_rpow_eipldPDFReal_iff` and
   `Papers.arxiv_1808_07410.eipldRenyiEntropy_of_nat_mul` / `eipldRenyiEntropy_nat_succ` (proving the
   exact finite double-sum formula with `\log` enclosing the prefactor times the double sum for
   $\gamma = k \in \mathbb{N}_{\ge 2}$ and $\gamma(\theta - 1) = m \in \mathbb{N}$).

---

### 4. Order-statistic PDF exponential exponent and summation scope

1. **Exact source location**: `eipldnew.tex`, Section 7, lines
   268–274 (unnumbered display at lines 272–273):
   > $g(z)_k = \frac{\alpha\theta\beta^{j+2}n!}{(1+\beta)^{j+1}(k-1)!(n-k)!}\sum_{i=0}^{\infty}\sum_{j=0}^{\infty}(-1)^i\binom{n-k}{i}\binom{\theta i+\theta k-1}{j}\left(\frac{1+z^\alpha}{z^{(j+2)\alpha+1}}\right)e^{-\frac{\theta\beta}{z^\alpha}}$
2. **Explanation**: Multiplying $G(z)^{i + k - 1}$ by $g_\theta(z)$ yields the exponential factor
   $e^{-\theta(i + k)\beta / z^\alpha}$, not $e^{-\theta\beta / z^\alpha}$ (which drops $(i + k)$).
   In addition, lines 272–273 place $\beta^{j+2}/(1+\beta)^{j+1}$ outside $\sum_{j=0}^\infty$, line
   269 prints $g_\theta(z)$ twice, and the $j$-binomial expansion terminates globally on $(0, \infty)$
   when $\theta \in \mathbb{N}_{\ge 1}$. (Lines 215 and 223 in Section 5 also have minor derivation
   typos while eq. (13) and line 225 are exact.)
3. **Compiling Lean counterexample** (`Papers/arxiv_1808_07410/QuantileOrderStat.lean`):
   - `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_paper_formula_ne`: at
     $(\alpha, \beta, \theta, n, k_{\text{paper}}, z) = (1, 1, 1, 2, 2, 1)$ (0-indexed `k = 1 : Fin 2`),
     the true 2nd order-statistic PDF equals $3 e^{-2}$ whereas the line 273 formula with
     $e^{-\theta\beta/z^\alpha}$ equals $3 e^{-1}$.
4. **Amended statements**: `Papers.arxiv_1808_07410.map_orderStatistic_pi_eipldMeasure_eq_withDensity`,
   `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_eq_binomial_sum`, and
   `Papers.arxiv_1808_07410.eipldOrderStatPDFReal_nat_succ_eq_double_sum`.

---

### 5. Omitted $\alpha_1 = \alpha_2$ hypothesis in Theorem 4, reversed MRL inequality, and finite-mean condition

1. **Exact source location**: `eipldnew.tex`, Section 8, line 282
   and Theorem 4 (lines 297–314):
   > (c) Mean residual order $(Y \le_{mlr} Z)$ if $m_Z(z) \le m_Y(z)\;\forall z$.
   > **Theorem 4**: Let $Y \sim \mathrm{EIPLD}(\alpha_1, \beta_1, \theta_1)$ and $Z \sim \mathrm{EIPLD}(\alpha_2, \beta_2, \theta_2)$. If $\beta_1 = \beta_2$ and $\theta_2 \ge \theta_1$ (or if $\beta_2 \ge \beta_1$ and $\theta_1 = \theta_2$) then $(Y \le_{lr} Z)\;\forall z$.
2. **Explanation**:
   - Line 282 prints $m_Z(z) \le m_Y(z)$ (alongside subscript typo `\le_{mlr}` for `\le_{mrl}`),
     reversing the standard mean-residual-life order inequality: under $Y \le_{lr} Z$, $Z$ has the
     larger survival function and larger mean residual life $m_Y(z) \le m_Z(z)$.
   - Theorem 4's statement omits the hypothesis $\alpha_1 = \alpha_2$, which the proof introduces
     only on line 310 ("Setting $\alpha_1 = \alpha_2$"). When $\alpha_1 \ne \alpha_2$ (with
     $\beta_1 = \beta_2$ and $\theta_1 = \theta_2$), $g_Z(z)/g_Y(z)$ is not monotone on $(0, \infty)$.
   - Mean residual life ordering ($Y \le_{mrl} Z$) additionally requires finite first moments, which
     for EIPLD holds if and only if $1 < \alpha$ (see Note 1 and `integrable_id_eipldMeasure_of_one_lt`).
   - Proof line 307 also prints $z^{\alpha_2 + 1}$ instead of $z^{2\alpha_2 + 1}$ in the ratio
     denominator, and lines 312–313 refer to $\frac{d}{dz}(g_Z/g_Y)$ as increasing rather than
     nonnegative.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1808_07410/StochasticOrder.lean`):
   - `Papers.arxiv_1808_07410.not_isLikelihoodRatioDominated_eipld_diff_alpha`: refutes likelihood-ratio
     dominance between `eipldPDFReal 1 1 1` and `eipldPDFReal 2 1 1`.
   - `Papers.arxiv_1808_07410.meanResidualLife_strict_lt_eipld_case1`: for
     $(\alpha, \beta, \theta_1, \theta_2) = (2, 1, 1, 2)$, proves `MrlOrderLe` together with the
     strict inequality `meanResidualLife (eipldMeasure 2 1 1) 0 < meanResidualLife (eipldMeasure 2 1 2) 0`,
     refuting line 282's $m_Z(z) \le m_Y(z)$.
4. **Amended statements**: `Papers.arxiv_1808_07410.eipld_likelihoodRatio_cases`,
   `Papers.arxiv_1808_07410.hazardRateLe_eipldMeasure`,
   `Papers.arxiv_1808_07410.stochOrderLe_eipldMeasure`, and
   `Papers.arxiv_1808_07410.mrlOrderLe_eipldMeasure` (with explicit common $\alpha$, and `1 < α` for
   the mean residual life conclusion).

---

### 6. Score and Hessian derivative typos in Section 9 (Maximum Likelihood Estimation)

1. **Exact source location**: `eipldnew.tex`, Section 9, lines
   323–367:
   - Lines 323–324 omit `+` before $(\theta - 1)\sum_{i=1}^n \log[\dots]$ in $L(\alpha, \beta, \theta \mid z)$.
   - Line 331 prints $\frac{1}{(1 + \beta^2)}$ instead of $\frac{1}{(1 + \beta)^2}$ in
     $\frac{\partial L}{\partial \beta}$.
   - Line 357 prints $-\theta\beta \sum_{i=1}^n z_i^{-\alpha} \log z_i$ instead of
     $-\theta\beta \sum_{i=1}^n z_i^{-\alpha} (\log z_i)^2$ in $\frac{\partial^2 L}{\partial \alpha^2}$.
   - Line 359 prints $(3 + 2\beta(1 + z_i))$ instead of
     $(1 + 2\beta + 2(1 + \beta) z_i^\alpha)$ in $\frac{\partial^2 L}{\partial \beta^2}$.
   - Line 362 prints $-\frac{\beta}{(1+\beta)^3}\sum_{i=1}^n (1/z_i^\alpha)^2$ for
     $\frac{\partial^2 L}{\partial \beta \partial \theta}$ instead of
     $-\sum_{i=1}^n z_i^{-\alpha} + \sum_{i=1}^n \frac{z_i^{-\alpha}}{(1+\beta)^2 (1 + \frac{\beta}{1+\beta} z_i^{-\alpha})}$.
   - Lines 338–353 equate $\Delta$ with both the Hessian matrix (without negation) and the
     variance-covariance matrix $\Delta^{-1}$, and line 367 writes `+` instead of `\pm` in the
     confidence interval bounds. (Also Table 2 line 409 duplicates the GLD values for LD.)
2. **Compiling Lean counterexamples** (`Papers/arxiv_1808_07410/EstimationData.lean`, witnessed on
   the sample `![(2 : ℝ)]` at $(\alpha, \beta, \theta) = (1, 1, 2)$):
   - `Papers.arxiv_1808_07410.eipldScoreBeta_paper_ne`
   - `Papers.arxiv_1808_07410.eipldHessAA_paper_ne`
   - `Papers.arxiv_1808_07410.eipldHessBB_paper_ne`
   - `Papers.arxiv_1808_07410.eipldHessBT_paper_ne`
3. **Amended statements**: `Papers.arxiv_1808_07410.eipldLogLikelihood_eq_expanded`,
   `Papers.arxiv_1808_07410.hasDerivAt_eipldLogLikelihood_beta`,
   `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreAlpha_alpha`,
   `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreBeta_beta`,
   `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreTheta_beta`, and
   `Papers.arxiv_1808_07410.eipldObservedInfo`.

## Mathematical Highlights

1. **EIPLD law, pushforward hierarchy, and reliability measures (`Distributions.lean`)**:
   - Constructs the Lindley, inverse Lindley, inverse power Lindley (IPLD), and exponentiated inverse power Lindley (EIPLD) probability measures directly as `Measure ℝ` via `volume.withDensity`, proving pushforward transformations (`(lindleyMeasure β).map Inv.inv = invLindleyMeasure β` and `(invLindleyMeasure β).map (· ^ α⁻¹) = ipldMeasure α β`), `HasDerivAt` differentiation of the CDF, probability-mass normalization, closed-form CDFs, max-of-i.i.d.-IPLDs (`eipldMeasure_nat_eq_max_ipld`), and special-case reductions (`θ = 1` and `α = θ = 1`).
   - Connects survival, hazard rate, and reversed hazard rate directly to `ProbabilityTheory.survivalFun`, `TauCeti.Probability` hazard reconstruction, and logarithmic derivatives of the CDF and survival function.
2. **Exact moment, MGF, and Rényi entropy domains alongside amended formulas (`MomentsEntropy.lean`)**:
   - Establishes the sharp moment existence threshold `Integrable (· ^ r) (eipldMeasure α β θ) ↔ r < α` for all `α, β, θ > 0`, proves the Theorem 1 finite-sum closed form for positive integer `θ = m + 1` (and `θ = 1` IPLD), and demonstrates why the unsplit binomial series diverges when `θ ∉ ℕ`.
   - Characterizes the exact exponential-integrability domain `integrableExpSet id (eipldMeasure α β θ) = Set.Iic 0` via `TauCeti` heavy-tail theorems and connects differential Rényi entropy `InformationTheory.renyiDiffEntropy` to its sharp `1 / (α + 1) < γ` integrability threshold and repaired closed form.
3. **Closed-form $W_{-1}$ quantile function, inverse-CDF sampling, and order statistics (`QuantileOrderStat.lean`)**:
   - Uses the general lower real branch `Real.lambertWLower` ($W_{-1}$) from `PaperLib.Analysis.SpecialFunctions.LambertLower` to invert the EIPLD CDF explicitly (Theorem 3), proving agreement with `MeasureTheory.Measure.quantile`, the median formula, and inverse-CDF sampling (`HasLaw eipldQuantile (eipldMeasure α β θ) (uniformMeasure 0 1)`).
   - Derives the Lebesgue density `HasPDF` and `withDensity` identity for `TauCeti.orderStatistic` on an i.i.d. EIPLD sample via regularized incomplete beta differentiation, together with the finite binomial sum and repaired integer-`θ` double-sum expansion.
4. **Likelihood-ratio dominance and survival-order hierarchy (`StochasticOrder.lean`)**:
   - Under `α₁ = α₂`, proves `IsLikelihoodRatioDominated` for both parameter regimes (`β₁ = β₂, θ₁ ≤ θ₂` and `β₁ ≤ β₂, θ₁ = θ₂`) and deduces `HazardRateLe`, `StochOrderLe`, pointwise hazard ordering, and (for `1 < α`) `MrlOrderLe` via `PaperLib.Statistics.Survival.LikelihoodRatio`.
5. **Maximum likelihood derivatives, observed Fisher matrix, and Table 1–3 verification (`EstimationData.lean`)**:
   - Computes exact `HasDerivAt` first and second partial derivatives of `eipldLogLikelihood`, proves mixed-partial symmetry and symmetry of `eipldObservedInfo`, formalizes all 40 active repair times from Table 1, and proves rigorous bounds `-log L ∈ (89.44, 89.47)`, `AIC ∈ (184.88, 184.94)`, and `BIC ∈ (189.94, 190.01)` verifying EIPLD's improvement over all six competing Table 2 models.

## Source-to-Lean Correspondence

| Paper Item (`arXiv:1808.07410v1`) | Primary Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Lindley, Inverse Lindley eq. (1), IPLD eq. (2) (lines 60–74) | `Distributions.lean` | `lindleyMeasure`, `invLindleyMeasure`, `invLindleyMeasure_eq_map_lindleyMeasure`, `ipldMeasure`, `ipldMeasure_eq_map_invLindleyMeasure` |
| Sec. 1, EIPLD eqs. (3)–(4) & Special Cases 1–2 (lines 76–92) | `Distributions.lean` | `eipldCDFReal`, `eipldPDFReal`, `eipldMeasure`, `hasDerivAt_eipldCDFReal`, `isProbabilityMeasure_eipldMeasure`, `cdf_eipldMeasure_eq`, `eipldMeasure_nat_eq_max_ipld`, `eipldMeasure_one`, `eipldMeasure_one_one` |
| Sec. 2, Reliability measures eqs. (5)–(7) (lines 94–112) | `Distributions.lean` | `eipldSurvival`, `eipldSurvival_eq_survivalFun`, `eipldHazard`, `integral_eipldHazard_eq`, `eipldReversedHazard`, `hasDerivAt_log_eipldCDFReal` |
| Sec. 3, Thm. 1 Moments & `θ = 1` case (lines 140–166) | `MomentsEntropy.lean` | `integrable_rpow_eipldMeasure_iff`, `eipldMomentTerm`, `integral_rpow_eipldMeasure_nat_succ`, `integral_rpow_ipldMeasure`, `not_summable_eipldMomentTerm_half` |
| Sec. 4, Thm. 2 Moment Generating Function (lines 167–197) | `MomentsEntropy.lean` | `integrableExpSet_id_eipldMeasure`, `not_integrable_exp_mul_eipldMeasure`, `mgf_id_eipldMeasure_zero`, `tsum_eipldMomentTerm_one_neg_one_ne_mgf` |
| Sec. 5, Thm. 3 Quantile Function & Median (lines 202–235) | `QuantileOrderStat.lean` | `eipldQuantile`, `eipldCDFReal_eipldQuantile`, `eipldQuantile_eipldCDFReal`, `quantile_eipldMeasure_eq`, `eipldMedian_eq` |
| Sec. 6, Rényi Entropy (lines 236–257) | `MomentsEntropy.lean` | `eipldRenyiEntropy`, `integrable_rpow_eipldPDFReal_iff`, `eipldRenyiEntropy_of_nat_mul`, `eipldRenyiEntropy_nat_succ`, `eipldRenyiEntropy_log_outside_ne` |
| Sec. 7, Order Statistics (lines 259–274) | `QuantileOrderStat.lean` | `eipldOrderStatPDFReal`, `map_orderStatistic_pi_eipldMeasure_eq_withDensity`, `hasPDF_orderStatistic_iid_eipldMeasure`, `eipldOrderStatPDFReal_eq_binomial_sum`, `eipldOrderStatPDFReal_nat_succ_eq_double_sum` |
| Sec. 8, Thm. 4 Stochastic Ordering (lines 276–315) | `StochasticOrder.lean` | `isLikelihoodRatioDominated_eipld_case1`, `isLikelihoodRatioDominated_eipld_case2`, `eipld_likelihoodRatio_cases`, `hazardRateLe_eipldMeasure`, `stochOrderLe_eipldMeasure`, `eipldHazard_le_of_order`, `mrlOrderLe_eipldMeasure` |
| Sec. 9, Maximum Likelihood Estimation (lines 320–368) | `EstimationData.lean` | `eipldLikelihood`, `eipldLogLikelihood`, `eipldScoreAlpha`, `eipldScoreBeta`, `eipldScoreTheta`, `eipldHessianMatrix`, `eipldObservedInfo`, `asympCILower`, `asympCIUpper` |
| Sec. 10, Data Analysis & Tables 1–3 (lines 370–431) | `EstimationData.lean` | `transceiverRepairTimes`, `aic`, `bic`, `neg_eipldLogLikelihood_table1_bounds`, `aic_eipld_table1_bounds`, `bic_eipld_table1_bounds`, `aic_eipld_lt_competitors`, `bic_eipld_lt_competitors` |
| Sec. 11, Inverse-CDF Simulation Law (lines 433–434) | `QuantileOrderStat.lean` | `hasLaw_eipldQuantile_uniformMeasure`, `hasLaw_eipldQuantile_of_hasLaw_uniformMeasure` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1808_07410/Distributions.lean` | 999 |
| `Papers/arxiv_1808_07410/MomentsEntropy.lean` | 1,005 |
| `Papers/arxiv_1808_07410/QuantileOrderStat.lean` | 823 |
| `Papers/arxiv_1808_07410/StochasticOrder.lean` | 529 |
| `Papers/arxiv_1808_07410/EstimationData.lean` | 1,435 |
