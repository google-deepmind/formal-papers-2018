# The Hlawka Zeta Function as a Respectable Object (`arXiv:1810.00382v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Montoro's preprint *The Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v2`, 2018-09-30; written under the advisement of Joseph Hundley as an undergraduate honors thesis at SUNY Buffalo).

## Formalization Notes

The notes below record statement discrepancies and formalization conventions found while formalizing the compiled manuscript `HlawkaZetaFunction.tex` (`arXiv:1810.00382v2`, 2018-09-30) by Michael Montoro. Every discrepancy below is verified by a compiling Lean counterexample theorem under the paper's standing assumptions, alongside the corresponding amended statement proved under standard Lean axioms.

### 1. Point-Count Formula Contour Orientation and Abscissa (Section 2, Corollary 11)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 2, Corollary 11 (lines 283–287; the same contour limits also appear in Section 4, lines 449–450).
- **Note**: The final displayed equation writes
  $$A'(x) = \frac{1}{2\pi i}\int_{\sigma - i\infty}^{\sigma + i\infty}\left(\sum_{n=1}^{\infty}\frac{a_k}{t_k^{s}}\right)x^{s}\,\frac{ds}{s} = \frac{1}{2\pi i}\int_{2\sigma + i\infty}^{2\sigma - i\infty} Z_r(s) x^{2s}\,\frac{ds}{s} \qquad (\sigma > 1).$$
  This contains two sign/domain discrepancies:
  1. **Reversed vertical contour**: the rightmost integral runs from $2\sigma + i\infty$ down to $2\sigma - i\infty$, which negates the upward contour integral $\int_{\sigma - i\infty}^{\sigma + i\infty} Z_r(s) x^{2s}\,\frac{ds}{s}$ (after substituting $s \mapsto 2s$ from $\mathrm{Re}(s) = 2\sigma$).
  2. **Unshifted abscissa of convergence**: $Z_r(s) = \sum_k a_k t_k^{-2s}$ converges absolutely for $\mathrm{Re}(s) > 1$, so the unscaled $t$-Dirichlet series $\sum_k a_k t_k^{-s}$ requires $\sigma > 2$ rather than $\sigma > 1$, and diverges for $1 < \sigma \le 2$.
- **Counterexamples**:
  - `Papers.arxiv_1810_00382.pointCount_erratum_reversed_contour_ne` ([`PerronPointCount.lean`](Papers/arxiv_1810_00382/PerronPointCount.lean)) shows that for the unit circle $r \equiv 1$, $x = 1$, and $\sigma = 3/2$, the half-weighted count is $A'(1) = 2$ while the reversed integral converges to $-2 \ne 2$.
  - `Papers.arxiv_1810_00382.pointCount_erratum_abscissa_not_summable` ([`PerronPointCount.lean`](Papers/arxiv_1810_00382/PerronPointCount.lean)) shows that for the unit circle at $s = 3/2$ ($\mathrm{Re}(s) > 1$), $\sum_k a_k t_k^{-3/2}$ is not summable.
- **Formalized statement**: [`Papers.arxiv_1810_00382.pointCount_perron_hlawkaZeta`](Papers/arxiv_1810_00382/PerronPointCount.lean) and [`Papers.arxiv_1810_00382.pointCount_perron_tDirichletSeries`](Papers/arxiv_1810_00382/PerronPointCount.lean) state the upward integral $\frac{1}{2\pi}\int_{-T}^T \cdots$ with $\sigma > 1$ for $Z_r(s)$ and $\sigma > 2$ for $\sum_k a_k t_k^{-s}$.

### 2. Cosine-Series Normalization Factor (Section 3)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 3 (lines 417–426).
- **Note**: Line 419 defines the cosine coefficient of an even function $r$ by $\widetilde{r}(q) = \frac{1}{2\pi}\int_0^{2\pi} r(\theta)\cos(q\theta)\,d\theta$, while simultaneously stating $r(\theta) = \sum_{q=0}^\infty \widetilde{r}(q)\cos(q\theta)$ (line 417) and $\widehat{r}(q) = \widetilde{r}(|q|)/2$ for $q \ne 0$ (line 424). Because $r$ is even, $\frac{1}{2\pi}\int_0^{2\pi} r(\theta)\cos(q\theta)\,d\theta$ already equals the exponential Fourier coefficient $\widehat{r}(q)$, so the true cosine coefficient satisfying $r(\theta) = \widetilde{r}(0) + \sum_{q=1}^\infty \widetilde{r}(q)\cos(q\theta)$ and $\widehat{r}(q) = \widetilde{r}(|q|)/2$ for $q \ne 0$ carries an extra factor of $2$ for $q \ge 1$, i.e., $\widetilde{r}(q) = \frac{1}{\pi}\int_0^{2\pi} r(\theta)\cos(q\theta)\,d\theta$.
- **Counterexample**: [`Papers.arxiv_1810_00382.cosineCoeff_erratum_factor_two`](Papers/arxiv_1810_00382/EisensteinFormula.lean) ([`EisensteinFormula.lean`](Papers/arxiv_1810_00382/EisensteinFormula.lean)) checks $r(\theta) = 2 + \cos\theta$: $\widehat{r}(1) = 1/2$ and the literal integral at line 419 also equals $1/2 \ne 2\widehat{r}(1)$, while the literal series at $\theta = 0$ sums to $5/2 \ne 3 = r(0)$.
- **Formalized statement**: [`Papers.arxiv_1810_00382.cosineSeriesCoeff`](Papers/arxiv_1810_00382/EisensteinFormula.lean) and [`Papers.arxiv_1810_00382.hlawkaZeta_eq_eisenstein_even`](Papers/arxiv_1810_00382/EisensteinFormula.lean) formalize the factor-$2$ normalization for $q \ge 1$.

### 3. Doubled $q = 0$ Term in Simplified Even Eisenstein Formulas (Section 4, Corollary 23; Section 5)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 4, Corollary 23, Eq. (6) (line 563; repeated for ellipses in Section 5, line 822).
- **Note**: Both displays write the sum starting at $q = 0$ instead of $q = 1$:
  $$\widetilde{r^{2s}}(0)(E^\sharp.f_0)(I, s) + \frac{1}{2}\sum_{q=0}^\infty \widetilde{r^{2s}}(4q)\bigl((E^\sharp.f_{4q})(I, s) + (E^\sharp.f_{-4q})(I, s)\bigr).$$
  Since the $q = 0$ summand inside $\frac{1}{2}\sum_{q=0}^\infty$ evaluates to $\frac{1}{2}\widetilde{r^{2s}}(0)\cdot 2(E^\sharp.f_0)(I, s) = \widetilde{r^{2s}}(0)(E^\sharp.f_0)(I, s)$, starting the sum at $q = 0$ counts the constant mode twice (as compared with Corollary 17 at line 430, which correctly begins at $q = 1$).
- **Counterexample**: [`Papers.arxiv_1810_00382.simplified_even_erratum_zero_index`](Papers/arxiv_1810_00382/EisensteinFormula.lean) ([`EisensteinFormula.lean`](Papers/arxiv_1810_00382/EisensteinFormula.lean)) evaluates the printed right-hand side for the unit circle at $s = 2$, proving it equals $2 Z_1(2) \ne Z_1(2)$ since $\mathrm{Re}(Z_1(2)) \ge 4$.
- **Formalized statement**: [`Papers.arxiv_1810_00382.hlawkaZeta_eq_eisenstein_simplified_even`](Papers/arxiv_1810_00382/EisensteinFormula.lean) and [`Papers.arxiv_1810_00382.hlawkaZeta_ellipseRadius_eq_eisenstein`](Papers/arxiv_1810_00382/Ellipses.lean) start the summation at $q \ge 1$.

### 4. Rotation Angle Map and Non-Trivial Rotation Action (Section 4)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 4 (line 650).
- **Note**: For $\kappa_\varphi = \begin{pmatrix} \cos\varphi & \sin\varphi \\ -\sin\varphi & \cos\varphi \end{pmatrix}$ and $(g \cdot r)(\theta_g(\varphi)) = |g X(r(\varphi), \varphi)|$ (Proposition 28, line 637), line 650 writes $\theta_{\kappa_\varphi}(\theta) = \theta + \varphi$ and $\kappa_\varphi \cdot r = r$. In fact, $\kappa_\varphi \begin{pmatrix}\cos\theta \\ \sin\theta\end{pmatrix} = \begin{pmatrix}\cos(\theta - \varphi) \\ \sin(\theta - \varphi)\end{pmatrix}$, so $\theta_{\kappa_\varphi}(\theta) = \theta - \varphi$ and $(\kappa_\varphi \cdot r)(\theta) = r(\theta + \varphi) = r_\varphi(\theta)$ (agreeing with line 594), which moves non-constant profiles $r$.
- **Counterexample**: [`Papers.arxiv_1810_00382.rotGL_erratum_nonconst`](Papers/arxiv_1810_00382/GroupActionAndFE.lean) ([`GroupActionAndFE.lean`](Papers/arxiv_1810_00382/GroupActionAndFE.lean)) exhibits $r(\theta) = 2 + \cos\theta$ and $\varphi = \pi/2$, proving $\theta_{\kappa_{\pi/2}}(0) = -\pi/2 \ne \pi/2$ and $(\kappa_{\pi/2} \cdot r)(0) = 2 \ne 3 = r(0)$.
- **Formalized statement**: [`Papers.arxiv_1810_00382.gl2AngleMap_rotGL`](Papers/arxiv_1810_00382/GroupActionAndFE.lean) and [`Papers.arxiv_1810_00382.gl2ActRadius_rotGL`](Papers/arxiv_1810_00382/GroupActionAndFE.lean).

### 5. General-Dimension Epstein Zeta Functional Equation Exponent (Section 5)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 5 (line 788).
- **Note**: For a positive-definite $n \times n$ symmetric matrix $u$, line 788 states the functional equation of [Taylor 1940] as
  $$\pi^{-s}\Gamma(s)\mathcal{E}(u, s) = \pi^{-(1 - s)}\Gamma(1 - s)\det(u)^{-1/2}\mathcal{E}(u^{-1}, n/2 - s).$$
  The completed prefactor on the right-hand side should be $\pi^{-(n/2 - s)}\Gamma(n/2 - s)$ rather than $\pi^{-(1 - s)}\Gamma(1 - s)$; the two coincide only when $n = 2$.
- **Counterexample**: [`Papers.arxiv_1810_00382.epstein_fe_dim_erratum`](Papers/arxiv_1810_00382/Ellipses.lean) ([`Ellipses.lean`](Papers/arxiv_1810_00382/Ellipses.lean)) takes $n = 4$, $u = I_4$, and the pole-free point $s = 5/2$ (away from all poles of $\Gamma$ and $\mathcal{E}(I_4, \cdot)$ on both sides, with $n/2 - s = -1/2$ and $1 - s = -3/2$): the left-hand side $\pi^{-5/2}\Gamma(5/2)\mathcal{E}(I_4, 5/2)$ has strictly positive real part, whereas substituting $\pi^{-(1-s)}\Gamma(1-s) = \pi^{3/2}\Gamma(-3/2)$ for the genuine factor $\pi^{1/2}\Gamma(-1/2)$ multiplies the value by $-\frac{2}{3}\pi$, yielding a strictly negative real part.
- **Formalized statement**: `Matrix.epsteinZetaCont_functional_equation` in [`PaperLib/NumberTheory/ModularForms/EpsteinZeta.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ModularForms/EpsteinZeta.lean) proves the functional equation with $\pi^{-(n/2 - s)}\Gamma(n/2 - s)$ for all dimensions $n \ge 1$.

### 6. Determinant Factor in Eq. (8) for Ellipses (Section 5)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 5, Eq. (8) (line 791).
- **Note**: For $g_e = \kappa_{-\varphi}\begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix}$ and quadratic matrix $u = (g_e^{-1})^\top g_e^{-1}$, one has $\det(u) = (ab)^{-2}$ and hence $\det(u)^{-1/2} = ab$, whereas Eq. (8) prints $(ab)^{-1/2}$ on the right-hand side.
- **Counterexample**: [`Papers.arxiv_1810_00382.ellipse_eq8_erratum_det_factor`](Papers/arxiv_1810_00382/Ellipses.lean) ([`Ellipses.lean`](Papers/arxiv_1810_00382/Ellipses.lean)) shows at $a = 2, b = 1, \varphi = 0, s = 3/2$ that $\pi^{-3/2}\Gamma(3/2) Z_{r_e}(3/2) > 0$ equals $2$ times the normalized dual factor, not $2^{-1/2}$ times it.
- **Formalized statement**: [`Papers.arxiv_1810_00382.ellipseZetaCont_functional_equation`](Papers/arxiv_1810_00382/Ellipses.lean) establishes Eq. (8) with the exact determinant factor $ab$.

### 7. Ellipse Polar Radius Prefactor (Section 5)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 5 (line 800).
- **Note**: From the Cartan factorization $g_e = b\,\kappa_{-\varphi}\begin{pmatrix} a/b & 0 \\ 0 & 1 \end{pmatrix}$, acting on the unit circle $r \equiv 1$ scales the profile by $b \cdot (a/b) = a$, yielding
  $$(g_e \cdot 1)(\theta) = a\left(\left(\frac{a}{b}\right)^2 + \left(1 - \left(\frac{a}{b}\right)^2\right)\cos^2(\theta - \varphi)\right)^{-1/2}.$$
  Line 800 instead prints the leading prefactor as $ab$ (the following sentence at line 801 writes `"the constant a"`).
- **Counterexample**: [`Papers.arxiv_1810_00382.ellipse_polar_erratum_prefactor`](Papers/arxiv_1810_00382/Ellipses.lean) ([`Ellipses.lean`](Papers/arxiv_1810_00382/Ellipses.lean)) verifies at $a = 3, b = 2, \varphi = 0, \theta = 0$ that $(g_e \cdot 1)(0) = 3 \ne 3 \cdot 2$.
- **Formalized statement**: [`Papers.arxiv_1810_00382.ellipseRadius_eq_polar`](Papers/arxiv_1810_00382/Ellipses.lean).

### 8. Binomial-to-Gamma Formula, Eq. (9), and Theorem 35 / Eq. (10) (Section 5)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 5: line 807, lines 812–820 (Eq. (9)), and lines 830–837 (Theorem 35 / Eq. (10)).
- **Discrepancies**:
  1. **Extended binomial-to-Gamma identity (line 807)**: prints $\binom{r}{k} = \frac{\Gamma(r + k)}{k!\,\Gamma(r)}$ instead of $\frac{\Gamma(r + 1)}{k!\,\Gamma(r - k + 1)}$ (or $\binom{-s}{k} = (-1)^k \frac{\Gamma(s + k)}{k!\,\Gamma(s)}$).
  2. **Eq. (9) Gamma-series representation (line 819)**: besides repeating the $(ab)^{2s}$ vs $a^{2s}$ prefactor on the middle sum, dropping $(ab)^{2s}$ on the RHS, and writing $k > 2q$ instead of $k \ge 2q$ in the middle sum, the printed Gamma series
     $$c^{-s}\sum_{j=0}^\infty \binom{2j+4q}{j}\frac{d^{j+2q}\Gamma(j+2q-s)}{2^{2q-1} c^{j+2q}\Gamma(-s)}(1/2)^j$$
     drops $(j + 2q)!$ in the denominator, writes $2^{2q-1} (1/2)^j$ in place of $\frac{1}{2^{4q-1} 4^j}$ (since $2^{2k-1} = 2^{4q-1} 4^j$ for $k = j + 2q$), and uses $\Gamma(j + 2q - s)/\Gamma(-s)$ instead of $(-1)^{j+2q}\Gamma(s + j + 2q)/\Gamma(s)$. Without $(j + 2q)!$ and $4^j$, the printed series diverges in norm to $\infty$. (Minor algebraic slips also appear at lines 812–813: $(e^{i\theta} + e^{-i\theta})^k$ vs $(e^{i\theta} + e^{-i\theta})^{2k}$ and $i = k - 2q > 0$ vs $\ge 0$.)
  3. **Theorem 35 / Eq. (10) (lines 830–837)**: repeats the divergent Eq. (9) series, leaves the Epstein functional-equation factors $\pi^{-s}\Gamma(s)$ and $\pi^{-(1-s)}\Gamma(1-s)$ uncancelled across the sides, and writes the scaling $(ab)^{2s}$ vs $(ab)^{2s - 3/2}$, whereas the true ${}_2F_1$ Euler transformation gives
     $$\frac{\Gamma(s)^2}{\Gamma(s+2q)\Gamma(s-2q)}\,a^{2s}\,\widetilde{E_{\mathrm{base}}(c, s)}(4q) = a b^{2s - 1}\,\widetilde{E_{\mathrm{base}}(c, 1 - s)}(4q)$$
     (equivalently $\frac{\Gamma(s)^2}{\Gamma(s+2q)\Gamma(s-2q)}\,c^{s - 1/2}\,\widetilde{E_{\mathrm{base}}(c, s)}(4q) = \widetilde{E_{\mathrm{base}}(c, 1-s)}(4q)$, where $c = (a/b)^2$).
- **Counterexamples**:
  - [`Papers.arxiv_1810_00382.binom_gamma_erratum_ne`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean) ([`EllipseHypergeometric.lean`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean)) verifies at $r = 1/2, k = 2$ that $\binom{1/2}{2} = -1/8 \ne 3/8 = \frac{\Gamma(5/2)}{2!\,\Gamma(1/2)}$.
  - [`Papers.arxiv_1810_00382.ellipse_fourier_rhs_diverges`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean) proves at $a = 2, b = 1, q = 1, s = 3/2$ that the norms of the printed Eq. (9) summands diverge to $+\infty$ and the series is not summable.
  - [`Papers.arxiv_1810_00382.ellipse_thm35_erratum_factor_ne`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean) proves at $a = 2, b = 1, q = 1, s = 1/2$ that the $4$-th cosine coefficient has positive real part and $\Gamma(1/2)^2 / (\Gamma(5/2)\Gamma(-3/2)) = 1$, while the printed prefactors disagree ($2 \ne 2^{-1/2}$).
- **Amended statements**: [`Papers.arxiv_1810_00382.ringChoose_neg_eq_Gamma`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean), [`Papers.arxiv_1810_00382.cosineSeriesCoeff_ellipseBasePower_eq_tsum`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean), [`Papers.arxiv_1810_00382.cosineSeriesCoeff_ellipseBasePower_eq_Gamma_tsum`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean), [`Papers.arxiv_1810_00382.ellipse_fourier_functional_equation`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean), [`Papers.arxiv_1810_00382.ellipse_fourier_functional_equation_axes`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean), and [`Papers.arxiv_1810_00382.ellipse_fourier_series_functional_equation`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean).

### 9. Odd Shape Boundary Segment $L_6$ Domain Typo (Section 6)

- **Compiled location**: `HlawkaZetaFunction.tex`, Section 6 (line 944).
- **Note**: Segment $L_6$ of the 7-edge odd shape $O$ is written as
  $$L_6 = \{(x, y) \in \mathbb{R}^2 \mid 1 \le x \le 0,\; y = x - 1\},$$
  whose printed condition $1 \le x \le 0$ defines the empty set. Replacing $1 \le x \le 0$ by $1 \le x \le 2$ connects $(1, 0) \in L_7$ to $(2, 1) \in L_5$ and closes the boundary of $O$.
- **Counterexample**: [`Papers.arxiv_1810_00382.oddShape_L6_literal_empty`](Papers/arxiv_1810_00382/OddShape.lean) ([`OddShape.lean`](Papers/arxiv_1810_00382/OddShape.lean)) verifies `{p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = p.1 - 1} = ∅`.
- **Amended statements**: [`Papers.arxiv_1810_00382.frontier_starDomain_oddShapeRadius`](Papers/arxiv_1810_00382/OddShape.lean) and [`Papers.arxiv_1810_00382.hlawkaZeta_oddShapeRadius_eq_square`](Papers/arxiv_1810_00382/OddShape.lean) establish the closed 7-edge polygon boundary and the identity $Z(O, s) = Z(Q, s) = 8\zeta(2s - 1)$ with the corrected interval $1 \le x \le 2$.

### Formalization Conventions

- **Sequence indexing**: `tSeq` and `aSeq` are $0$-based ($k : \mathbb{N}$, so $t_0 < t_1 < \dots$ and the square / odd shape satisfy $t_k = k + 1$, $a_k = 8(k + 1)$) rather than $1$-based ($k \ge 1$).
- **Origin exclusion in Corollary 11 (Section 2, line 284)**: Since $Z_r(s)$ sums over nonzero lattice points $(m, n) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$, the summatory function $A(x) = \sum_{t_k \le x} a_k$ counts nonzero lattice points in $xD$, i.e., $|\mathbb{Z}^2 \cap xD| - 1$; both formulations are proved in `tSummatory_hlawkaZeta_eq_card` and `tSummatory_hlawkaZeta_eq_card_sub_one` ([`PerronPointCount.lean`](Papers/arxiv_1810_00382/PerronPointCount.lean)).
- **Local regularity in Lemma 8 (Section 2, lines 243–249)**: The manuscript invokes Titchmarsh's Mellin inversion formula at jump discontinuities without stating a local regularity hypothesis. In [`MellinInversion.lean`](Papers/arxiv_1810_00382/MellinInversion.lean) (re-exported by [`PerronPointCount.lean`](Papers/arxiv_1810_00382/PerronPointCount.lean)), `tendsto_truncatedMellinInv_mellin_dini`, `tendsto_truncatedMellinInv_mellin_jumpMidpoint`, and `tendsto_truncatedMellinInv_mellin_of_eventually_const` establish convergence of the truncated symmetric Mellin inversion integral to the jump midpoint `(lminus + lplus) / 2` (`jumpMidpoint ϕ y`) under the classical one-sided Dini integrability condition on `(0, δ)` (applied directly to `dirichletSummatory` at positive integers in `tendsto_truncatedMellinInv_mellin_dirichletSummatory_natCast`), alongside the continuous case `mellinInv_mellin_continuousAt` / `tendsto_truncatedMellinInv_mellin`.
- **Meromorphic continuation hypothesis in Proposition 38 (Section 6, line 890)**: Landau's theorem for Dirichlet series with nonnegative coefficients unconditionally gives a singularity at the abscissa $s = 1$, formalized unconditionally via real-axis blowup (`hlawkaZeta_tendsto_atTop_nhdsGT_one`) and non-differentiability (`not_differentiableAt_one_of_eq_hlawkaZeta`). To conclude specifically that $s = 1$ is a pole (`meromorphicOrderAt F 1 < 0`), `hlawkaZeta_meromorphicOrderAt_one_lt_zero` ([`SquareNoFE.lean`](Papers/arxiv_1810_00382/SquareNoFE.lean)) assumes `MeromorphicAt F 1` for a meromorphic continuation `F` agreeing with `hlawkaZeta r` on $\mathrm{Re}(s) > 1$ (matching the hypothesis available in Theorem 36).
- **Zero-freeness in Theorem 36 (Section 6, lines 865, 912–932)**: The manuscript mentions in Theorem 36's proof (citing [Hardy–Riesz]) that $Z_{r^\ast}(s)$ has finitely many zeros in $\mathrm{Re}(s) \ge 1$. In Lean, `square_no_regular_functional_equation` requires only a meromorphic continuation `F` of `hlawkaZeta r_star` to $\mathbb{C}$ (without assuming finitely many zeros in $\mathrm{Re}(s) \ge 1$), since `exists_hlawkaZeta_ne_zero_of_re_gt` unconditionally proves zero-freeness of `hlawkaZeta r_star` on a right half-plane $\mathrm{Re}(s) > \sigma_0$.

## Source & Attribution

- **Title**: *The Hlawka Zeta Function as a Respectable Object*
- **Author(s)**: Michael Montoro (advised by Joseph Hundley)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1810.00382v2 (`arXiv:1810.00382v2`, 2018-09-30); arXiv math.NT (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, constructions, lemmas, propositions, theorems, and corollaries in the compiled manuscript `HlawkaZetaFunction.tex` (`arXiv:1810.00382v2`, Sections 1–7) are formalized and proved in Lean 4 strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Open conjectures**: The preprint poses two open conjectures — Conjecture 30 (Section 4, characterization of the $\mathrm{GL}(2, \mathbb{R})$ stabilizer of $Z_r(s)$) and Conjecture 41 (Section 7, $\mathrm{GL}(2, \mathbb{R})$-orbit rigidity for $C^1$ radial profiles). Both are formalized as named `Prop` definitions (`Papers.arxiv_1810_00382.gl2StabilizerConjecture` and `Papers.arxiv_1810_00382.c1OrbitConjecture`) rather than claimed or assumed as theorems.
- **Source discrepancies**: Nine statement discrepancies in `arXiv:1810.00382v2` (contour orientation/abscissa in Corollary 11, cosine normalization in Section 3, $q = 0$ lower index in Corollary 23 / Eq. (6), rotation sign and action in Section 4, general-dimension Epstein functional equation exponent, Eq. (8) determinant factor, ellipse polar prefactor, binomial-to-Gamma/Eq. (9)/Theorem 35 (Eq. (10)) factors in Section 5, and the literal domain inequality on segment $L_6$ of the odd polygon in Section 6) are documented in `## Formalization Notes`, each backed by a compiling Lean counterexample theorem and a repaired proved theorem. (Note also that line 136 of `HlawkaZetaFunction.tex` contains the title typo *"Objecct"*, standardized to *"Object"* in the arXiv metadata.)

## Module Map

| Module | Paper Section(s) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Basic`](Papers/arxiv_1810_00382/Basic.lean) | Section 1 | `starDomain`, `rayParam`, `hlawkaZeta`, `no_accPt_rayParamRange`, `least_and_orderIso_of_no_accPt_Ici`, `tSeq`, `aSeq`, `hlawkaZeta_eq_tDirichletSeries`, `summable_hlawkaZeta` |
| [`MellinInversion`](Papers/arxiv_1810_00382/MellinInversion.lean) | Section 2 (Def 7, Lemma 8) | `mellinInv_mellin_continuousAt`, `tendsto_truncatedMellinInv_mellin`, `signDiscontinuity`, `jumpMidpoint`, `jumpMidpoint_eq_avg`, `tendsto_truncatedMellinInv_mellin_dini`, `tendsto_truncatedMellinInv_mellin_jumpMidpoint`, `tendsto_truncatedMellinInv_mellin_of_eventually_const` |
| [`PerronPointCount`](Papers/arxiv_1810_00382/PerronPointCount.lean) | Section 2 | `perron_classical`, `jumpMidpoint_dirichletSummatory_natCast`, `tendsto_truncatedMellinInv_mellin_dirichletSummatory_natCast`, `mellin_tSummatory`, `perron_tDirichletSeries`, `tSummatory_hlawkaZeta_eq_card`, `quadraticGrowth_hlawkaZeta`, `summable_tDirichletSeries_hlawkaZeta_iff`, `pointCount_perron_hlawkaZeta`, `pointCount_erratum_*` |
| [`EisensteinFormula`](Papers/arxiv_1810_00382/EisensteinFormula.lean) | Sections 3 & 4 (part 1) | `gammaInftyGL`, `realAnalyticCharGLQuot`, `realAnalyticEisensteinOne_one_eq_coprime_tsum`, `hlawkaZeta_eq_eisenstein_preliminary`, `cosineSeriesCoeff`, `hlawkaZeta_eq_eisenstein_even`, `hlawkaZeta_scaleRadius`, `circleHlawkaZetaCont_functional_equation`, `sharpRealAnalyticEisensteinOne_eq_zero_of_odd`, `sharpRealAnalyticEisensteinOne_eq_zero_of_emod_four_eq_two`, `hlawkaZeta_eq_eisenstein_simplified`, `hlawkaZeta_eq_eisenstein_simplified_even`, `hlawkaZeta_rotateRadius_quarterTurn` |
| [`GroupActionAndFE`](Papers/arxiv_1810_00382/GroupActionAndFE.lean) | Sections 4 (part 2) & 7 | `polarHomeomorph`, `gl2AngleDiffeomorph`, `gl2AngleMap_comp`, `gl2ActRadius`, `instMulActionGL2Radius`, `cartan_decomposition_GLPos`, `cartan_doubleCoset_GL`, `eisensteinFullParabolic_eq_realAnalyticEisenstein`, `sharpEisenstein_functional_equation`, `gl2StabilizerConjecture`, `c1OrbitConjecture`, `rotGL_erratum_nonconst` |
| [`Ellipses`](Papers/arxiv_1810_00382/Ellipses.lean) | Section 5 (part 1) | `ellipseGL`, `ellipseMatrix`, `ellipseRadius_eq_polar`, `hlawkaZeta_ellipseRadius`, `ellipseZetaCont_functional_equation`, `hlawkaZeta_ellipseRadius_eq_eisenstein`, `epstein_fe_dim_erratum`, `ellipse_eq8_erratum_det_factor`, `ellipse_polar_erratum_prefactor` |
| [`EllipseHypergeometric`](Papers/arxiv_1810_00382/EllipseHypergeometric.lean) | Section 5 (part 2) | `ellipseBasePower`, `cosineSeriesCoeff_ellipseBasePower_eq_tsum`, `ringChoose_neg_eq_Gamma`, `cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric`, `hypergeometric_ellipse_betaIntegral`, `hypergeometric_ellipse_euler_transform`, `ellipse_fourier_functional_equation`, `ellipse_fourier_functional_equation_axes`, `ellipse_fourier_series_functional_equation`, `binom_gamma_erratum_ne`, `ellipse_fourier_rhs_diverges`, `ellipse_thm35_erratum_factor_ne` |
| [`SquareNoFE`](Papers/arxiv_1810_00382/SquareNoFE.lean) | Section 6 (part 1) | `squareRadius`, `hlawkaZeta_squareRadius`, `completedSquareZeta_three_halves_sub`, `hlawkaZeta_abscissa_limit`, `hlawkaZeta_converges_iff`, `hlawkaZeta_meromorphicOrderAt_one_lt_zero`, `exists_infinitely_many_int_of_half_add_int_mem`, `square_no_regular_functional_equation` |
| [`OddShape`](Papers/arxiv_1810_00382/OddShape.lean) | Section 6 (part 2) | `oddGauge`, `oddShapeRadius`, `frontier_starDomain_oddShapeRadius`, `tSeq_oddShapeRadius`, `aSeq_oddShapeRadius`, `hlawkaZeta_oddShapeRadius_eq_square`, `oddShape_not_gl2_orbit_square`, `oddShape_not_gl2_orbit_radius`, `oddShape_L6_literal_empty` |

## Reusable Library Modules

The paper-independent analytic and number-theoretic foundations developed for this formalization are placed in `PaperLib/`:

- `PaperLib.Analysis.Fourier.BernsteinHolder` — Bernstein's theorem on `AddCircle T` for $\alpha > 1/2$, Hölder regularity of positive real powers $f(\theta)^s$, and even cosine series.
- `PaperLib.NumberTheory.LSeries.GeneralizedPerron` — order-isomorphic enumerations of discrete nonnegative sets, generalized $t$-Dirichlet series, Perron's formula, exact convergence half-planes under quadratic growth, and boundary poles.
- `PaperLib.NumberTheory.ModularForms.EpsteinZeta` — Epstein zeta functions $\mathcal{E}(u, s)$ of positive-definite matrices in arbitrary dimension $n \ge 1$, theta inversion, meromorphic continuation, and functional equation.
- `PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.{Basic,HarmonicTheta,FunctionalEquation,Witnesses}` — 2D Iwasawa coordinates on $\mathrm{GL}_2^+(\mathbb{R})$, parabolic coset bijections, real-analytic Eisenstein series $E^\sharp.f_q(g, s)$, harmonic-Gaussian theta inversion, and meromorphic functional equations.
