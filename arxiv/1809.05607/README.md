# Indefinite Integration Operators Identities and their Approximations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Frank Stenger, *Indefinite Integration Operators Identities and their
Approximations* (`arXiv:1809.05607v2`, compiled source `arx13.tex`, whose LaTeX `\title` reads
*Indefinite Integration Operator Identities and their Polynomial Approximations*).

## Formalization Notes

During formalization of Frank Stenger, *Indefinite Integration Operators Identities and their
Approximations* (`arXiv:1809.05607v2`, compiled source `arx13.tex`), the following eleven
statement discrepancies were identified and verified with explicit counterexamples and sharp
amended theorems.

### 1. Inverse Fourier Transform Exponential Sign (`§2.3`, Eq. `(2.5)`, line 294)

- **Source statement**: With $\widehat{f^\mp}(y) = \int_{\mathbb{R}^+} f^\mp(x)\,e^{\mp i x y}\,dx$,
  Equation (2.5) writes
  $$f^\mp(x) = \frac{1}{2\pi}\int_{\mathbb{R}} e^{\mp i x y}\,\widehat{f^\mp}(y)\,dy.$$
- **Note**: Because the forward transform carries $e^{\mp i x y}$ (in particular
  $\widehat{f^+}(y) = \int_0^\infty f^+(x)\,e^{+i x y}\,dx$), the inverse transform on
  $(0, \infty)$ requires the conjugate exponential $e^{\pm i x y}$ (as used later in Equation (2.12),
  line 480). Integrating $\widehat{f^+}(y)$ against the unflipped kernel $e^{+i x y}$ evaluates the
  zero-extended function at $-x < 0$ and therefore vanishes identically for $x > 0$.
- **Lean verification** (`Papers/arxiv_1809_05607/HalfLineFourier.lean`):
  - Counterexample: `counterexample_halfLineFourierPos_unflipped_sign` (for $f(y) = e^{-y} - e^{-2y}$ and $x = 1$).
  - Amended theorems: `fourier_inversion_halfLineFourierPos`, `fourier_inversion_halfLineFourierNeg`.

### 2. Imaginary-Part Sign in the Half-Line Inner Product (`§2.3`, Theorem 2.4, Eq. `(2.6)`, line 314)

- **Source statement**: For real-valued $f^\mp$, Equation (2.6) states
  $$(\mp i / \mathcal{J}^\mp F^\mp, F^\mp) = \pm\pi\int_{\mathbb{R}^+} y\,|f^\mp(y)|^2\,dy + \frac{i}{2}\left(\int_{\mathbb{R}^+} f^\mp(y)\,dy\right)^2,$$
  $$(\mp i / \mathcal{J}^\mp F^\pm, F^\pm) = \mp\pi\int_{\mathbb{R}^+} y\,|f^\mp(y)|^2\,dy - \frac{i}{2}\left(\int_{\mathbb{R}^+} f^\mp(y)\,dy\right)^2.$$
- **Note**: Since $(\mathcal{J}^-)^{-1} G = -G'$ and $(\mathcal{J}^+)^{-1} G = +G'$, both
  signs of $\mp i (\mathcal{J}^\mp)^{-1}$ equal $+i \frac{d}{dx}$. On $(0, \infty)$ for a
  real-valued signal $f \in L^1 \cap L^2$ with $y f(y) \in L^1 \cap L^2$, the imaginary part of
  $\int_0^\infty \overline{+i (F^\pm)'(x)}\,F^\pm(x)\,dx$ equals $+\frac{1}{2}\left(\int_0^\infty f(y)\,dy\right)^2$
  for both $F^+$ and $F^-$ (whereas the negated operator $\pm i (\mathcal{J}^\mp)^{-1} = -i \frac{d}{dx}$
  reverses the sign of both real and imaginary parts).
- **Lean verification** (`Papers/arxiv_1809_05607/HalfLineFourier.lean`):
  - Counterexample: `counterexample_halfLineFourier_im_mixed_sign` (for $f(y) = e^{-y}$).
  - Amended theorems: `integral_Ioi_conj_mul_I_deriv_halfLineFourier_eq`,
    `integral_conj_neg_I_deriv_halfLineFourierPos_eq`, `integral_conj_neg_I_deriv_halfLineFourierNeg_eq`.

### 3. Reflection in Backward Operational Fourier Inversion (`§2.5`, Theorem 2.6, Eq. `(2.14)`, lines 544–549)

- **Source statement**: For $f^\mp$ supported on $(0, \infty)$ and $\mathcal{J}^\mp$ supported on
  $(0, b)$, Equation (2.14) writes $f^\mp = (1/\mathcal{J}^\mp)\,\widehat{f^\mp}(\mp i / \mathcal{J}^\mp)\,1$.
- **Note**: While $\widehat{f^+}(i/(\mathcal{J}^+ + \delta I)) 1 \to x \mapsto \int_0^x f(t)\,dt$
  in $L^2(0, b)$ whose derivative recovers $f(x)$, the backward operator limit
  $\widehat{f^-}(-i/(\mathcal{J}^- + \delta I)) 1 \to x \mapsto \int_x^b f(t - x)\,dt = \int_0^{b - x} f(u)\,du$
  has negative derivative $(-\frac{d}{dx})\int_0^{b - x} f(u)\,du = f(b - x)$ rather than $f(x)$
  unless composed with reflection $x \mapsto b - x$ (equivalently, for a kernel $f^-$ supported on
  $(-\infty, 0)$ with $f(u) = f^-(-u)$, differentiation yields $f^-(x - b)$).
- **Lean verification** (`Papers/arxiv_1809_05607/OperationalIdentities.lean`):
  - Counterexample: `counterexample_backward_fourier_inversion_reflection` (for $b = 1$, $f(y) = \max(0, 1 - y)$, $x = 1/4$).
  - Amended theorems: `neg_deriv_indefConvNegPosArgFun_one`, `laplace_inversion_neg_reflection`.

### 4. Omitted Outer Function in Diagonalized Matrix Evaluation (`§3`, Remark 3.2(i), Eq. `(3.6)`, lines 715–717)

- **Source statement**: For $A^+ = X\,\mathrm{diag}(\lambda_1, \dots, \lambda_n)\,X^{-1}$,
  Equation (3.6) prints
  $$\widehat{f^+}(i (A^+)^{-1}) V g = X\,\mathrm{diag}(i/\lambda_1, \dots, i/\lambda_n)\,X^{-1} V g.$$
- **Note**: The outer analytic function $\widehat{f^+}$ is omitted from the diagonal entries;
  each diagonal entry is $\widehat{f^+}(i/\lambda_j)$ (and $\widehat{f^-}(-i/\lambda_j)$ for $A^-$).
- **Lean verification** (`Papers/arxiv_1809_05607/CollocationMatrices.lean`):
  - Counterexample: `counterexample_eq_3_6_missing_outer_function` (on $(-1, 1)$ at $x = (0)$, $w \equiv 1$, $F(z) = (1 - i z)^{-1}$, $g \equiv 1$).
  - Amended theorems: `matrixOpApproxPos_mulVec_nodalEval_of_diagonalizable`,
    `matrixOpApproxNeg_mulVec_nodalEval_of_diagonalizable`.

### 5. Omitted Matrix and Eigenvalue Factor under Affine Scaling (`§3`, Remark 3.2(ii), lines 724–728)

- **Source statement**: Remark 3.2(ii) states that when passing from $(-1, 1)$ to $(a, b)$,
  "$A^\mp$ needs to be replaced with $C^\mp = (b - a)/2$; this means that the eigenvalues $\lambda_j$
  are also to replaced with $(b - a)/2$".
- **Note**: The rescaled matrices are $C^\mp = \frac{b - a}{2} A^\mp$ and their eigenvalues
  are $\frac{b - a}{2} \lambda_j$, retaining the factors $A^\mp$ and $\lambda_j$.
- **Lean verification** (`Papers/arxiv_1809_05607/CollocationMatrices.lean`):
  - Counterexample: `counterexample_remark_3_2_affine_omission` (for $(a, b) = (0, 4)$, $x = (1/2)$, $w \equiv 1$).
  - Amended theorems: `indefIntMatrixPos_affine_diagonalizable`, `indefIntMatrixNeg_affine_diagonalizable`.

### 6. Swapped Affine Map and Reciprocal Jacobian Factor in Weighted Inner-Product Pullback (`§3`, Eq. `(3.8)`, lines 760–768)

- **Source statement**: For $x \in (-1, 1)$ and $y \in (a, b)$, lines 760–768 write
  $x = t(y) := \frac{a + b}{2} + y\frac{b - a}{2}$ and
  $$\int_{-1}^1 w(x)\overline{f(x)}g(x)\,dx = \int_a^b W(y)\overline{F(y)}G(y)\,\frac{b - a}{2}\,dy.$$
- **Note**: The formula $t(y) = \frac{a + b}{2} + y\frac{b - a}{2}$ swaps $x$ and $y$ (it maps
  $(-1, 1)$ to $(a, b)$ rather than $(a, b)$ to $(-1, 1)$). Pulling back $x \in (-1, 1)$ to
  $y \in (a, b)$ uses the inverse affine map $x = \frac{2y - (a + b)}{b - a}$ with
  $W(y) = w\!\left(\frac{2y - (a + b)}{b - a}\right)$,
  $F(y) = f\!\left(\frac{2y - (a + b)}{b - a}\right)$, and
  $G(y) = g\!\left(\frac{2y - (a + b)}{b - a}\right)$. Differentiating this inverse map gives
  $dx = \frac{2}{b - a}\,dy$, so the pullback carries the Jacobian factor $\frac{2}{b - a}$
  rather than $\frac{b - a}{2}$ (matching `weightedInnerUnit_eq_affine_pullback`).
- **Lean verification** (`Papers/arxiv_1809_05607/CollocationMatrices.lean`):
  - Counterexample: `counterexample_eq_3_8_jacobian_factor` (for $(a, b) = (0, 4)$, $w \equiv 1$, $f \equiv 1$).
  - Amended theorem: `weightedInnerUnit_eq_affine_pullback`.

### 7. Scaling Factor and Sharp Constant in Weighted Simplex Bound (`§3`, Theorem 3.3, Eq. `(3.9)`, lines 780–789)

- **Source statement**: Equation (3.9) writes
  $$\left|\int_a^b W(y)\overline{F(y)}\int_a^y W(t)F(t)\,dt\,dy\right|
  = \frac{(b - a)^2}{2}\left|\int_{-1}^1 \overline{f(\eta)}\int_{-1}^\eta f(\xi)\,d\xi\,d\eta\right|
  \le \frac{(b - a)^2}{2}\left(\int_{-1}^1 w(x)|f(x)|\,dx\right)^2.$$
- **Note**: Changing variables from $(a, b)$ to $(-1, 1)$ in both integrals introduces two
  factors of $\frac{b - a}{2}$ and preserves the weight factors $w(\eta)w(\xi)$, yielding
  $$\left|\int_a^b W(y)\overline{F(y)}\int_a^y W(t)F(t)\,dt\,dy\right|
  = \frac{(b - a)^2}{4}\left|\int_{-1}^1 w(\eta)\overline{f(\eta)}\int_{-1}^\eta w(\xi)f(\xi)\,d\xi\,d\eta\right|.$$
  Simplex symmetry then gives the sharp upper bound $\frac{(b - a)^2}{8}\left(\int_{-1}^1 w(x)|f(x)|\,dx\right)^2$,
  which implies the stated outer bound $\frac{(b - a)^2}{2}\left(\int_{-1}^1 w(x)|f(x)|\,dx\right)^2$.
- **Lean verification** (`Papers/arxiv_1809_05607/CollocationMatrices.lean`):
  - Counterexample: `counterexample_eq_3_9_intermediate_equality` (for $(a, b) = (-1, 1)$, $w \equiv 1$, $f \equiv 1$).
  - Amended theorems: `weighted_indefInt_pullback_eq`, `norm_weighted_indefInt_pullback_eq`,
    `norm_weighted_indefInt_pullback_le_div_eight`, `norm_weighted_indefInt_pullback_le_div_two`,
    `weighted_indefInt_pullback_bounds_of_sq_integrable`.

### 8. Extraneous Leading Factor in the Damped $J_0$ Transform (`§4.3(iii)`, Eq. `(4.12)`, lines 1107–1109)

- **Source statement**: Equation (4.12) prints
  $$\widehat{f}(y) = \int_0^\infty e^{-i y t - a y t}\,J_0(t)\,dt = \frac{1}{\alpha + i y}(1 + (\alpha + i y)^2)^{-1/2}.$$
- **Note**: Aside from the exponent typo $-a y t$ for $-\alpha t$ in the integrand, for
  $\alpha > 0$ and $y \in \mathbb{R}$ the Laplace/Fourier transform $\int_0^\infty e^{-(\alpha + i y)t} J_0(t)\,dt$
  equals $(1 + (\alpha + i y)^2)^{-1/2}$ without the leading factor $(\alpha + i y)^{-1}$ (as used
  in Equation (4.13) immediately following).
- **Lean verification** (`Papers/arxiv_1809_05607/ApplicationsBesselControl.lean`):
  - Counterexample: `counterexample_eq_4_12_extra_factor` (at $\alpha = 2, y = 0$).
  - Amended theorems: `integral_Ioi_cexp_neg_alpha_add_I_mul_besselJ_zero`, `analyticCalc_besselKernel_eq`.

### 9. Matrix Inverse and Square-Root Exponent in Control Recovery (`§4.3(iii)`, Eq. `(4.14)`, lines 1136–1139)

- **Source statement**: Following $\mathbf{p} \approx C((1 + \alpha^2)C^2 + 2\alpha C + I)^{-1/2}\mathbf{g}$
  in Equation (4.13), Equation (4.14) writes
  $$\mathbf{g} \approx ((1 + \alpha^2)C^2 + 2\alpha C + I)^{-1/2}\mathbf{p}.$$
- **Note**: Solving $\mathbf{p} = C Q^{-1/2}\mathbf{g}$ (with $Q = (1 + \alpha^2)C^2 + 2\alpha C + I$)
  for $\mathbf{g}$ requires multiplying by $Q^{1/2} C^{-1}$, giving $\mathbf{g} = Q^{1/2} C^{-1}\mathbf{p}$.
- **Lean verification** (`Papers/arxiv_1809_05607/ApplicationsBesselControl.lean`):
  - Counterexample: `counterexample_eq_4_14_control_inversion` (on $(0, 3)$ at $n = 1, \alpha = 1$).
  - Amended theorem: `optimalControl_bessel_recover_eq`.

### 10. Affine Scaling Factor on $(0, 1/2)$ in the Riccati ODE Example (`§4.3(iv)`, lines 1273–1275)

- **Source statement**: For the interval $(0, 1/2)$, lines 1274–1275 write $\xi_j = (1 + x_j)/2$ and
  $C = (1/2) A$.
- **Note**: Mapping $(-1, 1)$ onto $(0, 1/2)$ ($b - a = 1/2$) scales by $(b - a)/2 = 1/4$,
  giving $\xi_j = (1 + x_j)/4$ and $C = \frac{1}{4} A^+$ (whereas $(1 + x_j)/2$ and $\frac{1}{2} A^+$
  correspond to $(0, 1)$).
- **Lean verification** (`Papers/arxiv_1809_05607/ApplicationsODEWienerHopf.lean`):
  - Counterexample: `counterexample_riccati_half_scaling` (at $n = 1, x = (1/2)$).
  - Amended theorem: `riccati_colloc_affine_zero_half`.

### 11. Operator Sign, Truncated Transform Sign, and Matrix Formulas in Wiener–Hopf (`§4.3(v)`, Eqs. `(4.24)`, `(4.28)`, `(4.29)`, lines 1370–1373, 1441–1472)

- **Source statement**: Equation (4.24) writes
  $$f - \left(\widehat{k^+}(i(J^+)^{-1}) - \widehat{k^-}(-i(J^-)^{-1})\right) f = g,$$
  Equation (4.28) writes
  $$\widehat{k^-}(x) = -\int_{-2}^0 e^{i x t} e^{-t}\,dt = 2\,\exp(1 - i x)\,\frac{\sinh(1 - i x)}{1 - i x},$$
  and Equation (4.29) with its diagonalized forms (lines 1457–1472) print
  $$\widehat{k^-}(-i(A^-)^{-1}) = 2\,\exp\left(I - (-i(A^-)^{-1})\right)\sinh\left(I - i(-i(A^-)^{-1})\right)\left(I - i\,{-i(A^-)}\right)^{-1}$$
  together with $u_j = -(1 + 1/\lambda_j)$, $w_j = \exp(-v_j)\,\sinh(v_j)/v_j$,
  $\widehat{k^-}(-i(A^-)^{-1}) = Y U Y^{-1}$, and $\widehat{k^-}(-i(A^+)^{-1}) = X W X^{-1}$.
- **Note**: Splitting $\int_0^\infty k(x - t)f(t)\,dt = q^+(x) + q^-(x)$ inside
  $f - \int_0^\infty k(x - t)f(t)\,dt = g$ yields $f - (\widehat{k^+}(i(\mathcal{J}^+)^{-1}) + \widehat{k^-}(-i(\mathcal{J}^-)^{-1})) f = g$
  (with $+$ inside the parentheses, matching Equation (4.25), rather than $-$). For
  $k^-(t) = -e^{-t}$ on $(-2, 0)$, the truncated integral $-\int_{-2}^0 e^{i x t} e^{-t}\,dt$
  evaluates to $-2\,\exp(1 - i x)\,\frac{\sinh(1 - i x)}{1 - i x}$ with a negative sign. In
  Equation (4.29) and lines 1467–1472, the leading factor is $-2$, the exponential argument in
  line 1457 omits $i$ before $(-i(A^-)^{-1})$ (it is $I - i(-i(A^-)^{-1}) = I - (A^-)^{-1}$),
  the final factor in line 1460 omits the inverse exponent on $A^-$ (it is $(I - (A^-)^{-1})^{-1}$),
  $u_j = -(1 + 1/\lambda_j)^{-1}$ requires the reciprocal exponent, $w_j = -2\,\exp(-v_j)\,\sinh(v_j)/v_j$
  carries $-2$, and the two diagonalized equations swap $A^+$ and $A^-$ (giving
  $\widehat{k^+}(i(A^+)^{-1}) = X U X^{-1}$ and $\widehat{k^-}(-i(A^-)^{-1}) = Y W Y^{-1}$).
- **Lean verification** (`Papers/arxiv_1809_05607/ApplicationsODEWienerHopf.lean`):
  - Counterexamples: `counterexample_eq_4_24_sign` (for $f \equiv 1, x = 1/2$) and `counterexample_eq_4_28_sign` (at $z = 0$).
  - Amended theorems: `wienerHopf_integral_split`, `wienerHopf_transforms_eq`,
    `wienerHopf_colloc_matrix_eq`, `wienerHopf_colloc_pos_diagonalizable`,
    `wienerHopf_colloc_neg_diagonalizable`.

## Source & Attribution

- **Title**: *Indefinite Integration Operators Identities and their Approximations* (compiled source `arx13.tex` title: *Indefinite Integration Operator Identities and their Polynomial Approximations*)
- **Author(s)**: Frank Stenger
- **Copyright**: Copyright © 2018 Frank Stenger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.05607 (`arXiv:1809.05607v2`, submitted 2018-10-17, updated 2026-06-04); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, theorems, and proofs are verified **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 & Section 2 (`§§2.1–2.5`)**: Pointwise and bounded $L^2((a, b); \mathbb{C})$ forward
  and backward indefinite integration operators $\mathcal{J}^\pm$, inverse differentiation,
  Cauchy–Dirichlet iterated simplex kernels, Hilbert-space adjointness $(\mathcal{J}^+)^* =
  \mathcal{J}^-$, zero spectral radius, numerical ranges in the closed right half-plane,
  shifted-resolvent coercivity, boundary quadratic forms, Hilbert–Schmidt norm bounds
  $\|\mathcal{J}^\pm\| \le (b - a)/\sqrt{2}$, half-line Fourier–Laplace transforms
  $\widehat{f^\pm}$, Plancherel–Parseval and Cauchy integral formulas, Fourier inversion,
  half-line inner-product identities for $\pm i \frac{d}{dx}\widehat{f^\pm}$, regularized
  Riesz–Dunford operational calculus limits for indefinite convolutions (Theorem 2.5) and
  operational Fourier inversion (Theorem 2.6), and reduction to Laplace operational calculus
  (Remark 2.7).
- **Section 3 (`§3`)**: Weighted Lagrange indefinite integration collocation matrices $A^\pm$,
  nodal evaluation and polynomial reproduction, holomorphic matrix calculus intertwining,
  diagonalizable and affine-rescaled spectral formulas, conditional well-definedness of
  $\widehat{f^\pm}(\mp i (A^\pm)^{-1})$ under the open conjecture
  `Collocation.StengerEigenvalueConjecture` (explicitly passed as a `Prop` hypothesis),
  unconditional spectral positivity for arbitrary positive weights in ranks $n = 1, 2$ and for
  Gauss–Legendre nodes in ranks $n = 1, 2, 3$ alongside all-order Gauss–Legendre closed right
  half-plane localization and invertibility, and weighted simplex integral bounds (Theorem 3.3).
- **Section 4 (`§§4.1–4.3`)**: Orthonormal Legendre polynomial expansions, Gauss–Legendre
  quadrature, and Lagrange interpolation (`§4.1`), plus exact formulas, matrix operational
  identities, and diagonalized collocation representations for all five applications (`§4.3(i)–(v)`):
  Fourier transform inversion of $e^{-t}$ on $(0, 4)$, Laplace transform inversion of
  $\mathrm{sinc}(\pi t)$ on $(0, 2)$, Bessel-kernel optimal control on $(0, 3)$, Volterra/Picard
  ODE initial value problems including $y' = 1 + y^2$ on $(0, 1/2)$, and piecewise exponential
  Wiener–Hopf integral equations on $(0, 1)$. (Illustrative numerical mesh plots in Figures 1–12
  of `§4.3` are non-theorem graphical displays.)

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1809_05607/IndefiniteOperators.lean` | `§1`, `§§2.1–2.2`, Eq. `(2.11)` | Pointwise & $L^2$ operators $\mathcal{J}^\pm$, simplex kernels, numerical ranges (Def. 2.1, Thm. 2.2), Hilbert–Schmidt norm bound (Thm. 2.3) |
| `Papers/arxiv_1809_05607/HalfLineFourier.lean` | `§2.3`, Eq. `(2.11)` | Half-line Fourier transforms, Plancherel–Parseval, Cauchy integrals, Fourier inversion, inner products of $\pm i \frac{d}{dx}\widehat{f^\pm}$ (Thm. 2.4) |
| `Papers/arxiv_1809_05607/IndefiniteConvolution.lean` | `§2.4`, Eqs. `(2.9)–(2.12)` | Indefinite convolutions, unitary reflection, right-translation semigroups, regularized resolvents & Riesz–Dunford operational calculus |
| `Papers/arxiv_1809_05607/OperationalIdentities.lean` | `§§2.4–2.5` | Operational convolution limits (Thm. 2.5), operational Fourier inversion & backward reflection (Thm. 2.6), Laplace operational reduction (Rem. 2.7) |
| `Papers/arxiv_1809_05607/CollocationMatrices.lean` | `§3` | Collocation matrices $A^\pm$ (Def. 3.1), diagonalization & affine scaling (Rem. 3.2), Stenger's conjecture & unconditional bridges, weighted simplex bounds (Thm. 3.3) |
| `Papers/arxiv_1809_05607/Applications.lean` | `§§4.1–4.3(ii)` | Orthonormal Legendre approximation (`§4.1`), collocation Fourier inversion (`§4.3(i)`), collocation Laplace inversion of $\mathrm{sinc}(\pi t)$ (`§4.3(ii)`) |
| `Papers/arxiv_1809_05607/ApplicationsBesselControl.lean` | `§4.3(iii)` | Half-line transform of $J_0$, Bessel-kernel matrix operational calculus, exact control recovery, eigenvector diagonalization |
| `Papers/arxiv_1809_05607/ApplicationsODEWienerHopf.lean` | `§§4.3(iv)–(v)` | Volterra/Picard ODE collocation & Riccati IVP (`§4.3(iv)`), Wiener–Hopf convolution splitting, closed-form solution & collocation identities (`§4.3(v)`) |
