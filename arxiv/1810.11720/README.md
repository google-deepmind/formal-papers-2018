# Formalization of *Regularized integral representations of the reciprocal Gamma function* (`arXiv:1810.11720v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Regularized integral representations of the reciprocal $\Gamma$ function*
- **Author(s)**: Dimiter Prodanov
- **Source**: https://arxiv.org/abs/1810.11720 (`arXiv:1810.11720v1`, submitted 2018-10-27)
- **Copyright**: Copyright © 2018 Dimiter Prodanov, retained under the Creative Commons Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0` — https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Consistent with Section 5 of `CC BY 4.0`, the source work and this adaptation are provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications**: These Lean 4 modules (`Papers/arxiv_1810_11720/*.lean`) and `README.md` are an AI-generated formalization adapted from the preprint `arXiv:1810.11720v1`; no endorsement by the original author is implied.

## Mathematical Scope

This package formalizes the mathematical definitions, theorems, corollaries, propositions, and remarks of Dimiter Prodanov, *Regularized integral representations of the reciprocal $\Gamma$ function* (`arXiv:1810.11720v1`).

- **Axiomatic foundation**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external unproven hypotheses.
- **Section coverage**: All mathematical content in Section 2 (*Preliminaries and notation*, including Subsection 2.1 *Auxiliary notation*) and Section 3 (*Theoretical Results*, including Subsection 3.1 *Applications*) is formalized on canonical Mathlib real, complex, Bochner-integral, and Hankel-contour types inside `namespace Papers.arxiv_1810_11720`. Section 4 (*Numerical Implementation*) presents Maxima `quad_qagi` numerical scripts and plots illustrating Theorem 1 and Proposition 2; the underlying integral formulas are formalized in `RealRepresentation.lean` and `Applications.lean`.
- **Statement clarifications**: Four formula/hypothesis clarifications in `arXiv:1810.11720v1` (the principal-branch sign on the negative real axis in Theorem 1, the omitted imaginary-part projection in the first expression of Corollary 2, the non-integer and positivity requirements on the Subsection 3.1 regularized Hankel inverse Laplace formula, and the inherited denominator/non-integer condition in Proposition 1) are documented in `## Formalization Notes` with compiling counterexamples and amended theorems alongside the unmodified identities.

## Formalization Notes

Source inspected: `gammarep.tex` (`arXiv:1810.11720v1`, Dimiter Prodanov, *Regularized integral representations of the reciprocal $\Gamma$ function*, 2018).

### 1. Theorem 1, Second Equality — Principal-Branch Sign on $(-\infty, 0)$

- **Source location (`arXiv:1810.11720v1`)**: `gammarep.tex`, Section 3, Theorem 1, lines 270–272, and proof lines 328–343.
- **Note**: For $z > 0$, $z \notin \mathbb{Z}$, and $n = \lfloor z \rfloor$, the first equality
  $$\frac{1}{\Gamma(z)} = \frac{\sin(\pi z)}{\pi} \int_0^\infty \frac{e^{-x} - e_{n-1}(-x)}{x^z} \, dx$$
  holds as stated (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_regExp`). In the second equality,
  $$\frac{1}{\Gamma(z)} = \mathrm{Im} \, \frac{1}{\pi} \int_{-\infty}^0 \frac{e^x - e_{n-1}(x)}{x^z} \, dx,$$
  the sign depends on the branch chosen for $x^z$ along the negative real axis $x < 0$. On line 328 of the proof, the author adopts the principal branch $(-x)^{\{z\}} = e^{i \pi \{z\}} x^{\{z\}}$ ($\arg(-x) = +\pi$ for $x > 0$), obtaining on line 332
  $$\Gamma(\{z\}) I_{n+1}(z+1) = \frac{\pi}{(z)_n} \bigl(\cot(\pi \{z\}) - i\bigr),$$
  whose imaginary part carries a minus sign that is dropped when passing to line 338. Under this principal branch ($x^z = |x|^z e^{i \pi z}$ for $x < 0$), the imaginary part of $(1 / \pi) \int_{-\infty}^0 (e^x - e_{n-1}(x)) / x^z \, dx$ equals $-1 / \Gamma(z)$ rather than $+1 / \Gamma(z)$.
- **Counterexample (`RealRepresentation.lean`)**: `Papers.arxiv_1810_11720.Real.im_integral_Iio_regExp_one_half_ne_inv_Gamma` verifies at $z = 1 / 2$ ($z > 0$, $z \notin \mathbb{Z}$, $n = \lfloor 1 / 2 \rfloor = 0$) that $x \mapsto (e^x - e_{-1}(x)) / x^{1/2}$ is Bochner integrable on $(-\infty, 0)$ under the principal complex power and that the imaginary part of $(1 / \pi) \int_{-\infty}^0 e^x / x^{1/2} \, dx$ equals $-1 / \Gamma(1 / 2) = -\pi^{-1/2} \ne 1 / \Gamma(1 / 2)$.
- **Amended statements (`RealRepresentation.lean`)**:
  - `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_Iio_regExp`: proves $\Gamma(z)^{-1} = -\mathrm{Im}\bigl((1 / \pi) \int_{-\infty}^0 (e^x - e_{n-1}(x)) / x^z \, dx\bigr)$ under the principal branch ($\arg x = +\pi$), deduced from the exact complex evaluation `Papers.arxiv_1810_11720.Complex.integral_Iio_exp_sub_truncExpPoly_div_cpow`.
  - `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_im_integral_Iio_lowerBranch_regExp`: proves $\Gamma(z)^{-1} = +\mathrm{Im}\bigl((1 / \pi) \int_{-\infty}^0 (e^x - e_{n-1}(x)) / (|x|^z e^{-i \pi z}) \, dx\bigr)$ when the negative real axis is instead assigned the lower-lip branch $\arg x = -\pi$.

### 2. Corollary 2 (*Modified Euler Integral of the second kind*), First Equality — Omitted Imaginary Part

- **Source location (`arXiv:1810.11720v1`)**: `gammarep.tex`, Section 3, Corollary 2, lines 364–369.
- **Note**: Substituting $x = \log u$ ($u \in (0, 1)$, so $\log u < 0$) into Theorem 1 yields two expressions on line 367:
  $$\frac{1}{\Gamma(z)} = \frac{1}{\pi} \int_0^1 \frac{u - \sum_{k=0}^{n-1} \frac{(\log u)^k}{k!}}{u (\log u)^z} \, du = \frac{\sin(\pi z)}{\pi} \int_0^1 \frac{1 - e_{n-1}(\log u) / u}{(\log(1 / u))^z} \, du.$$
  The second expression uses the positive real base $\log(1 / u) = -\log u > 0$ and holds verbatim for non-integer $z > 0$ with $n = \lfloor z \rfloor$ (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_modifiedEuler`). In the first expression, $(\log u)^z$ is complex-valued for $u \in (0, 1)$ and $z \notin \mathbb{Z}$, and the imaginary-part projection from Theorem 1's negative-axis representation is omitted, leaving a non-real integral.
- **Counterexample (`RealRepresentation.lean`)**: `Papers.arxiv_1810_11720.Complex.integral_modifiedEuler_cpow_one_half_ne_inv_Gamma` proves at $z = 1 / 2$ ($z > 0$, $z \notin \mathbb{Z}$, $n = 0$) that the complex integrand on $(0, 1)$ is Bochner integrable and $(1 / \pi) \int_0^1 u / (u (\log u)^{1/2}) \, du = -i / \sqrt{\pi} \ne 1 / \Gamma(1 / 2)$.
- **Amended statement (`RealRepresentation.lean`)**: `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow` proves that taking $-\mathrm{Im}$ of the principal-branch complex integral on $(0, 1)$ equals $1 / \Gamma(z)$ for all non-integer $z > 0$ with $n = \lfloor z \rfloor$, alongside the unmodified real representation `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_modifiedEuler`.

### 3. Subsection 3.1 — Regularized Hankel Inverse Laplace Formula ($k \notin \mathbb{Z}$ and $t > 0$)

- **Source location (`arXiv:1810.11720v1`)**: `gammarep.tex`, Subsection 3.1, lines 448–452.
- **Note**: As an application of Theorem 2, Subsection 3.1 states the regularized Hankel inverse Laplace formula
  $$\frac{1}{2 \pi i} \int_{Ha^-} \Gamma(k + 1) \frac{e^{t s} - e_{\lfloor k \rfloor}(t s)}{s^{k + 1}} \, ds = t^k$$
  under the preceding forward-transform condition $k > 0$ (line 445). Because the change of variables $u = t s$ reduces this contour integral to Theorem 2 at $z = k + 1$, it requires $t > 0$ and the non-integer condition $k \notin \mathbb{Z}$: at any positive integer $k \in \mathbb{Z}_{>0}$ (where $\lfloor k \rfloor = k$), the highest polynomial term $-(t s)^k / (k! \, s^{k + 1}) = -t^k / (k! \, s)$ leaves a non-integrable $O(1 / |s|)$ tail along the infinite rays of $Ha^-$.
- **Counterexample (`Applications.lean`)**: `Papers.arxiv_1810_11720.Complex.not_isHankelContourIntegrable_invLaplace_pow_one` verifies at $k = 1$, $t = 1$ ($\lfloor 1 \rfloor = 1$) that the integrand $\Gamma(2) (e^s - e_1(s)) / s^2$ is not Hankel-contour integrable along $\Gamma_{2\pi/3, 2}$ because the top polynomial term produces a non-integrable $1 / r$ ray tail on $(2, \infty)$.
- **Amended statement (`Applications.lean`)**: `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_invLaplace_pow` (paired with `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_invLaplace_pow`) proves the regularized Hankel inverse Laplace identity for all $k > 0$ with $k \notin \mathbb{Z}$, $t > 0$, $\delta \in (\pi / 2, \pi)$, and $\kappa > 0$.

### 4. Proposition 1 — Gamma Ratio Double Integral on $(0, 1)^2$

- **Source location (`arXiv:1810.11720v1`)**: `gammarep.tex`, Subsection 3.1, Proposition 1, lines 455–469.
- **Note**: Proposition 1 states that for $A, B > 0$ and $n = \lfloor B \rfloor$,
  $$\frac{\Gamma(A)}{\Gamma(B)} = \frac{1}{\pi} \int_0^1 \int_0^1 \frac{1 - e_{n-1}(\log u) / u}{(\log u)^B} (-\log v)^{A-1} \, du \, dv.$$
  The derivation on lines 465–467 multiplies Euler's integral $\Gamma(A) = \int_0^1 (-\log v)^{A-1} \, dv$ by the first expression of Corollary 2 at $z = B$, thereby inheriting the unprojected complex denominator $(\log u)^B$ without $-\mathrm{Im}$ (or without replacing $(\log u)^B$ by $(-\log u)^B$ and multiplying by $\sin(\pi B)$), and omitting the non-integer requirement $B \notin \mathbb{Z}$ even though $\Gamma(A) / \Gamma(B)$ itself has no pole at positive integers $B \in \mathbb{Z}_{>0}$.
- **Counterexamples (`Applications.lean`)**:
  - `Papers.arxiv_1810_11720.Complex.doubleIntegral_gammaRatio_cpow_one_one_half_ne`: at $A = 1$, $B = 1 / 2$, $n = 0$ ($A, B > 0$, $B \notin \mathbb{Z}$), the complex integrand is product-integrable on $(0, 1)^2$, yet $(1 / \pi) \int_0^1 \int_0^1 ((\log u)^{1/2})^{-1} \, du \, dv = -i / \sqrt{\pi} \ne \Gamma(1) / \Gamma(1 / 2) = 1 / \sqrt{\pi}$.
  - `Papers.arxiv_1810_11720.Real.not_integrableOn_gammaRatio_prod_one_one`: at $A = 1$, $B = 1$, $n = 1$ ($A, B > 0$, $\Gamma(1) / \Gamma(1) = 1$), the real product integrand $(1 - 1 / u) / (-\log u)$ fails to be integrable on $(0, 1)^2$ due to the logarithmic divergence near $u = 0^+$.
- **Amended statements (`Applications.lean`)**:
  - `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_doubleIntegral` and `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_prodIntegral`: prove $\Gamma(A) / \Gamma(B) = (\sin(\pi B) / \pi) \int_0^1 \int_0^1 \frac{1 - e_{n-1}(\log u)/u}{(-\log u)^B} (-\log v)^{A-1} \, du \, dv$ for all $A > 0$, $B > 0$ with $B \notin \mathbb{Z}$, and $n = \lfloor B \rfloor$.
  - `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow` and `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_prodIntegral_cpow`: prove the corresponding principal-branch $-\mathrm{Im}$ complex double-integral representation of $\Gamma(A) / \Gamma(B)$.

### 5. Standing Section 3 Assumptions (Corollaries 1–2, Proposition 2, Remark 1)

In Section 3, Theorem 1 introduces the standing assumptions $z > 0$, $z \notin \mathbb{Z}$, and $n = \lfloor z \rfloor$; Corollaries 1 and 2, Proposition 2, and Remark 1 refer to $n$ without re-binding it (and $\Gamma(-z)$ has simple poles at negative integers, with non-integrability at $z = 1$ witnessed by `Papers.arxiv_1810_11720.Real.not_integrableOn_regRecipGamma_one` and `Papers.arxiv_1810_11720.Real.not_integrableOn_modifiedEuler_one`). These standing hypotheses are included explicitly on the corresponding Lean theorems (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_div_mul_integral_rpow_subst`, `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_modifiedEuler`, `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_neg_one_div_mul_integral_regExp`, and `Papers.arxiv_1810_11720.Real.Gamma_neg_eq_integral_cauchySaalschutz`).

## Section-to-Module Mapping

| Preprint section (`gammarep.tex`, `arXiv:1810.11720v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (Equation (1)) & Subsection 2.1 (Definitions 1–3) | [`Preliminaries.lean`](Papers/arxiv_1810_11720/Preliminaries.lean) | Euler's infinite-product limit for $1 / \Gamma(z)$ (`Papers.arxiv_1810_11720.Complex.tendsto_eulerProduct_inv_Gamma`, `Papers.arxiv_1810_11720.Real.tendsto_eulerProduct_inv_Gamma`); negative-argument reflection formula (`Papers.arxiv_1810_11720.Complex.inv_Gamma_neg`, `Papers.arxiv_1810_11720.Real.inv_Gamma_neg`); local Hölder and residue-order limits at $0^+$; falling factorial $(z)_n$ (`Papers.arxiv_1810_11720.Ring.fallingFactorial`) and Gamma shift reductions; integer-indexed truncated exponential polynomial $e_n(x)$ with $e_{-1}(x) = 0$ (`Papers.arxiv_1810_11720.Ring.truncExpPoly`), calculus API, Taylor remainder bounds, endpoint vanishing limits, and Bochner integrability on $(0, \infty)$ and $(-\infty, 0)$. |
| Section 2 (Hankel contour $Ha^-$ and Heine keyhole integral) | [`HankelContour.lean`](Papers/arxiv_1810_11720/HankelContour.lean) | Angled Hankel contour parameterization and oriented Bochner contour integrals (`Papers.arxiv_1810_11720.Complex.hankelContourIntegral`, `Papers.arxiv_1810_11720.Complex.IsHankelContourIntegrable`); slit-lip keyhole contour integral (`Papers.arxiv_1810_11720.Complex.hankelIntegral`) and Heine's formula (`Papers.arxiv_1810_11720.Complex.hankelIntegral_eq_inv_Gamma`). |
| Section 3 (Theorem 1, Corollaries 1 & 2) | [`RealRepresentation.lean`](Papers/arxiv_1810_11720/RealRepresentation.lean) | Integration-by-parts step on $(0, \infty)$ (`Papers.arxiv_1810_11720.Real.integral_exp_neg_sub_truncExpPoly_div_rpow_add_one`); real hypersingular representation $\Gamma(z)^{-1} = (\sin(\pi z)/\pi)\int_0^\infty (e^{-x} - e_{n-1}(-x))/x^z \, dx$ (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_regExp`); negative-axis complex representations (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_Iio_regExp`, `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_im_integral_Iio_lowerBranch_regExp`); power substitution $x = u^{1/z}$ (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_div_mul_integral_rpow_subst`); modified Euler integrals on $(0, 1)$ (`Papers.arxiv_1810_11720.Real.inv_Gamma_eq_sin_mul_integral_modifiedEuler`, `Papers.arxiv_1810_11720.Real.inv_Gamma_eq_neg_im_integral_modifiedEuler_cpow`). |
| Section 2 (angled Heine contour integral) & Section 3 (Theorem 2) | [`HankelRepresentation.lean`](Papers/arxiv_1810_11720/HankelRepresentation.lean) | Vanishing of polynomial terms along $\Gamma_{\delta, \kappa}$ (`Papers.arxiv_1810_11720.Complex.hankelContourIntegral_truncExpPoly_div_cpow_eq_zero`); Heine's angled contour representation (`Papers.arxiv_1810_11720.Complex.hankelContourIntegral_exp_div_cpow`); regularized Hankel contour representations on angled contours $\Gamma_{\delta, \kappa}$ (`Papers.arxiv_1810_11720.Complex.hankelContourIntegral_regHankelKernel_eq_inv_Gamma`) and slit-lip keyhole contours (`Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_inv_Gamma`) and their equality with the real integral. |
| Subsection 3.1 (Laplace transform pair, Proposition 1, Proposition 2, Remark 1) | [`Applications.lean`](Papers/arxiv_1810_11720/Applications.lean) | Forward and regularized Hankel inverse Laplace transforms of $t^k$ (`Papers.arxiv_1810_11720.Real.integral_rpow_mul_exp_neg_mul`, `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_invLaplace_pow`, `Papers.arxiv_1810_11720.Complex.not_isHankelContourIntegrable_invLaplace_pow_one`); Euler's logarithmic integral $\int_0^1 (-\log v)^{A-1} \, dv = \Gamma(A)$ (`Papers.arxiv_1810_11720.Real.integral_neg_log_rpow_Ioo`); real and complex double-integral representations of $\Gamma(A)/\Gamma(B)$ on $(0, 1)^2$ (`Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_sin_mul_doubleIntegral`, `Papers.arxiv_1810_11720.Real.Gamma_div_Gamma_eq_neg_im_doubleIntegral_cpow`); negative-argument representation $\Gamma(-z) = -(1/z)\int_0^\infty (e^{-x} - e_{n-1}(-x))/x^z \, dx$ (`Papers.arxiv_1810_11720.Real.Gamma_neg_eq_neg_one_div_mul_integral_regExp`); Cauchy–Saalschütz equivalence $\Gamma(-z) = \int_0^\infty (e^{-x} - e_n(-x))/x^{z+1} \, dx$ (`Papers.arxiv_1810_11720.Real.Gamma_neg_eq_integral_cauchySaalschutz`); concrete evaluations at $z = 5/2$ ($n = 2$). |
