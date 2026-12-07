# An Identity for the Infinite Sum $\sum_{n=0}^\infty \frac{1}{(n!)^3}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hassan Jolany, *"An identity for the infinite sum $\sum_{n=0}^\infty \frac{1}{(n!)^3}$"* (`arXiv:1809.10607v1`, 2018). All definitions, intermediate identities, and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture hypotheses.

## Formalization Notes

All main results of Hassan Jolany, *"An identity for the infinite sum $\sum_{n=0}^\infty \frac{1}{(n!)^3}$"* (`arXiv:1809.10607v1`, `main.tex`) — Theorem 1, the order-$s$ Stirling differential equation, the $s = 2$ circle-integral identities, the linear-phase $I_0$ integral, and the Section 2 double-integral identity for $\alpha(x, 3) = \sum_{n=0}^\infty \frac{x^n}{(n!)^3}$ — hold as stated. Two minor typographic slips in the introductory background equations are recorded below together with their repaired Lean theorems and compiling counterexamples.

1. **Typographic index mismatch in the Stirling exponential generating function (`main.tex:32`, `arXiv:1809.10607v1`)**:
   - **Source text**: writes the exponential generating function of the Stirling numbers of the second kind $\sigma_s^k$ as
     $$\frac{1}{k!}(e^x - 1)^k = \sum_{s=k}^\infty \sigma_s^k \frac{x^n}{n!},$$
     with $x^n / n!$ in place of $x^s / s!$.
   - **Formalization & counterexample**: If $n \in \mathbb{N}$ is held fixed while summing over $s \ge k$, then at $k = 1$ we have $\sigma_s^1 = 1$ for all $s \ge 1$, so for every $x \neq 0$ the summand equals the nonzero constant $x^n / n!$ and fails to be summable (`Papers.arxiv_1809_10607.not_summable_stirlingSecond_const_term`, with explicit inequality at $k = 1, x = 1, n = 0$ in `Papers.arxiv_1809_10607.one_div_factorial_exp_sub_one_ne_tsum_const_term`). With the intended summation variable $x^s / s!$, the identity holds for all $k \in \mathbb{N}$ and $x \in \mathbb{R}$, proved in `Papers.arxiv_1809_10607.hasSum_stirlingSecond_egf` and `Papers.arxiv_1809_10607.one_div_factorial_mul_exp_sub_one_pow`.

2. **Omitted $n = 0$ term in the numerical approximation (`main.tex:36`, `arXiv:1809.10607v1`)**:
   - **Source text**: writes
     $$\sum_{n=0}^\infty \frac{1}{(n!)^3} = {}_0F_2(; 1, 1; 1) = \sim 1.1297.$$
   - **Formalization & counterexample**: The hypergeometric equality $\sum_{n=0}^\infty \frac{1}{(n!)^3} = {}_0F_2(; 1, 1; 1)$ holds (`Papers.arxiv_1809_10607.tsum_inv_factorial_cube_eq_regularizedHGFun`), whereas the decimal value $1.1297\dots$ corresponds to the positive-index sum $\sum_{n=1}^\infty \frac{1}{(n!)^3} \in (1.1297, 1.1298)$ (`Papers.arxiv_1809_10607.tsum_succ_inv_factorial_cube_bounds`). Including the $n = 0$ term $\frac{1}{(0!)^3} = 1$ gives $\sum_{n=0}^\infty \frac{1}{(n!)^3} \in (2.1297, 2.1298)$, proved in `Papers.arxiv_1809_10607.tsum_inv_factorial_cube_bounds` alongside the discrepancy bound `Papers.arxiv_1809_10607.tsum_inv_factorial_cube_not_approx_one_point_one_two_nine_seven`.

## Source & Attribution

- **Title**: *An identity for the infinite sum $\sum_{n=0}^\infty\frac{1}{(n!)^3}$*
- **Author(s)**: Hassan Jolany
- **Copyright**: Copyright © 2018 Hassan Jolany (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.10607 (`arXiv:1809.10607`, `arXiv:1809.10607v1`); arXiv math.NT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For $s \in \mathbb{N}$ and $x \in \mathbb{R}$, the paper studies the alpha series
$$\alpha(x, s) = \sum_{n=0}^\infty \frac{x^n}{(n!)^s}$$
and derives an explicit double-integral representation on $[0, 2\pi]^2$ in the case $s = 3$ by iterating the Bessel–Parseval circle integral for the Hadamard product of power series.

1. **Alpha series, Stirling differential equation, and ${}_0F_2$ representation (`AlphaSeries.lean`)**:
   - Establishes infinite convergence radius for `alphaSeries s` and `complexAlphaSeries s` whenever $s \ge 1$, together with $\alpha(x, 1) = e^x$.
   - Proves the order-$s$ linear differential equation
     $$\sum_{k=1}^s \sigma_s^k x^{k-1} y^{(k)}(x) - y(x) = 0$$
     for $y(x) = \alpha(x, s)$ ($s \ge 1$), where $\sigma_s^k = S(s, k)$ (`Nat.stirlingSecond s k`), alongside the exponential generating function $\frac{1}{k!}(e^x - 1)^k = \sum_{s=k}^\infty \sigma_s^k \frac{x^s}{s!}$.
   - Identifies $\alpha(x, 3)$ with ${}_0F_2(; 1, 1; x)$ (`Complex.regularizedHGFun 0 {1, 1} x`, noting $\Gamma(1)^2 = 1$) and proves the sharp rational enclosure $2.1297 < \sum_{n=0}^\infty \frac{1}{(n!)^3} < 2.1298$ (with $1.1297 < \sum_{n=1}^\infty \frac{1}{(n!)^3} < 1.1298$; see `## Formalization Notes`).

2. **Hadamard-product Bessel–Parseval circle integral and $s = 2$ identities (`HadamardIntegral.lean`)**:
   - Proves Theorem 1 (`hadamard_circle_integral_complex`, `hadamard_circle_integral_radius`, `hadamard_circle_integral_real`, `hadamard_circle_integral_real_tsum`): for power series $f(z) = \sum_{n=0}^\infty a_n z^n$ and $g(z) = \sum_{n=0}^\infty b_n z^n$ with positive radii $R, R'$, the Hadamard product $h(z) = \sum_{n=0}^\infty a_n b_n z^n$ satisfies
     $$h(uv) = \frac{1}{2\pi} \int_0^{2\pi} f(u e^{it}) g(v e^{-it})\,dt$$
     for $|u| < R$ and $|v| < R'$, illustrated on both finite-radius geometric series ($R = R' = 1$, $u = 1/2$, $v = 1/3$) and entire exponential series.
   - Deduces $\sum_{n=0}^\infty \frac{x^n}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{(x+1)\cos t}\cos((x-1)\sin t)\,dt$, its $x = 1$ specialization $\sum_{n=0}^\infty \frac{1}{(n!)^2} = \frac{1}{2\pi} \int_0^{2\pi} e^{2\cos t}\,dt$, and the modified Bessel evaluation $\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{a\cos x + b\sin x}\,dx = I_0(\sqrt{a^2 + b^2})$ (giving $\sum_{n=0}^\infty \frac{1}{(n!)^2} = I_0(2)$ via `PaperLib.Analysis.SpecialFunctions.BesselPhase`).

3. **Order-$3$ double-integral identity (`MainResult.lean`)**:
   - Applies Theorem 1 to $f(z) = e^z$ and $g(z) = \alpha_{\mathbb{C}}(z, 2)$ at $u = x$, $v = 1$ to obtain
     $$\sum_{n=0}^\infty \frac{x^n}{(n!)^3} = \frac{1}{4\pi^2} \int_0^{2\pi}\int_0^{2\pi} e^{x e^{is}} e^{(e^{-is}+1)\cos t} \cos\bigl((e^{-is}-1)\sin t\bigr)\,ds\,dt.$$
   - Proves the factor decompositions for $e^{x e^{is}} e^{(e^{-is}+1)\cos t}$ and $\cos\bigl((e^{-is}-1)\sin t\bigr)$ and extracts the real part to establish the main double-integral difference identity `alpha_three_eq_double_integral_sub` (`tsum_pow_div_factorial_cube_eq_double_integral_sub`) and its $x = 1$ specialization `tsum_inv_factorial_cube_eq_double_integral_sub` for $\sum_{n=0}^\infty \frac{1}{(n!)^3}$.

## Module Structure

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_1809_10607/AlphaSeries.lean` | Abstract and Section 1 (lines 21–37): $\alpha(x, s)$, $s = 1$ exponential, Stirling ODE & EGF, ${}_0F_2(; 1, 1; 1)$ & bounds |
| `Papers/arxiv_1809_10607/HadamardIntegral.lean` | Section 1 (lines 42–62): Theorem 1 Hadamard circle integral, $s = 2$ integral identities, and $I_0$ phase integral |
| `Papers/arxiv_1809_10607/MainResult.lean` | Section 2 (lines 71–87): complex and real double-integral identities for $\alpha(x, 3)$ and $\sum_{n=0}^\infty \frac{1}{(n!)^3}$ |
| `PaperLib/Analysis/SpecialFunctions/BesselPhase.lean` | Reusable linear-phase circle integrals for the modified Bessel function $I_0(\sqrt{a^2 + b^2})$ |
