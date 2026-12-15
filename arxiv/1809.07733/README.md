# Reverse Markov- and Bernstein-Type Inequalities for Incomplete Polynomials (`arXiv:1809.07733v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Tamás Erdélyi, *Reverse Markov- and Bernstein-type inequalities for incomplete polynomials*, `arXiv:1809.07733v1` (2018), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- All definitions, constructions, intermediate lemmas (Lemmas 3.1–3.9), and main theorems (Theorems 2.1 and 2.2) of `arXiv:1809.07733v1` are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Two minor misstatements in Section 3 (p. 4) of `arXiv:1809.07733v1`—the omitted positive leading normalization factor $c > 0$ in the equioscillating polynomial ansatz $q_n(x) = c (x + 1)^{n - k} \prod_{j=1}^k (x - \rho_j)$, and the reversed second inequality $1 - c_4 j^2 / ((\nu + \kappa)\kappa) \le 1 - c_4 j^2 / (\nu\kappa)$ in Lemma 3.8—are documented with explicit compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_1809_07733/Defs.lean`](Papers/arxiv_1809_07733/Defs.lean): Spaces $\mathcal{P}_k$ (`polyDegLe`) and $\mathcal{P}_{n,k}$ (`incompletePoly`), uniform norm $\|f\|_A$ (`supNormOn`), total variation $V_a^b(f)$ (`totalVariationIcc`), open disk with diameter $(0, 1)$ (`openUnitDiameterDisk`), Müntz subspaces (`muntzSpace`), shifted Chebyshev nodes (`alphaNode`, `gammaNode`), and exterior/subinterval bounds (`lemma_3_1`–`lemma_3_5`).
- [`Papers/arxiv_1809_07733/BernsteinHarnack.lean`](Papers/arxiv_1809_07733/BernsteinHarnack.lean): Factorization of polynomials with at most $\kappa$ complex roots in `openUnitDiameterDisk` into a low-degree factor and a factor with nonnegative Bernstein coefficients on $[0, 1]$ (`exists_factor_nonnegBernstein`), and complex Harnack subinterval comparison bounds (`exists_harnack_interval`).
- [`Papers/arxiv_1809_07733/RestrictedZerosBernstein.lean`](Papers/arxiv_1809_07733/RestrictedZerosBernstein.lean): Restricted-zeros Bernstein derivative inequality on $(0, 1)$ (`restricted_zeros_bernstein_bound`, `lemma_3_6`) with explicit absolute constant `restrictedZerosBernsteinConst`.
- [`Papers/arxiv_1809_07733/EquioscillationZeros.lean`](Papers/arxiv_1809_07733/EquioscillationZeros.lean): Equioscillating incomplete polynomials `incompleteEquioscPoly` and Müntz–Chebyshev polynomials `muntzChebyshev`, zero comparison and quadratic gap bounds (`lemma_3_7`, `lemma_3_8_repaired`), and counterexamples (`not_exists_unscaled_incompleteEquioscPoly`, `not_lemma_3_8_second_ineq_same_const`).
- [`Papers/arxiv_1809_07733/MainTheorems.lean`](Papers/arxiv_1809_07733/MainTheorems.lean): Parameterized Müntz–Chebyshev $L^2([0, 1])$ lower bound (`lemma_3_9_of_bernstein`) and two-sided reverse Markov (`theorem_2_1_lower`, `theorem_2_1_of_lemma_3_9`, `theorem_2_1_ennreal_of_lemma_3_9`) and reverse Bernstein (`theorem_2_2_lower`, `theorem_2_2_of_lemma_3_9`, `theorem_2_2_ennreal_of_lemma_3_9`) inequalities.
- [`Papers/arxiv_1809_07733/Results.lean`](Papers/arxiv_1809_07733/Results.lean): Unconditional statements of Lemma 3.9 (`lemma_3_9`), Theorem 2.1 (`theorem_2_1`, `theorem_2_1_ennreal`), Theorem 2.2 (`theorem_2_2`, `theorem_2_2_ennreal`), and concrete non-vacuity witnesses (`nonvacuity_witness_1_1`, `nonvacuity_witness_80_6`).
- `## Formalization Notes`: Formalization notes and formal counterexamples for `arXiv:1809.07733v1`.

## Formalization Notes

The notes below record two minor discrepancies in the compiled text of Tamás Erdélyi, *Reverse Markov- and Bernstein-type inequalities for incomplete polynomials*, `arXiv:1809.07733v1` (`main.tex`).

### 1. Omitted Leading Normalization Factor in the Equioscillating Polynomial $q_n$

- **Compiled location**: Section 3, p. 4 (`main.tex`, lines 158–163).
- **Note**: The preprint introduces $q_n \in \mathcal{P}_n$ as the polynomial of the form
  $$q_n(x) = (x + 1)^{n - k} \prod_{j=1}^k (x - \rho_j)$$
  equioscillating $k + 1$ times between $-1$ and $1$ on $[-1, 1]$ with $q_n(x_j) = (-1)^j = (-1)^j \|q_n\|_{[-1, 1]}$ ($j = 0, 1, \dots, k$). Because a monic ansatz has no free leading coefficient, no such unscaled polynomial can attain both $q_n(1) = 1$ and $q_n(x_1) = -1$ on $[-1, 1]$. For instance, when $k = 1$ and $m = 1$ ($n = 3$), $q(1) = 4(1 - \rho) = 1$ forces $\rho = 3/4$, and then $q(x) + 1 = (x + 1)^2(x - 3/4) + 1 = (x - 1/6)^2(x + 19/12) + 89/432 > 0$ for all $x \in (-1, 1)$.
- **Lean 4 counterexample and formalization**: Proved in [`Papers/arxiv_1809_07733/EquioscillationZeros.lean`](Papers/arxiv_1809_07733/EquioscillationZeros.lean) (`not_exists_unscaled_incompleteEquioscPoly`). Including the unique positive leading normalization factor $c > 0$,
  $$q_n(x) = c (x + 1)^{n - k} \prod_{j=1}^k (x - \rho_j),$$
  makes $q_n$ exist uniquely (`incompleteEquioscPoly`, `exists_equiosc_incompleteEquioscPoly`, `eq_incompleteEquioscPoly_of_equiosc`) without changing the zeros $\rho_1 > \dots > \rho_k$.

### 2. Direction of the Second Inequality in Lemma 3.8

- **Compiled location**: Section 3, Lemma 3.8, p. 4 (`main.tex`, lines 177–187).
- **Note**: For integers $1 \le \kappa \le \nu - 1$ and $c_4 > 0$, Lemma 3.8 states that the zeros $\beta_1 > \dots > \beta_\kappa$ of the normalized Müntz–Chebyshev polynomial $T_{\nu,\kappa}$ in $(0, 1)$ satisfy
  $$\beta_j \le 1 - \frac{c_4 j^2}{(\nu + \kappa)\kappa} \le 1 - \frac{c_4 j^2}{\nu\kappa}, \qquad j = 1, 2, \dots, \kappa.$$
  Since $\kappa \ge 1$ and $c_4 > 0$, we have $(\nu + \kappa)\kappa > \nu\kappa > 0$, so
  $$\frac{c_4 j^2}{(\nu + \kappa)\kappa} < \frac{c_4 j^2}{\nu\kappa} \quad \text{and hence} \quad 1 - \frac{c_4 j^2}{(\nu + \kappa)\kappa} > 1 - \frac{c_4 j^2}{\nu\kappa}.$$
  Thus the second inequality holds in the opposite direction when the same constant $c_4$ is used in both denominators.
- **Lean 4 counterexample and formalization**: Proved in [`Papers/arxiv_1809_07733/EquioscillationZeros.lean`](Papers/arxiv_1809_07733/EquioscillationZeros.lean) (`not_lemma_3_8_second_ineq_same_const`). Because $\nu + \kappa < 2\nu$ for $\kappa \le \nu - 1$, replacing $c_4$ by $c_4 / 2$ in the second denominator (and accounting for the affine rescaling $(1 + \rho_j)/2$ from $[-1, 1]$ to $[0, 1]$) restores the two-step inequality chain in `lemma_3_8_repaired`, which suffices for the proof of Lemma 3.9 (`lemma_3_9`).

## Source & Attribution

- **Title**: *Reverse Markov- and Bernstein-type inequalities for incomplete polynomials*
- **Author(s)**: Tamás Erdélyi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1809.07733v1 (`arXiv:1809.07733v1`); arXiv math.CA (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
