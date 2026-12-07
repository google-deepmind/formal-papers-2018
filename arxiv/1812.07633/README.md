# Faulhaber and Bernoulli

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ryan Zielinski, *Faulhaber and Bernoulli* (`arXiv:1812.07633v1`, *Fibonacci Quart.* 57 (2019), no. 1, 32-34).

## Formalization Notes

None. All compiled equations, intermediate derivations, and conclusions in Ryan Zielinski, *Faulhaber and Bernoulli* (`arXiv:1812.07633v1`, *Fibonacci Quart.* 57 (2019), no. 1, 32-34) formalize directly as stated.

## Source & Attribution

- **Title**: *Faulhaber and Bernoulli*
- **Author(s)**: Ryan Zielinski
- **Copyright**: Copyright © 2018 Ryan Zielinski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.07633 (`arXiv:1812.07633v1`); Fibonacci Quart. 57 (2019), no. 1, 32-34
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate identities, and theorems in `arXiv:1812.07633v1` are formalized inside `namespace Papers.arxiv_1812_07633` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Telescoping and triangular-power identities** (`Papers/arxiv_1812_07633/TelescopingIdentities.lean`):
  - Defines the rational power sum $\sum_{k=1}^n k^m$ (`powerSum`), the $n$-th triangular number $\frac{n(n+1)}{2}$ (`triangularNumber`), and the triangular polynomial $\frac{1}{2}X(X+1) \in \mathbb{Q}[X]$ (`triangularPoly`).
  - Proves the expanded square formula $\left(\sum_{k=1}^n k\right)^2 = \frac{n^2 + 2n^3 + n^4}{4}$ (`triangularNumber_sq_expand`), the sum-of-cubes identity $\sum_{k=1}^n k^3 = \left(\frac{n(n+1)}{2}\right)^2 = \left(\sum_{k=1}^n k\right)^2$ (`powerSum_three`, `powerSum_three_eq_powerSum_one_sq`), Pascal's telescoping identity (`triangular_pow_telescoping`, `triangular_pow_telescoping_three`), the binomial difference factorization (`triangular_diff_factor`, `one_add_pow_sub_neg_one_add_pow`), the general odd- and even-exponent triangular-power identities (`two_pow_mul_triangular_pow`, `two_pow_mul_triangular_pow_odd`, `two_pow_mul_triangular_pow_even`), and the five explicit cases for $2 \le m \le 6$ (`triangular_pow_two_eq` through `triangular_pow_six_eq`).
- **Faulhaber's formula for odd power sums** (`Papers/arxiv_1812_07633/FaulhaberPolynomial.lean`):
  - Proves the explicit formulas for $\sum_{k=1}^n k^5$ (`powerSum_five`) and $\sum_{k=1}^n k^7$ (`powerSum_seven`).
  - Constructs the inductive rational polynomial $Q_m(X) \in \mathbb{Q}[X]$ (`faulhaberInnerPoly`) and proves $\sum_{k=1}^n k^{2m+1} = \frac{1}{m+1} Q_m(T_n) T_n^2$ for all $m \ge 1$ (`faulhaber_odd_powerSum`), together with the expanded form with rational coefficients $a_2, \dots, a_{m-1}$ for all $m \ge 3$ (`faulhaber_formula_expanded`).
  - Forms the composite polynomial `faulhaberPoly m` in $n$, proves `X ^ 2 ∣ faulhaberPoly m` (`X_sq_dvd_faulhaberPoly`), and shows that its linear coefficient vanishes (`coeff_one_faulhaberPoly`).
- **Bernoulli expansion and vanishing of odd Bernoulli numbers** (`Papers/arxiv_1812_07633/OddBernoulliZero.lean`):
  - Verifies the defining recurrence $\sum_{k=0}^n \binom{n+1}{k} B_k = 0$ ($n \ge 1$) and initial values $B_0 = 1$, $B_1 = -\frac{1}{2}$, $B_3 = B_5 = 0$ (`bernoulli_recurrence`, `bernoulli_one_eq`, `bernoulli_three_eq`, `bernoulli_five_eq`).
  - Proves the Bernoulli power-sum formula for $\sum_{k=1}^n k^{2m+1}$ (`bernoulli_odd_powerSum`, `bernoulliPowerSumPoly`) and extracts its linear coefficient $-\frac{1}{2m+2}\binom{2m+2}{2m+1} B_{2m+1}$ (`coeff_one_bernoulliPowerSumPoly`).
  - Equates the Faulhaber and Bernoulli polynomials (`faulhaberPoly_eq_bernoulliPowerSumPoly`) and compares coefficients of $n$ to prove $B_{2m+1} = 0$ for all $m \ge 3$ (`bernoulli_two_mul_add_one_eq_zero`, `bernoulli_odd_ge_seven_eq_zero`).

## Module Map

- `Papers/arxiv_1812_07633.lean` — root umbrella exporting all formalized modules.
- `Papers/arxiv_1812_07633/TelescopingIdentities.lean` — power sums, triangular numbers, Pascal's telescoping sum, and triangular-power identities.
- `Papers/arxiv_1812_07633/FaulhaberPolynomial.lean` — inductive Faulhaber polynomial representation for odd power sums and vanishing of its linear term in $n$.
- `Papers/arxiv_1812_07633/OddBernoulliZero.lean` — Bernoulli recurrence, Bernoulli power-sum polynomial, and proof that $B_{2m+1} = 0$ for all $m \ge 3$.
- `## Formalization Notes` — formalization notes and statement check for `arXiv:1812.07633v1`.
