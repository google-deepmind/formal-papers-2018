# Formalization of `arXiv:1809.07705v9`

## Formalization Notes

All entries below refer to the compiled LaTeX source of Absos Ali Shaikh and Mabud Ali Sarkar, *On convergence and rational summation of power series in p-adic field*, `arXiv:1809.07705v9` (2019-10-31; originally submitted 2018-09-19).

---

### 1. Rationality and Congruence Hypotheses in Theorem 4.6 (`arXiv:1809.07705v9`, Section 4, Theorem 4.6)

- **Source location**: Section 4, Theorem 4.6.
- **Note**: Theorem 4.6 states that for $b = 1/N$ ($N \in \mathbb{Z}$, $p \nmid N$) and $X = (u/v)^N - 1$ ($u, v, N \in \mathbb{Z}$ with $\gcd(u, v) = 1$, $p \nmid v$, and $u^N \equiv v^N \pmod p$), the series $B(1/N, p, X) = \sum_{n=0}^\infty \binom{1/N}{n} X^n$ converges to a rational number in $\mathbb{Q}_p$, and similarly converges to a rational number in $\mathbb{R}$ when $X = |(u/v)^N - 1| < 1$ and $v \neq 0$. In the $p$-adic case, the hypothesis $u^N \equiv v^N \pmod p$ implies $|X|_p < 1$ (by Lemma 4.5) and therefore guarantees convergence in $\mathbb{Q}_p$; the sum $y = B(1/N, p, (u/v)^N - 1)$ satisfies $y^N = (u/v)^N$ and $|y - 1|_p < 1$, so $y = \zeta_N (u/v)$ for a unique $N$-th root of unity $\zeta_N \in \mathbb{Z}_p^\times$ satisfying $\zeta_N \equiv v/u \pmod p$. When $u \equiv v \pmod p$, we have $\zeta_N = 1$ and $y = u/v \in \mathbb{Q}$; when $N$ is even and $u \equiv -v \pmod p$ (with $p \nmid N$, so $p$ is odd), we have $\zeta_N = -1$ and $y = -u/v \in \mathbb{Q}$ (for instance, $p = 5$, $N = 2$, $u = 4$, $v = 1$ gives $B(1/2, 5, 15) = -4 \in \mathbb{Q}$). In all other cases where $u^N \equiv v^N \pmod p$ holds (namely $u \not\equiv v \pmod p$ for odd $N$, or $u \not\equiv \pm v \pmod p$ for even $N$), we have $\zeta_N \notin \{\pm 1\}$ and hence $y = \zeta_N (u/v) \notin \mathbb{Q}$ (since $\pm 1$ are the only rational roots of unity). (In addition, $N \neq 0$ is needed for $b = 1/N$, and in the real case with $X = (u/v)^N - 1$ and $|X| < 1$, when $N$ is even and $u/v < 0$ the positive real $N$-th root $(1 + X)^{1/N}$ equals $|u/v| = -u/v$ rather than $u/v$.)
- **Counterexample (`RationalSummation.lean`)**: `Papers.arxiv_1809_07705.erratum_thm_4_6_counterexample` proves that for $p = 7$, $N = 3$, $u = 2$, and $v = 1$, every hypothesis of Theorem 4.6 holds ($7 \nmid 3$, $\gcd(2, 1) = 1$, $7 \nmid 1$, and $2^3 = 8 \equiv 1 = 1^3 \pmod 7$), so $X = (2/1)^3 - 1 = 7$ satisfies $|7|_7 < 1$ and $B(1/3, 7, 7)$ converges in $\mathbb{Q}_7$; however, its sum lies in $1 + 7\mathbb{Z}_7$ and is a non-rational cube root of $8$ in $\mathbb{Q}_7$ rather than an element of $\mathbb{Q}$.
- **Amended statements (`RationalSummation.lean`)**:
  - `Papers.arxiv_1809_07705.thm_4_6_padic`: For prime $p$, $N \neq 0$ with $p \nmid N$, $\gcd(u, v) = 1$, $p \nmid v$, and the strengthened congruence $u \equiv v \pmod p$, the series $B(1/N, p, (u/v)^N - 1)$ converges in $\mathbb{Q}_p$ to the rational number $u/v$ (with reduced denominator $|v|$).
  - `Papers.arxiv_1809_07705.thm_4_6_real`: For $N \neq 0$, $v \neq 0$, and $|(u/v)^N - 1| < 1$, the real series $\sum_{n=0}^\infty \binom{1/N}{n} ((u/v)^N - 1)^n$ converges to $|u/v|$ when $N$ is even and to $u/v$ when $N$ is odd (and equals $u/v$ whenever $0 \le u/v$).

---

### 2. Reversed Inclusion Symbol in Equation (16) (`arXiv:1809.07705v9`, Subsection 4.1, Definition 4.1)

- **Source location**: Subsection 4.1, Definition 4.1, Equation (16).
- **Note**: The surrounding text correctly states that every idele is an adele and not conversely, but Equation (16) prints the reversed set inclusion $\mathfrak{A} \subsetneq \mathfrak{A}^*$.
- **Formalization (`AdelicSeries.lean`)**: `Papers.arxiv_1809_07705.erratum_eq_16_idele_strict_subset_adele` proves that the canonical map `Units.val : NumberField.IdeleGroup ℤ ℚ → NumberField.AdeleRing ℤ ℚ` is injective and its image is a proper subset of the adele ring (`0 ∈ 𝔸[ℤ, ℚ] \ 𝔸[ℤ, ℚ]ˣ`), i.e., $\mathfrak{A}^* \subsetneq \mathfrak{A}$.

---

### 3. Missing Convergence Hypotheses in Theorem 4.13 (`arXiv:1809.07705v9`, Subsection 4.1)

- **Source location**: Subsection 4.1, Theorem 4.13.
- **Note**: Theorem 4.13 states that if $f(x) \in \mathbb{Z}_p[[x]]$, then the sequence $(f(x_\infty), f(x_2), \dots, f(x_p), \dots)$ is an adele whenever $x = (x_\infty, x_2, \dots, x_p, \dots)$ is an adele. Being an adele only implies $|x_p|_p \le 1$ for all but finitely many primes $p$, whereas Lemma 4.1 requires $|x_p|_p < 1$ at every prime $p$ (and no growth hypothesis is imposed on $x_\infty$ or at the finitely many primes where $|x_p|_p > 1$).
- **Counterexample (`AdelicSeries.lean`)**: `Papers.arxiv_1809_07705.erratum_thm_4_13_counterexample` proves that for $f(X) = \sum_{n=0}^\infty X^n \in \mathbb{Z}[[X]]$ (whose coefficients lie in $\mathbb{Z}_p$ for every prime $p$) and the principal adele $x = \mathrm{algebraMap}\ \mathbb{Q}\ \mathbb{A}[\mathbb{Z}, \mathbb{Q}]\ 1 = (1, 1, 1, \dots)$, the series $\sum_{n=0}^\infty f_n x_v^n$ fails to be summable both in $\mathbb{R}$ and in $\mathbb{Q}_p$ for every prime $p$.
- **Amended statement (`AdelicSeries.lean`)**: `Papers.arxiv_1809_07705.thm_4_13_adele_of_powerSeries` proves that if $f_\infty \in \mathbb{R}[[X]]$ and $f_p \in \mathbb{Z}_p[[X]]$ for every prime $p$, and if $x \in \mathbb{A}[\mathbb{Z}, \mathbb{Q}]$ satisfies `Summable (fun n ↦ f_inf.coeff n * (adeleRealPart x) ^ n)` and $\|x_p\| < 1$ at every prime $p$, then $f_p(x_p)$ converges in $\mathbb{Q}_p$ with $\|f_p(x_p)\| \le 1$ for every prime $p$, and $(f_\infty(x_\infty), (f_p(x_p))_p)$ defines an adele in $\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$.

---

### 4. Minor Typographical Misprints in Intermediate Displays (`arXiv:1809.07705v9`, Section 4 and Subsection 4.1)

- **Equation (13) (Section 4, proof of Theorem 4.9)**: In the second displayed summand of Equation (13), $[(3\gamma+\delta)!]$ is printed without its outer exponent $\gamma$ (compare Equation (14), where it appears as $[(\gamma(n+1)+\delta)!]^\gamma$ for $n = 2$), and a $+$ sign is omitted between the first and second brackets. Both `summationFormulaTerm_eq_sub` and `thm_4_9_real` / `thm_4_9_padic` in [`HyperfactorialSeries.lean`](Papers/arxiv_1809_07705/HyperfactorialSeries.lean) use the exact formula of Equation (14).
- **Unnumbered display following Equation (22) at `main.tex:377` (Subsection 4.1, proof of Theorem 4.12)**: The hypergeometric specialization at $b = c$, $\sum_{n=0}^\infty \frac{(a)_n}{n!} x^n$, is written as $(1 + x)^a$ rather than $(1 - x)^{-a}$ (since $(a)_n / n! = (-1)^n \binom{-a}{n}$). In [`AdelicSeries.lean`](Papers/arxiv_1809_07705/AdelicSeries.lean), `ordinaryHypergeometricCoefficient_eq_choose_neg` and `thm_4_12_idele_of_hypergeom` prove and use the exact identity $\sum_{n=0}^\infty \frac{(a)_n}{n!} x^n = \sum_{n=0}^\infty \binom{-a}{n} (-x)^n = (1 - x)^{-a}$.

---

### 5. Implicit Lower Bound on $N$ in Theorems 4.8 and 4.9 (`arXiv:1809.07705v9`, Section 4)

- **Source location**: Section 4, Theorems 4.8 and 4.9.
- **Note**: Theorems 4.8 and 4.9 state the convergence of $\phi_{\gamma,\delta}^{\epsilon,q}(x)$ and the telescoping summation formula without explicitly quantifying $N \in \mathbb{N}$ (though the text notes $N > 1$ around Equation (4) when motivating real convergence). If $N = 0$, the denominator becomes $q + 1$, and the real series diverges for $|x| \ge 1$. For every $N \ge 1$, the bound $((\gamma n+\delta)!)^{\gamma n+\delta} \le q + ((\gamma n+\delta)!)^{N(\gamma n+\delta)}$ holds over $\mathbb{R}$ and yields comparison with $\sum_n R^{\gamma n+\delta} / (\gamma n+\delta)!$, while $p$-adic convergence holds for all $N \ge 1$ as well. Accordingly, `thm_4_8_real`, `thm_4_8_padic`, `thm_4_9_real`, and `thm_4_9_padic` impose `hN : 1 ≤ N`.

---

### 6. Polynomial Hypotheses in Corollary 4.8.1 (`arXiv:1809.07705v9`, Section 4)

- **Source location**: Section 4, Corollary 4.8.1.
- **Note**: Corollary 4.8.1 replaces $N$ by a polynomial $P_k(n)$ of degree $k$ without explicitly specifying non-negativity of its coefficients or $k \ge 1$ (for instance, a constant polynomial $P_0 \equiv 0$ reduces to the divergent $N = 0$ case over $\mathbb{R}$ when $|x| \ge 1$). In `HyperfactorialSeries.lean`, `cor_4_8_1_real` and `cor_4_8_1_padic` take `P : Polynomial ℕ` with `hP : 1 ≤ P.degree`, ensuring `1 ≤ P.eval n` for all $n \ge 1$ and `2 ≤ P.eval n` for all $n \ge 2$.

## Source & Attribution

- **Title**: *On convergence and rational summation of power series in p-adic field*
- **Author(s)**: Absos Ali Shaikh, Mabud Ali Sarkar
- **Copyright**: Copyright © 2018 Absos Ali Shaikh, Mabud Ali Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1809.07705 (`arXiv:1809.07705v9`); arXiv math.NT (2018; updated 2019-10-31)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Absos Ali Shaikh and Mabud Ali Sarkar, *On convergence and rational summation of power series in p-adic field* (`arXiv:1809.07705v9`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_1809_07705` and are stated on canonical `Mathlib` and `TauCeti` carriers:
- $\mathbb{Q}_p$ (`Padic p`) and $\mathbb{Z}_p$ (`PadicInt p`),
- `PowerSeries` and `PowerSeries.binomialSeries`,
- `ordinaryHypergeometricCoefficient` and `ascPochhammer` / `descPochhammer`,
- `NumberField.AdeleRing ℤ ℚ` ($\mathbb{A}[\mathbb{Z}, \mathbb{Q}]$) and `NumberField.IdeleGroup ℤ ℚ` ($\mathbb{A}[\mathbb{Z}, \mathbb{Q}]^\times$).

Three statements in `arXiv:1809.07705v9` (Theorem 4.6 over $\mathbb{Q}_p$, Equation (16), and Theorem 4.13) require corrected hypotheses or reversed set inclusion as written; for each of these, the formalization provides both a Lean counterexample on genuine carriers and a proof of the sharp amended statement (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | Archimedean and $p$-adic absolute values on $\mathbb{Q}$, Example 2.1, Hensel square root $\sqrt{-7} \in \mathbb{Q}_2$ | [`Basic.lean`](Papers/arxiv_1809_07705/Basic.lean) | `usualAbsRat`, `padicAbsRat`, `example_2_1`, `isSquare_neg_seven_padicTwo` |
| Section 3 | $p$-adic valuation formula, Example 3.1, general $p$-adic series convergence criterion | [`Basic.lean`](Papers/arxiv_1809_07705/Basic.lean) | `padicAbsRat_eq_zpow_neg_padicValRat`, `example_3_1`, `padic_powerSeries_summable_iff` |
| Section 4 (Preliminaries) | Lemmas 4.1–4.2 ($\mathbb{Z}_p[[X]]$ convergence on $|x|_p < 1$; $\binom{b}{n} \in \mathbb{Z}_p$), Theorem 4.3 (convergence radii of $\sum \binom{b}{n} x^n$), Lemmas 4.4–4.5 | [`Basic.lean`](Papers/arxiv_1809_07705/Basic.lean) | `lemma_4_1_onOpenDisc`, `lemma_4_1_summable_of_padicInt_powerSeries`, `lemma_4_2_choose_mem_padicInt`, `thm_4_3_real_radius_eq_one`, `thm_4_3_padic_radius_eq_one`, `thm_4_3_common_convergence_set`, `lemma_4_4_powerSeries_eq_of_eqOn_ball`, `lemma_4_5_norm_pow_sub_one_lt_one_iff` |
| Section 4 (Rational Summation) | Theorem 4.6 (counterexample & sharp $p$-adic/real repairs), Theorem 4.7 (rational sum transfer), Theorem 4.8 (convergence of $\phi_{\gamma,\delta}^{\epsilon,q}(x)$) | [`RationalSummation.lean`](Papers/arxiv_1809_07705/RationalSummation.lean) | `erratum_thm_4_6_counterexample`, `thm_4_6_padic`, `thm_4_6_real`, `thm_4_7_rational_sum_transfer`, `phiTerm`, `thm_4_8_real`, `thm_4_8_padic` |
| Section 4 (Hyperfactorial Formulas) | Corollary 4.8.1 (polynomial exponents $P_k(n)(\gamma n+\delta)$) and Theorem 4.9 (telescoping rational summation formula) | [`HyperfactorialSeries.lean`](Papers/arxiv_1809_07705/HyperfactorialSeries.lean) | `cor_4_8_1_real`, `cor_4_8_1_padic`, `summationFormulaTerm`, `summationFormulaTerm_eq_sub`, `thm_4_9_real`, `thm_4_9_padic` |
| Subsection 4.1 (Adelic Aspect) | Definition 4.1 ($\mathbb{A}[\mathbb{Z},\mathbb{Q}]$, $\mathbb{A}[\mathbb{Z},\mathbb{Q}]^\times$, $\mathfrak{A}^\circ$, sequential convergence), Eq. (16) formalization note, Lemma 4.10, Theorem 4.11, Theorem 4.12, Theorem 4.13 (counterexample & repair) | [`AdelicSeries.lean`](Papers/arxiv_1809_07705/AdelicSeries.lean) | `adeleRealPart`, `adelePadicPart`, `mkAdele`, `erratum_eq_16_idele_strict_subset_adele`, `integralAdeleSubring`, `isOpen_integralAdeleSubring`, `tendsto_adele_iff`, `lemma_4_10_norm_add_eq_max_of_norm_ne`, `thm_4_11_adele_of_binomialTail`, `thm_4_12_idele_of_hypergeom`, `erratum_thm_4_13_counterexample`, `thm_4_13_adele_of_powerSeries` |
