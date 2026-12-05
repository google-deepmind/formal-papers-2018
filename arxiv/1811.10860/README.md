# Formalization of `arXiv:1811.10860v1` in Lean 4

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of
Dagnachew Jenber Negash, *An Explicit Identity to Solve Sums of Powers of Complex Functions*,
`arXiv:1811.10860v1`.

### 1. Alternating Telescoping Identity in Theorem 3 (`main.tex`, lines 253–265, Eq. `(2)`)

- **Compiled source statement**: For all $n, k \in \mathbb{N}$ and $a, d \in \mathbb{C}$ with
  $d \neq 0$, Eq. `(2)` states
  $$\sum_{j=0}^{k} (-1)^j \binom{k+1}{j} d^{k+1-j} T_{j,n}(a,d)
    = (-1)^k \left[(a + n d - d)^{k+1} - (a - d)^{k+1}\right],$$
  where $T_{j,n}(a,d) = \sum_{r=0}^{n-1} (-1)^r (a + r d)^j$. (Line 259 also prints $(k+1-r)!$
  in the denominator of $\binom{k+1}{j}$ in place of $(k+1-j)!$.)
- **Note**: Because $(-1)^r B_r - (-1)^r B_{r-1} = (-1)^r B_r + (-1)^{r-1} B_{r-1}$ does
  not telescope without alternating signs, telescoping $(-1)^r (B_r + B_{r-1})$ leaves the
  leading $j = k + 1$ term $2 T_{k+1,n}(a,d)$ as well as a $(-1)^{n-1}$ sign on $(a + n d - d)^{k+1}$.
  While Eq. `(2)` holds at $n = 1$, it fails for $n \ge 2$.
- **Lean counterexample**: `Papers.arxiv_1811_10860.theorem3_counterexample` (`Preliminaries.lean`)
  verifies that at $n = 2, k = 0, a = 0, d = 1$ (with $d \neq 0$), the left-hand side of Eq. `(2)`
  equals $0$ while the right-hand side equals $2$.
- **Sharp amended statement**: `Papers.arxiv_1811_10860.sum_choose_mul_pow_mul_altPowerSum`
  (`Preliminaries.lean`) proves Wiener's alternating identity for all $n \ge 1$, $k \in \mathbb{N}$,
  and $a, d \in \mathbb{C}$:
  $$\sum_{j=0}^{k} (-1)^j \binom{k+1}{j} d^{k+1-j} T_{j,n}(a,d)
    = (-1)^k \left[ 2 T_{k+1,n}(a,d) - (-1)^{n-1}(a + n d - d)^{k+1} - (a - d)^{k+1} \right].$$

### 2. Lower Index Bound in Theorem 4 (`main.tex`, line 270 vs. line 527, Eq. `(3)`)

- **Compiled source statement**: Line 270 states Eq. `(3)` for $k = 2, 3, 4, \dots$ and
  $n = k + 1, k + 2, \dots$.
- **Note**: At $k = 2$, the term $S^{k-3}_k = S^{-1}_2$ is outside the domain of the
  eliminated sequence $S^{(p)}_r$ ($p \ge 0$). Line 527 in the proof of Theorem 4 already gives
  the intended range $k = 3, 4, 5, \dots$.
- **Lean formalization**: `Papers.arxiv_1811_10860.iteratedS_recurrence` (`Elimination.lean`)
  proves Eq. `(3)` for all $k \ge 3$ and $n \ge k + 1$.

### 3. Closed-Form Expansion for $m \ge 2$ in Theorem 5 (`main.tex`, lines 537–541, Eq. `(4)`)

- **Compiled source statement**: For $n = 4, 5, 6, 7, \dots$ (and $0 \le m \le n - 3$), Eq. `(4)`
  states
  $$S^{(n-3)}_n = \sum_{i=0}^{m} \binom{m}{i} \left(\frac{d}{2}\right)^i \frac{n!}{(n-i)!}
    (-1)^i S^{n-3-m}_{n-i}.$$
- **Note**: Eq. `(4)` holds for $m = 0$ and $m = 1$ (since $\binom{n}{n-2} \frac{1}{n-1}
  = \frac{n}{2}$). However, in the second expansion step on line 544, $S^{n-4}_n$ is expanded as
  $-\frac{n}{2} d S^{n-5}_{n-1} + S^{n-5}_n$ rather than applying Eq. `(3)` at $k = n - 2$, which
  gives $-\frac{n(n-1)}{6} d^2 S^{n-5}_{n-2} + S^{n-5}_n$. Consequently, Eq. `(4)` fails whenever
  $m \ge 2$ ($n \ge 5$).
- **Lean counterexample**: `Papers.arxiv_1811_10860.theorem5_counterexample` (`Elimination.lean`)
  verifies that at $n = 5, m = 2, k = 1, a = 1, d = 1$, the true value $S^{(2)}_5$ equals $5$,
  whereas the right-hand side of Eq. `(4)` evaluates to $-10$.
- **Sharp amended statement**: `Papers.arxiv_1811_10860.iteratedS_eq_sum_bernoulli`
  (`Elimination.lean`) proves that for all $n \ge 3$ and $a, d \in \mathbb{C}$, $k \in \mathbb{N}$,
  $$S^{(n-3)}_n = \sum_{i=0}^{n-3} \binom{n}{i} B_i \, d^i \, S_{n-i},$$
  where $B_i$ is the $i$-th Bernoulli number ($B_0 = 1, B_1 = -1/2, B_2 = 1/6, \dots$).

### 4. Power-Sum Identities for $n \ge 5$ in Theorem 6, Corollary 1, and Examples 1–2 (`main.tex`, lines 586–641, Eqs. `(5)`–`(7)`)

- **Compiled source statements**: Theorem 6 (Eq. `(5)`) substitutes Eq. `(4)` into the intermediate
  identity $\sum_{r=1}^k (a + (r-1)d)^{n-1} = \frac{1}{n d} S^{(n-3)}_n$ (line 593); Corollary 1
  (Eq. `(6)`), Example 1 ($n = 3001, a = d = 1$), and Example 2 ($d = 1, a = x + i y$) specialize
  Eq. `(5)` at $m = n - 3$.
- **Note**: The intermediate identity $\sum_{r=1}^k (a + (r-1)d)^{n-1} = \frac{1}{n d}
  S^{(n-3)}_n$, the $m \in \{0, 1\}$ cases of Theorem 6, and the $n = 4$ cases of Corollary 1 and
  Example 2 all hold. For $n \ge 5$ ($m = n - 3 \ge 2$), Eqs. `(5)` and `(6)` inherit the
  coefficient discrepancy from Theorem 5.
- **Lean counterexamples**: `Papers.arxiv_1811_10860.theorem6_counterexample`,
  `Papers.arxiv_1811_10860.corollary1_counterexample`, and
  `Papers.arxiv_1811_10860.example2_counterexample` (`MainIdentity.lean`) exhibit explicit
  discrepancies at $n = 5, k = 1, a = 1, d = 1$ (where $\frac{1}{4! 2!} \sum_{r=1}^1 1^4 = 1/48$
  while the right-hand side of Eq. `(6)` equals $-1/24$).
- **Sharp amended statements**:
  - `Papers.arxiv_1811_10860.powerSum_eq_iteratedS_div`: intermediate identity
    $\sum_{r=1}^k (a + (r-1)d)^{n-1} = \frac{1}{n d} S^{(n-3)}_n$ for all $n \ge 3$ and $d \neq 0$;
  - `Papers.arxiv_1811_10860.powerSum_eq_sum_bernoulli`: repaired Eq. `(5)` using Bernoulli
    numbers $B_i$;
  - `Papers.arxiv_1811_10860.corollary1_bernoulli_repaired`,
    `Papers.arxiv_1811_10860.example1_bernoulli_repaired`, and
    `Papers.arxiv_1811_10860.example2_bernoulli_repaired`: amended Corollary 1 and Examples 1–2.

### 5. Alternating Power-Sum Identities in Theorem 7 and Corollary 2 (`main.tex`, lines 643–662, Eqs. `(8)`–`(10)`)

- **Compiled source statements**: Theorem 7 (Eq. `(8)`) and Corollary 2 (Eqs. `(9)`–`(10)`) solve
  the linear system induced by Theorem 3 (Eq. `(2)`) to express
  $\sum_{r=1}^k (-1)^{r-1} (a + (r-1)d)^{n-1}$.
- **Note**: Because Theorem 7 and Corollary 2 are derived directly from Eq. `(2)` (which
  omits $2 T_{r,k}(a,d)$ and replaces $-(-1)^{k-1}$ by $+1$) as well as Eq. `(4)` for $n \ge 5$,
  Eqs. `(9)`–`(10)` fail already at $n = 4, k = 2, a = 0, d = 1$ (where $m = n - 3 = 1$), and
  Eq. `(8)` fails at $n = 4, m = 1, k = 3, a = 0, d = 1$.
- **Lean counterexamples**: `Papers.arxiv_1811_10860.corollary2_counterexample` (`MainIdentity.lean`)
  verifies that at $n = 4, k = 2, a = 0, d = 1$, the alternating sum $\sum_{r=1}^2 (-1)^{r-1} (r-1)^3$
  equals $-1$, whereas the right-hand side of Eqs. `(9)`–`(10)` evaluates to $+1$;
  `Papers.arxiv_1811_10860.theorem7_counterexample` (`MainIdentity.lean`) verifies that at
  $n = 4, m = 1, k = 3, a = 0, d = 1$, the alternating sum $\sum_{r=1}^3 (-1)^{r-1} (r-1)^3$ equals
  $7$, whereas the right-hand side of Eq. `(8)` evaluates to $-9$.
- **Sharp amended statements**: `Papers.arxiv_1811_10860.altPowerSum_eq_bernoulli_even` and
  `Papers.arxiv_1811_10860.altPowerSum_eq_bernoulli_odd` (`MainIdentity.lean`) split the
  alternating progression into even- and odd-index subprogressions of common difference $2d \neq 0$
  and apply `powerSum_eq_sum_bernoulli` to obtain closed-form identities without lower-order
  alternating sums.

## Source & Attribution

- **Title**: *An Explicit Identity to solve sums of Powers of Complex Functions*
- **Author(s)**: Dagnachew Jenber Negash
- **Copyright**: Copyright © 2018 Dagnachew Jenber Negash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.10860 (`arXiv:1811.10860v1`); arXiv math.HO (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This library formalizes Dagnachew Jenber Negash, *An Explicit Identity to Solve Sums of Powers of
Complex Functions* (`arXiv:1811.10860v1`, `main.tex`), in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every compiled result in Sections 2 and 3 (–) is formalized inside
`namespace Papers.arxiv_1811_10860` on canonical `Mathlib` carriers (`ℂ`, `Finset.sum`,
`Nat.choose`, `Matrix`, `Matrix.det`, `Matrix.cramer`, and `bernoulli`):

- All valid claims in the source (Theorems 1, 2, and 4; the intermediate Cramer elimination
  formula $\sum_{r=1}^k (a+(r-1)d)^{n-1} = \frac{1}{nd} S^{(n-3)}_n$; the $m \in \{0, 1\}$ cases
  of Theorems 5 and 6; and the $n = 4$ cases of Corollary 1 and Example 2) are proved directly.
- Where compiled statements contain algebraic discrepancies (Theorem 3 for $n \ge 2$, Theorem 5
  for $m \ge 2$, Theorem 6 / Corollary 1 / Examples 1–2 for $n \ge 5$, and Theorem 7 /
  Corollary 2 for $k \ge 2$), the library proves explicit Lean counterexamples alongside the
  sharp amended identities; see `## Formalization Notes`.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1811_10860.lean` | Umbrella | Public re-export of all paper formalization modules |
| `Papers/arxiv_1811_10860/Preliminaries.lean` | Section 2 | Power sums $L_{j,n}(a,d)$, alternating power sums $T_{j,n}(a,d)$, Theorem 1 (`sum_choose_mul_pow_mul_powerSum`), Theorem 2 (`powerSumMatrix_mulVec`, `det_powerSumMatrix`, `powerSumVec_eq_cramer`), and Theorem 3 counterexample & Wiener repair (`theorem3_counterexample`, `sum_choose_mul_pow_mul_altPowerSum`) |
| `Papers/arxiv_1811_10860/Elimination.lean` | Section 3 | Eliminated sequences `baseS` and `iteratedS`, explicit Gaussian row-reduction matrices `elimMatrix`, Cramer determinant formula (`det_cramerMatrix_eq`), Theorem 4 (`iteratedS_recurrence`), Theorem 5 `m = 0, 1` cases, counterexample at `m = 2`, and sharp Bernoulli expansion (`iteratedS_eq_sum_bernoulli`) |
| `Papers/arxiv_1811_10860/MainIdentity.lean` | Section 3 | Theorem 6 (`powerSum_eq_iteratedS_div`, `powerSum_eq_sum_bernoulli`), Corollary 1 (`corollary1_at_four`, `corollary1_counterexample`, `corollary1_bernoulli_repaired`), Examples 1 and 2 (`example1_bernoulli_repaired`, `example2_bernoulli_repaired`), and Theorem 7 / Corollary 2 counterexamples & even/odd Bernoulli repairs (`altPowerSum_eq_bernoulli_even`, `altPowerSum_eq_bernoulli_odd`) |
| `## Formalization Notes` | Formalization Notes | Detailed formalization notes, counterexamples, and amended statements |
