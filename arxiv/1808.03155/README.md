# Efficient Methods in Counting Generalized Necklaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **V. Ch. Venkaiah**, *Efficient Methods in Counting Generalized Necklaces*,
`arXiv:1808.03155v1` (2018).

## Formalization Notes

The notes below record one typographical slip and one precision clarification encountered when
formalizing V. Ch. Venkaiah, *Efficient Methods in Counting Generalized Necklaces*,
`arXiv:1808.03155v1`.

### 1. Unbound Symbol $m$ in Moreau's Classical Necklace Formula (`main.tex`, Section 1, line 59)

- **Source location (`arXiv:1808.03155v1`)**: Section 1 (*Introduction*), `main.tex`, lines 56–61:
  > The number of $q-$ary necklaces of length $n$ is given by the formula [1, 2, 4]
  > $$N_q(n) = \frac{1}{n} \sum_{d \mid n} \varphi(m/d) q^d$$
  > where $\varphi$ is the Euler's totient function.
- **Mathematical note**: The numerator of the argument to Euler's totient function is printed as an
  unbound symbol $m$ rather than the necklace length $n$. When $m \neq n$, the expression does not
  in general count $q$-ary necklaces of length $n$, even when every divisor $d \mid n$ divides $m$
  and $n$ divides the resulting sum so that all divisions are exact integers.
- **Lean counterexample**: `Papers.arxiv_1808_03155.erratum_necklace_unbound_m_counterexample` in
  `Papers/arxiv_1808_03155/GeneralizedNecklaces.lean` instantiates the paper's Example 1 alphabet
  $\mathbb{F}_5$ (`ZMod 5`, prime size $q = 5$) and necklace length $n = 2 > 0$ with $m = 6$
  (for which every $d \in \{1, 2\}$ divides $m$ exactly). Over $\mathbb{Q}$,
  `Papers.arxiv_1808_03155.paperUnrepairedNecklaceExpr 5 2 6` evaluates to
  $$\frac{1}{2}\bigl(\varphi(6/1)\cdot 5^1 + \varphi(6/2)\cdot 5^2\bigr) = \frac{2 \cdot 5 + 2 \cdot 25}{2} = 30,$$
  whereas the actual number of $5$-ary necklaces of length $2$ is
  `Fintype.card (Necklace (ZMod 5) 2) = 15`.
- **Formalized statement**: Replacing $m/d$ by $n/d$ yields Moreau's formula
  $$N_q(n) = \frac{1}{n} \sum_{d \mid n} \varphi(n/d) q^d \quad (n > 0),$$
  proved for every finite alphabet in `card_necklace_eq_rat` / `card_necklace_eq_nat`
  (`PaperLib/Combinatorics/Words/Necklace.lean`) and
  `Papers.arxiv_1808_03155.card_necklace_eq_moreauFormula`
  (`Papers/arxiv_1808_03155/GeneralizedNecklaces.lean`).

### 2. Regime of the Section 4 Comparative Reduction Bound (`main.tex`, Section 4, lines 420–427)

- **Source location (`arXiv:1808.03155v1`)**: Section 4 (*Conclusions*), `main.tex`, lines 420–427,
  which summarizes the proposed algorithms as reducing computational effort by more than $50\%$
  compared with direct evaluation.
- **Formalized statement**: In `Papers/arxiv_1808_03155/Algorithms.lean`, the comparative bound is
  formalized specifically on field-unit exponentiations:
  `Papers.arxiv_1808_03155.two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_iff` proves the exact
  necessary-and-sufficient criterion
  $$\mathrm{ord}(c) \cdot n + (|F| - 1) \cdot \tau(n) < (|F| - 1) \cdot \mathrm{ord}(c) \cdot n$$
  (where $\tau(n) = |n.\mathrm{divisors}|$) for Algorithm 2 to use strictly fewer than half as many
  field-unit exponentiations as direct evaluation, and
  `Papers.arxiv_1808_03155.two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps` shows that this
  holds unconditionally whenever $|F| \ge 4$ and $\mathrm{ord}(c) \ge 2$ (as well as whenever
  $|F| \ge 3$ and $\mathrm{ord}(c) \cdot n > 4$).

## Source & Attribution

- **Title**: *Efficient Methods in Counting Generalized Necklaces*
- **Author**: V. Ch. Venkaiah (School of Computer and Information Sciences, University of Hyderabad)
- **Copyright**: Copyright © 2018 V. Ch. Venkaiah, retained under the license below.
- **Source**: [https://arxiv.org/abs/1808.03155](https://arxiv.org/abs/1808.03155) (`arXiv:1808.03155v1`, submitted 2018-08-08, `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1808_03155/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:1808.03155v1`, translating its definitions, enumeration formulas, evaluation algorithms, operation-count analyses, and examples into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every mathematical definition, Burnside enumeration identity, amortized evaluation algorithm,
operation-count bound, and worked example in `arXiv:1808.03155v1` is formalized and proved in
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external
`megatheorem` axioms and no unproven conditional hypotheses are used.

While `arXiv:1808.03155v1` states its formulas over a prime field $\mathbb{F}_q$ of prime size $q$,
all quotient constructions, Burnside counting identities ($N_q(n)$, $b(n, q)$, $d(n, q)$, and
$e(n, q)$), and amortized algorithms (`evalDirect`, `evalAlg1`, `evalAlg2`) are proved at natural
generality over any finite field `F` (`[Field F] [Fintype F]`), alongside the explicit prime-field
specialization `evalAlg2Prime` iterating over integer representatives `1 ≤ t < q` in `ZMod q`.

## Section-to-Module Mapping

| Source section (`main.tex`, `arXiv:1808.03155v1`) | Lean module(s) | Formalized content |
|:--- |:--- |:--- |
| Section 1 (`lines 52–62`): Classical $q$-ary necklaces & Moreau formula $N_q(n)$ | `PaperLib.Combinatorics.Words.Necklace`, `Papers.arxiv_1808_03155.GeneralizedNecklaces` | `Necklace α n`, Burnside–Moreau enumeration `Papers.arxiv_1808_03155.card_necklace_eq_moreauFormula` (`card_necklace_eq_rat`, `card_necklace_eq_nat`), and statement-discrepancy witness `Papers.arxiv_1808_03155.erratum_necklace_unbound_m_counterexample` |
| Section 1 (`lines 63–73`, `175–189`): Three categories of generalized necklaces & formulas $b(n, q)$, $d(n, q)$ | `Papers.arxiv_1808_03155.GeneralizedNecklaces` | `Papers.arxiv_1808_03155.FirstCategoryNecklace`, `Papers.arxiv_1808_03155.SecondCategoryNecklace`, `Papers.arxiv_1808_03155.ThirdCategoryNecklace`, step-closure equivalences (`*_eq_eqvGen`), and Burnside proofs `Papers.arxiv_1808_03155.card_firstCategoryNecklace_eq_bFormula` and `Papers.arxiv_1808_03155.card_secondCategoryNecklace_eq_dFormula` |
| Section 1 (`lines 75–174`): Examples 1–5 over $\mathbb{F}_5$ and $\mathbb{F}_{11}$ | `Papers.arxiv_1808_03155.Examples`, `Papers.arxiv_1808_03155.GeneralizedNecklaces` | Degree-$< 2$ polynomial model `Papers.arxiv_1808_03155.linPoly`, exact verification of all 39 explicit equivalence classes (`ex1_orbits`–`ex5_orbits`, `ex1_partition`–`ex5_partition`) and class counts |
| Section 2 (`lines 199–218`): Quasi-twisted codes & third-category formula $e(n, q)$ | `PaperLib.InformationTheory.Coding.ConstacyclicCode`, `Papers.arxiv_1808_03155.GeneralizedNecklaces` | `TauCeti.constacyclicShiftEquiv`, `TauCeti.constacyclicScaledFixedEquiv`, `TauCeti.IsQuasiTwistedCode`, `Papers.arxiv_1808_03155.quasiTwistedCode_specializations`, and Burnside proof `Papers.arxiv_1808_03155.card_thirdCategoryNecklace_eq_eFormula` (`Papers.arxiv_1808_03155.card_thirdCategoryNecklace_eq_nat`) |
| Abstract (`lines 31–48`) & Section 2 (`lines 219–301`): Example 6 & direct evaluation complexity | `Papers.arxiv_1808_03155.Algorithms`, `Papers.arxiv_1808_03155.Examples` | `Papers.arxiv_1808_03155.evalDirect`, `Papers.arxiv_1808_03155.evalDirect_val_eq_card`, `Papers.arxiv_1808_03155.evalDirect_fieldExps`, `Papers.arxiv_1808_03155.evalDirect_fieldMuls`, `Papers.arxiv_1808_03155.evalDirect_natExps_le`, `Papers.arxiv_1808_03155.evalDirect_addSubs_le`, `Papers.arxiv_1808_03155.ex6_unit_eqs`, `Papers.arxiv_1808_03155.example6_per_unit_contributions`, `Papers.arxiv_1808_03155.example6_evalDirect` |
| Section 3.1 (`lines 302–334`): Proposed algorithm caching $\lambda^{i/\gcd(n,i)}$ | `Papers.arxiv_1808_03155.Algorithms` | `Papers.arxiv_1808_03155.alg1Step1LambdaExp`, `Papers.arxiv_1808_03155.evalAlg1`, `Papers.arxiv_1808_03155.evalAlg1_val_eq_card`, `Papers.arxiv_1808_03155.evalAlg1_fieldExps`, `Papers.arxiv_1808_03155.evalDirect_sub_evalAlg1_fieldExps`, `Papers.arxiv_1808_03155.example6_evalAlg1` |
| Section 3.2 (`lines 335–419`): Proposed distinct-GCD bucketing algorithm & Example 7 | `Papers.arxiv_1808_03155.Algorithms` | `Papers.arxiv_1808_03155.distinctGcds` (`= n.divisors`), `Papers.arxiv_1808_03155.gcdBucket` partition, `Papers.arxiv_1808_03155.evalAlg2`, `Papers.arxiv_1808_03155.evalAlg2Prime`, `Papers.arxiv_1808_03155.evalAlg2_val_eq_card`, `Papers.arxiv_1808_03155.evalAlg2_gcdOps`, `Papers.arxiv_1808_03155.evalAlg2_bucketOps`, `Papers.arxiv_1808_03155.evalAlg2_intDivs`, `Papers.arxiv_1808_03155.evalAlg2_fieldExps`, `Papers.arxiv_1808_03155.evalAlg2_fieldMuls`, `Papers.arxiv_1808_03155.example7_buckets_and_tables`, `Papers.arxiv_1808_03155.example7_checkpoints`, `Papers.arxiv_1808_03155.example7_evalAlg2` |
| Section 4 (`lines 420–427`): Comparative $> 50\%$ reduction analysis | `Papers.arxiv_1808_03155.Algorithms` | `Papers.arxiv_1808_03155.evalAlg2_fieldExps_le_evalAlg1_fieldExps`, `Papers.arxiv_1808_03155.evalAlg2_fieldExps_lt_evalAlg1_of_order_or_length`, `Papers.arxiv_1808_03155.two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps_iff`, `Papers.arxiv_1808_03155.two_mul_evalAlg2_fieldExps_lt_evalDirect_fieldExps` |

## Verification

Build and lint the formalization from the repository root with:

```bash
lake build --no-ansi -q Papers.arxiv_1808_03155.GeneralizedNecklaces Papers.arxiv_1808_03155.Algorithms Papers.arxiv_1808_03155.Examples
lake exe runLinter --no-build Papers.arxiv_1808_03155.GeneralizedNecklaces Papers.arxiv_1808_03155.Algorithms Papers.arxiv_1808_03155.Examples
lake exe axioms --module Papers.arxiv_1808_03155.GeneralizedNecklaces
lake exe axioms --module Papers.arxiv_1808_03155.Algorithms
lake exe axioms --module Papers.arxiv_1808_03155.Examples
```
