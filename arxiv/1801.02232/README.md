# Formalization of arXiv:1801.02232v2 — *Index, Prime Ideal Factorization in simplest Quartic Fields and counting their discriminants*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Mohammed Seddik, *Index, Prime Ideal Factorization in simplest Quartic Fields and counting their discriminants* ([arXiv:1801.02232v2](https://arxiv.org/abs/1801.02232))
- **Lean module root**: `Papers/arxiv_1801_02232/` (`namespace Papers.arxiv_1801_02232`)
- **Scope**: Complete machine-checked Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all original definitions, theorems, propositions, remarks, and corollaries in the compiled source text of `arXiv:1801.02232v2` (`main.tex`) inside `namespace Papers.arxiv_1801_02232`, including explicit integral bases, field indices, prime ideal decompositions, discriminant counting reductions, and two-cutoff quadratic sieve asymptotics. Background historical survey remarks on other families in Sections 1.1–1.2 are context rather than new paper claims. Three statement discrepancies in the source preprint are formally disproved on intended-domain objects and repaired (see [Formalization Notes](#formalization-notes)).
- **Build**: `lake build Papers_arxiv_1801_02232`

## Formalization Notes

Three statement discrepancies in `arXiv:1801.02232v2` (Theorem 2.1 Part 3(3), Theorem 2.1 Part 3(4), and the leading constants in Theorem 2.2 Part 2 and its Corollary) are documented below with compiling disproofs and amended theorems.

Source: Mohammed Seddik, *Index, Prime Ideal Factorization in simplest Quartic Fields and counting their discriminants*, `arXiv:1801.02232v2` (`2018-01-07`, `main.tex`).

Each entry below records a statement discrepancy in the compiled text of `arXiv:1801.02232v2` relative to the paper's own standing hypotheses, together with a compiling Lean 4 counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical simplest quartic fields and the amended theorem proved in `namespace Papers.arxiv_1801_02232`.

---

### Statement Discrepancy 1 — Non-Integral Prime Ideal Generator in Theorem 2.1, Part 3(3) ($v_2(m) = 3$)

1. **Source location**: `main.tex` (`arXiv:1801.02232v2`), Section 2.1, Theorem 2.1, Part 3, item `3)` (line 231):
   $$2\mathbb{O}_{\mathbb{K}_m} = \left\langle 2, \frac{(m^3 + 25m + 4)\theta^3 + (5m^2 + 168)\theta^2 - (m^3 + 21m - 56)\theta - m^2 + 8}{16} \right\rangle^2.$$
2. **Discrepancy and counterexample**: Writing $m = 8k$ and expanding in the integral $\mathbb{Z}$-basis $\{1, \theta, (3 + 2\theta + \theta^2)/4, (2 + 3\theta + \theta^3)/4\}$ of $\mathcal{O}_{\mathbb{K}_m}$ (`Papers.arxiv_1801_02232.span_eightDvdBasisVecs_eq_top` in `IntegralBasis.lean`), the $\theta$-coordinate relation gives
   $$4c_1 = -512k^3 - 160k^2 - 192k - 73,$$
   which has no integer solution $c_1 \in \mathbb{Z}$ because $-73 \equiv 3 \pmod 4$. Hence the displayed generator $\alpha$ is not an algebraic integer in $\mathcal{O}_{\mathbb{K}_m}$ for any admissible $m$ divisible by $8$ (in particular at $m = 8$, where $8^2 + 16 = 2^4 \cdot 5$ has squarefree odd part $5$), and even as fractional $\mathcal{O}_{\mathbb{K}_m}$-ideals inside $\mathbb{K}_m$, $(\mathcal{O}_{\mathbb{K}_m} \cdot 2 + \mathcal{O}_{\mathbb{K}_m} \cdot \alpha)^2 \neq 2\mathcal{O}_{\mathbb{K}_m}$ because $\alpha^2 \in 2\mathcal{O}_{\mathbb{K}_m}$ would force $\alpha \in \mathcal{O}_{\mathbb{K}_m}$.
3. **Compiling Lean 4 counterexample** (`Papers/arxiv_1801_02232/PrimeFactorizationTwo.lean`):
   - `Papers.arxiv_1801_02232.paperGenV2EqThree`
   - `Papers.arxiv_1801_02232.not_isIntegral_paperGenV2EqThree`
   - `Papers.arxiv_1801_02232.not_isIntegral_paperGenV2EqThree_eight` (at $m = 8$ in `simplestQuarticSubfield 8`)
   - `Papers.arxiv_1801_02232.span_paperGenV2EqThree_sq_ne`
   - `Papers.arxiv_1801_02232.span_paperGenV2EqThree_sq_ne_eight`
4. **Formalized statement**: For every admissible parameter $m$ with $v_2(m) = 3$ ($m \equiv 8 \pmod{16}$),
   $$2\mathcal{O}_{\mathbb{K}_m} = \langle 2, 1 + \theta \rangle^2,$$
   where $\langle 2, 1 + \theta \rangle$ is a prime (maximal) ideal of inertia degree $2$ and ramification index $2$, proved in `Papers.arxiv_1801_02232.theorem1_part3_v2_eq_three` (`Papers/arxiv_1801_02232/PrimeFactorizationTwo.lean`; joint witness `Papers.arxiv_1801_02232.simplestQuartic_witness_m8`).

---

### Statement Discrepancy 2 — Non-Integral Second Prime Ideal Generator in Theorem 2.1, Part 3(4) ($v_2(m) \ge 4$)

1. **Source location**: `main.tex` (`arXiv:1801.02232v2`), Section 2.1, Theorem 2.1, Part 3, item `4)` (line 233):
   $$2\mathbb{O}_{\mathbb{K}_m} = \left\langle 2, \frac{2 + 7\theta + \theta^3}{4} \right\rangle^2 \left\langle 2, \frac{5 + 7\theta + \theta^3}{4} \right\rangle^2.$$
2. **Discrepancy and counterexample**: Whenever $8 \mid m$ (in particular for $16 \mid m$, such as the admissible parameter $m = 16$ where $16^2 + 16 = 2^4 \cdot 17$), the first generator $\eta = (2 + 7\theta + \theta^3)/4$ belongs to $\mathcal{O}_{\mathbb{K}_m}$ (`Papers.arxiv_1801_02232.isIntegral_eightDvdEta` in `IntegralBasis.lean`). Thus
   $$\frac{5 + 7\theta + \theta^3}{4} - \eta = \frac{3}{4} \notin \mathbb{Z},$$
   so $\beta = (5 + 7\theta + \theta^3)/4$ is not an algebraic integer in $\mathcal{O}_{\mathbb{K}_m}$, and even as fractional $\mathcal{O}_{\mathbb{K}_m}$-ideals inside $\mathbb{K}_m$, $\langle 2, \eta \rangle^2 \langle 2, \beta \rangle^2$ contains $1/4 \notin \mathcal{O}_{\mathbb{K}_m}$ and therefore does not equal $2\mathcal{O}_{\mathbb{K}_m}$. Replacing $5$ by $6$ gives $(6 + 7\theta + \theta^3)/4 = \eta + 1 \in \mathcal{O}_{\mathbb{K}_m}$ (`Papers.arxiv_1801_02232.isIntegral_repairedGenV2GeFour`), corresponding to the minimal polynomial of $\eta$ reducing to $X^2(X + 1)^2 \pmod 2$.
3. **Compiling Lean 4 counterexample** (`Papers/arxiv_1801_02232/PrimeFactorizationTwo.lean`):
   - `Papers.arxiv_1801_02232.paperGenV2GeFour`
   - `Papers.arxiv_1801_02232.not_isIntegral_paperGenV2GeFour`
   - `Papers.arxiv_1801_02232.not_isIntegral_paperGenV2GeFour_sixteen` (at $m = 16$ in `simplestQuarticSubfield 16`)
   - `Papers.arxiv_1801_02232.span_paperGenV2GeFour_mul_ne`
   - `Papers.arxiv_1801_02232.span_paperGenV2GeFour_mul_ne_sixteen`
4. **Formalized statement**: For every admissible parameter $m$ with $v_2(m) \ge 4$ ($16 \mid m$),
   $$2\mathcal{O}_{\mathbb{K}_m} = \left\langle 2, \frac{2 + 7\theta + \theta^3}{4} \right\rangle^2 \left\langle 2, \frac{6 + 7\theta + \theta^3}{4} \right\rangle^2,$$
   where both factors are distinct prime (maximal) ideals of inertia degree $1$ and ramification index $2$, proved in `Papers.arxiv_1801_02232.theorem1_part3_v2_ge_four` (`Papers/arxiv_1801_02232/PrimeFactorizationTwo.lean`; joint witness `Papers.arxiv_1801_02232.simplestQuartic_witness_m16`).

---

### Statement Discrepancy 3 — Factor-of-$2$ Undercount in Leading Constants of Theorem 2.2, Part 2 and Corollary

1. **Source location**: `main.tex` (`arXiv:1801.02232v2`), Section 2.2, Theorem 2.2, Part 2 (lines 264–275) and Corollary (lines 281–282):
   $$C_1 = \left(\frac{1}{4\sqrt[3]{4}} + \frac{1}{4\sqrt[3]{2}} + \frac{1}{4}\right) \prod_{\substack{p \equiv 1 \pmod 4 \\ p \text{ prime}}} \left(1 - \frac{2}{p^2}\right), \qquad C_2 = \frac{1}{4}\prod_{\substack{p \equiv 1 \pmod 4 \\ p \text{ prime}}} \left(1 - \frac{2}{p^2}\right),$$
   and total constant $\left(\frac{1}{4\sqrt[3]{4}} + \frac{1}{4\sqrt[3]{2}} + \frac{1}{2}\right)\prod_{\substack{p \equiv 1 \pmod 4 \\ p \text{ prime}}}(1 - 2/p^2)$.
2. **Discrepancy and counterexample**: By injectivity of $\mathbb{K}_m \subseteq \mathbb{C}$ over admissible $m \in \mathbb{Z}^+$ (`Papers.arxiv_1801_02232.simplestQuarticSubfield_injOn`), the counting functions partition into four dyadic progression counts:
   - For $I(\mathbb{K}_m) = 2$ ($m \equiv 1 \pmod 2$), $D(\mathbb{K}_m) = (m^2 + 16)^3 \le x$ corresponds to $1 \le m \le M \sim x^{1/6}$ in the odd residue class modulo $2$, which has density $\frac{1}{2} E$ among positive integers (where $E = \prod_{p \equiv 1 \pmod 4}(1 - 2/p^2) > 0$). Thus $N(x, 2) \sim \frac{1}{2} E x^{1/6}$ rather than $\frac{1}{4} E x^{1/6}$.
   - For $I(\mathbb{K}_m) = 1$ ($m$ even), the $m \equiv 2 \pmod 4$ branch has $D(\mathbb{K}_m) = (m^2 + 16)^3 / 4 \le x$, i.e., $1 \le m \le M \sim (4x)^{1/6}$ in a single residue class modulo $4$, contributing $\frac{1}{4}(4x)^{1/6} E = \frac{1}{2\sqrt[3]{4}} E x^{1/6}$ rather than $\frac{1}{4\sqrt[3]{4}} E x^{1/6}$; the $m \equiv 4 \pmod 8$ and $m \equiv 0 \pmod 8$ branches contribute $\frac{1}{4\sqrt[3]{2}} E x^{1/6}$ and $\frac{1}{4} E x^{1/6}$ respectively.
   Since $E > 0$ (`Papers.arxiv_1801_02232.eulerConst_pos`), the printed constants strictly underestimate the true limits (`paperC2 < trueC2`, `paperC1 < trueC1`, `paperTotalConst < trueTotalConst`), so the normalized counting ratios do not tend to `paperC2`, `paperC1`, or `paperTotalConst` and the literal `~[atTop]` asymptotic equivalences fail.
3. **Compiling Lean 4 counterexample** (`Papers/arxiv_1801_02232/Defs.lean` & `Papers/arxiv_1801_02232/FieldCounting.lean`):
   - `Papers.arxiv_1801_02232.paperC2_lt_trueC2`
   - `Papers.arxiv_1801_02232.paperC1_lt_trueC1`
   - `Papers.arxiv_1801_02232.paperTotalConst_lt_trueTotalConst`
   - `Papers.arxiv_1801_02232.not_tendsto_countingFunction_two_paperC2`, `Papers.arxiv_1801_02232.not_isEquivalent_countingFunction_two_paperC2`
   - `Papers.arxiv_1801_02232.not_tendsto_countingFunction_one_paperC1`, `Papers.arxiv_1801_02232.not_isEquivalent_countingFunction_one_paperC1`
   - `Papers.arxiv_1801_02232.not_tendsto_totalCounting_paperTotalConst`, `Papers.arxiv_1801_02232.not_isEquivalent_totalCounting_paperTotalConst`
4. **Amended statements** (`Papers/arxiv_1801_02232/FieldCounting.lean`):
   - `Papers.arxiv_1801_02232.theorem2_part2_two` and `Papers.arxiv_1801_02232.isEquivalent_countingFunction_two` with `trueC2 = (1 / 2) * eulerConst`,
   - `Papers.arxiv_1801_02232.theorem2_part2_one` and `Papers.arxiv_1801_02232.isEquivalent_countingFunction_one` with `trueC1 = (1 / (2 * 4^(1/3)) + 1 / (4 * 2^(1/3)) + 1 / 4) * eulerConst`, and
   - `Papers.arxiv_1801_02232.totalCountingFunction_eq_add`, `Papers.arxiv_1801_02232.corollary_totalCounting`, and `Papers.arxiv_1801_02232.isEquivalent_totalCounting` with `trueTotalConst = trueC1 + trueC2 = (1 / (2 * 4^(1/3)) + 1 / (4 * 2^(1/3)) + 3 / 4) * eulerConst`.

## Source & Attribution

- **Title**: *Index, Prime Ideal Factorization in simplest Quartic Fields and counting their discriminants*
- **Author(s)**: Mohammed Seddik
- **Copyright**: Copyright © 2018 Mohammed Seddik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1801.02232 (`arXiv:1801.02232v2`, 2018-01-07); arXiv math.NT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1801_02232/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (with statement discrepancies documented in [Formalization Notes](#formalization-notes)). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable Library Dependencies

- `PaperLib.Algebra.Polynomial.PalindromicDiscriminant`: degree-4 discriminant identities and base change `discr_map_of_monic`, `discr_of_degree_eq_four_eq_quarticPolyDisc`.
- `PaperLib.NumberTheory.EulerProduct.MoebiusFactor`: unconditional Möbius Euler product convergence and coprime smooth-number series identities.
- `PaperLib.NumberTheory.Sieve.PellSquarefree`: Brahmagupta–Pell determinant invariants (`Int.pellDetA`, `Int.pellDetB`), Nagel–Erdős gap bound, modulo-$p^2$ quadratic congruence root counts, and large-square-divisor sieve bounds for $(u k + v)^2 + c$.
- `TauCeti.NumberTheory.NumberField.{Monogenic,Ideal.KummerDedekind,Index.DedekindCriterion,Discriminant.OfIntegralBasis}`: integral primitive elements `IntegralPrimitiveElement`, index-discriminant equation $D(\theta) = I(\theta)^2 D_K$, Kummer–Dedekind prime ideal factorization (`primesOverSpanEquivMonicFactorsMod`), Dedekind's index divisibility criterion, and integral basis discriminant transport.

## Paper Modules (`Papers/arxiv_1801_02232/`, `namespace Papers.arxiv_1801_02232`)

| Source item (`arXiv:1801.02232v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1.1 Equations (1.1)–(1.2), Abstract/§1.3 ($P_m$, odd-squarefree admissibility), §2.2 Equation (2.1), Theorem 2.2 constants | [`Defs.lean`](Papers/arxiv_1801_02232/Defs.lean) | `discr_charpoly_eq_index_sq_mul_discr`, `fieldIndex`, `not_dvd_fieldIndex_iff_exists_not_dvd_index`, `poly`, `ratPoly`, `IsParam`, `expectedDiscr`, `IsSimplestQuarticSubfield`, `countingSet`, `countingFunction`, `totalCountingSet`, `totalCountingFunction`, `eulerConst`, `trueC1`, `trueC2`, `trueTotalConst`, `paperC1`, `paperC2`, `paperTotalConst` |
| §1.3 Gras irreducibility, cyclic Galois structure, canonical subfield $\mathbb{K}_m \subseteq \mathbb{C}$, §2.1 odd-prime Remark | [`QuarticField.lean`](Papers/arxiv_1801_02232/QuarticField.lean) | `discr_poly`, `not_isSquare_sq_add_sixteen`, `irreducible_poly`, `irreducible_ratPoly`, `galoisAut`, `isGalois_of_aeval_ratPoly_eq_zero`, `sqrtDiscElt`, `simplestQuarticSubfield`, `not_odd_prime_dvd_fieldIndex`, `odd_prime_splitting_remark` |
| Two-cutoff quadratic sieve for $\mathrm{ordCompl}_2(m^2 + 16)$ in dyadic progressions (engine for Theorem 2.2) | [`QuadraticSieve.lean`](Papers/arxiv_1801_02232/QuadraticSieve.lean) | `progSqfSet`, `progSqfCount`, `sievePrimeSet`, `tendsto_progSqfCount_div`, `tendsto_progSqfCount_discCutoff_div` |
| §1.1 Equation (1.1), §2.1 Proposition 2.1 ($v_2(m) \in \{0, 1\}$), integral bases & $2$-maximality | [`TwoAdicBases.lean`](Papers/arxiv_1801_02232/TwoAdicBases.lean) | `thetaPowerBasis`, `oddBasisVecs`, `span_oddBasisVecs_eq_top`, `discr_of_mod_two_eq_one`, `theta_index_of_mod_two_eq_one`, `twoModFourBasisVecs`, `span_twoModFourBasisVecs_eq_top`, `discr_of_mod_four_eq_two`, `theta_index_of_mod_four_eq_two` |
| §2.1 Integral bases ($v_2(m) = 2, \ge 3$), Proposition 2.1, Theorem 2.1 Part 1 (even $m$) | [`IntegralBasis.lean`](Papers/arxiv_1801_02232/IntegralBasis.lean) | `fourModEightBasisVecs`, `eightDvdBasisVecs`, `discr_eq_expectedDiscr`, `proposition1_theta_index`, `fieldIndex_eq_one_of_isParam_even` |
| §2.1 Theorem 2.1, Parts 1 & 2 (common index divisor $2$ and odd-parameter splitting of $2\mathcal{O}_{\mathbb{K}_m}$) | [`PrimeFactorizationOdd.lean`](Papers/arxiv_1801_02232/PrimeFactorizationOdd.lean) | `ncard_monicIrreduciblesOfDegree_zmod_two_two`, `halfOneAddSqrtDiscInt`, `halfOneSubSqrtDiscInt`, `theorem1_part2_odd`, `theorem1_part2_odd_of_sq`, `fieldIndex_eq_two_of_isParam_odd`, `theorem1_part1` |
| §2.1 Theorem 2.1, Part 3 (1)–(4) (even-parameter prime factorization of $2\mathcal{O}_{\mathbb{K}_m}$, disproofs & repairs) | [`PrimeFactorizationTwo.lean`](Papers/arxiv_1801_02232/PrimeFactorizationTwo.lean) | `theorem1_part3_v2_eq_one`, `theorem1_part3_v2_eq_two`, `not_isIntegral_paperGenV2EqThree`, `not_isIntegral_paperGenV2EqThree_eight`, `span_paperGenV2EqThree_sq_ne`, `span_paperGenV2EqThree_sq_ne_eight`, `theorem1_part3_v2_eq_three`, `not_isIntegral_paperGenV2GeFour`, `not_isIntegral_paperGenV2GeFour_sixteen`, `span_paperGenV2GeFour_mul_ne`, `span_paperGenV2GeFour_mul_ne_sixteen`, `theorem1_part3_v2_ge_four` |
| §1.3 $P_{-m}$ symmetry, subfield injectivity, §2.2 Theorem 2.2, Corollary, constant disproofs, and branch witnesses | [`FieldCounting.lean`](Papers/arxiv_1801_02232/FieldCounting.lean) | `adjoin_neg_ratPoly_eq_simplestQuarticSubfield`, `simplestQuarticSubfield_injOn`, `nonempty_algEquiv_iff_eq_of_isSimplestQuarticSubfield`, `totalCountingFunction_eq_add`, `theorem2_part1`, `theorem2_part2_two`, `isEquivalent_countingFunction_two`, `theorem2_part2_one`, `isEquivalent_countingFunction_one`, `corollary_totalCounting`, `isEquivalent_totalCounting`, `not_tendsto_countingFunction_two_paperC2`, `not_isEquivalent_countingFunction_two_paperC2`, `not_tendsto_countingFunction_one_paperC1`, `not_isEquivalent_countingFunction_one_paperC1`, `not_tendsto_totalCounting_paperTotalConst`, `not_isEquivalent_totalCounting_paperTotalConst`, `simplestQuartic_witness_m1`, `simplestQuartic_witness_m2`, `simplestQuartic_witness_m4`, `simplestQuartic_witness_m8`, `simplestQuartic_witness_m16` |
