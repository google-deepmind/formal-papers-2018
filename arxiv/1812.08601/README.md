# Criterion of Reality of Zeros in a Polynomial Sequence Satisfying a Three-Term Recurrence Relation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Innocent Ndikubwayo, *"Criterion of reality of zeros in a polynomial sequence satisfying a three-term recurrence relation"*, `arXiv:1812.08601` (`math.CV`, submitted 2018-12-20, updated 2019-09-25).

## Formalization Notes

The following mathematical observations arose while formalizing Innocent Ndikubwayo, *"Criterion of reality of zeros in a polynomial sequence satisfying a three-term recurrence relation"* (`arXiv:1812.08601`).

### 1. Theorem 5 (Sufficiency / Behavior at $\infty$)

- **Paper statement**: Theorem 5 states that for coprime $Q_1, Q_2 \in \mathbb{R}[x]$ with $Q_2 \neq 0$ and $Q_1^2 / Q_2$ non-constant, all zeros of $P_i(x)$ ($i \ge 1$) are real if and only if conditions (a)–(e) hold.
- **Boundary obstruction at $\infty$**: When $\deg Q_2 \ge 2 \deg Q_1 + 2$, the point $\infty \in \mathbb{R}P^1$ is a real critical point of $f = Q_1^2 / Q_2$ with critical value $f(\infty) = 0 \notin (0, 4)$, so condition (d) is vacuously satisfied at $\infty$. However, near $\infty$ (in coordinate $w = 1/z$),
  $$
  f(w^{-1}) \sim \frac{\mathrm{lc}(Q_1)^2}{\mathrm{lc}(Q_2)}\, w^{\deg Q_2 - 2 \deg Q_1}.
  $$
  If $\deg Q_2 \ge 2 \deg Q_1 + 3$, or if $\deg Q_2 = 2 \deg Q_1 + 2$ with $\mathrm{lc}(Q_2) < 0$, then $f^{-1}((0, 4))$ acquires non-real branches in $\mathbb{C} \setminus \mathbb{R}$ accumulating at $\infty$, forcing non-real zeros of $P_i(x)$ for large $i$.
- **Explicit counterexample** (`theorem5_sufficiency_counterexample` in `Papers/arxiv_1812_08601/Counterexample.lean`):
  $$
  Q_1(x) = 4x, \qquad Q_2(x) = -4x^6 + 9x^4 - 2x^2 + 1
  $$
  satisfies all five conditions (a)–(e) — including both the Jordan-curve and connected-component formulations of (b) and absence of critical values in $(0, 4)$ over all of $\mathbb{C}P^1$ — yet $P_2(x) = 4x^6 - 9x^4 + 18x^2 - 1$ has non-real zeros.
- **Adjusted formulation** (`theorem5_repaired_iff` and `theorem5_iff_of_natDegree_le` in `Papers/arxiv_1812_08601/MainTheorem.lean`): Adding the exact condition at $\infty$,
  $$
  \deg Q_2 \le 2 \deg Q_1 + 1 \quad \text{or} \quad \bigl(\deg Q_2 = 2 \deg Q_1 + 2 \text{ and } \mathrm{lc}(Q_2) > 0\bigr),
  $$
  makes conditions (a)–(e) both necessary and sufficient. In particular, the unamended five-condition equivalence holds unconditionally whenever $\deg Q_2 \le 2 \deg Q_1 + 1$ (which covers all four worked examples in Section 2).

### 2. Lemma 4(c) (Self-Conjugacy of Crossing Ovals & Non-Real Critical Points on $\widetilde{\Gamma}_Q$)

- **Paper statement**: Lemma 4(c) (`Recurrence_paper_Innocent_Ndikubwayo-Revised-2.tex`, line 225) states that *"except $\mathbb{R}P^1$, $\widetilde{\Gamma}_Q$ might contain ovals disjoint from $\mathbb{R}P^1$ (which come in complex-conjugate pairs) and ovals crossing $\mathbb{R}P^1$ which are mapped to themselves by complex conjugation"*.
- **Refinements**:
  1. At a real critical point $x_0 \in \mathbb{R}P^1$ of even critical order $k$ (local multiplicity $m = k + 1$ odd, e.g., $k = 2$, $m = 3$), an individual smooth crossing oval $L_1 \subset \widetilde{\Gamma}_Q$ passing through $x_0$ need not be mapped to itself by complex conjugation: `lemma4c_even_order_swap_counterexample` in `Papers/arxiv_1812_08601/RealCurve.lean` proves for $Q_1(x) = 1$ and $Q_2(x) = x^3 - 1$ that $x_0 = 0$ is a real critical point of order $2$ and the smooth Jordan curve $L_1 = \{t e^{i \pi / 3} : t \in \mathbb{R}\} \cup \{\infty\} \subset \widetilde{\Gamma}_Q$ crosses $\mathbb{R}P^1$ at $0$ and $\infty$, yet $\overline{L_1} \neq L_1$.
  2. Components of $\widetilde{\Gamma}_Q \setminus \mathbb{R}P^1$ need not be smooth ovals because they can contain non-real critical points in $\mathbb{C} \setminus \mathbb{R}$ where branches meet: `lemma4c_figure1_nonreal_critical_on_tildeGammaQ` in `Papers/arxiv_1812_08601/RealCurve.lean` proves for Figure 1's pair $Q_1(x) = x^2 + 1$, $Q_2(x) = x^2 + 6$ that $z = i \in \widetilde{\Gamma}_Q \setminus \mathbb{R}P^1$ is a non-real critical point of $f = Q_1^2 / Q_2$. Thus a connected component of $\widetilde{\Gamma}_Q \setminus \mathbb{R}P^1$ is in general an immersed 1-complex that is either closed in $\mathbb{C}P^1$ and disjoint from $\mathbb{R}P^1$ or accumulates on real critical points in $\mathbb{R}P^1$, as formalized in `tildeGammaQ_component_dichotomy` and `closure_tildeGammaQ_diff_RP1_inter_RP1_eq`.

### 3. Minor Formula / Constant-Factor Typos

- **Definition 2 remark ($\deg P = \deg Q$)**: When $\deg P = \deg Q$, $f(\infty) = \mathrm{lc}(P)/\mathrm{lc}(Q) \in \mathbb{C}^\times$ is finite and nonzero, so $\infty$ is a regular point (`criticalOrder P Q ∞ = 0`) unless the subleading Taylor coefficient at $\infty$ vanishes, rather than having critical order $|\deg P - \deg Q| - 1$. For $\deg P \neq \deg Q$, `criticalOrder P Q ∞ = |deg P - deg Q| - 1` holds (`criticalOrder_infty_of_natDegree_ne`).
- **Constant-ratio boundary ($Q_1 = 2, Q_2 = 1$)**: For $Q_1 = 2, Q_2 = 1$, $f = Q_1^2 / Q_2 \equiv 4$ is constant and $P_i(x) = (-1)^i (i + 1)$ has no zeros (so all zeros are vacuously real), whereas the discriminant $D = Q_1^2 - 4 Q_2$ is identically zero (`constant_case_allZerosReal_discriminant_zero`).
- **Example 2 discriminant constant factor**: For $Q_1(x) = 2x^2 - 8x + 6$ and $Q_2(x) = -5x^3 + 37x^2 - 43x - 21$, $D(x) = Q_1(x)^2 - 4 Q_2(x) = 4(x + 3)(x + 1)(x - 2)(x - 5)$ (the compiled text omits the overall factor $4$, which does not affect the zeros $\{-3, -1, 2, 5\}$).
- **Introductory Theorem 3 exponent**: In the background statement quoted in Section 1 from Tran (2015) for generating function $1/(1 + Q_1(x)t + Q_2(x)t^k)$, the display inequality writes $(-1)^n \mathrm{Re}(Q_1^k(x)/Q_2(x))$ using an undefined index $n$ instead of the recurrence-order parameter $k$.

## Source & Attribution

- **Title**: *Criterion of reality of zeros in a polynomial sequence satisfying a three-term recurrence relation*
- **Author(s)**: Innocent Ndikubwayo
- **Copyright**: Copyright © 2018 Innocent Ndikubwayo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.08601 (`arXiv:1812.08601v2`); arXiv math.CV (submitted 2018-12-20, updated 2019-09-25), compiled from `Recurrence_paper_Innocent_Ndikubwayo-Revised-2.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Overview & Module Structure

For coprime real polynomials $Q_1, Q_2 \in \mathbb{R}[x]$ with $Q_2 \neq 0$ and $Q_1^2 / Q_2$ non-constant, let $\{P_i(x)\}_{i \ge 0}$ be the polynomial sequence generated by
$$
\sum_{i=0}^{\infty} P_i(x)\, t^i = \frac{1}{1 + Q_1(x)\, t + Q_2(x)\, t^2},
$$
equivalently $P_0(x) = 1$, $P_1(x) = -Q_1(x)$, and $P_{i+2}(x) + Q_1(x) P_{i+1}(x) + Q_2(x) P_i(x) = 0$.

1. **`Papers/arxiv_1812_08601/Recurrence.lean`**:
   - General linear recurrence polynomials (`generalRecurrencePoly`), rational generating functions (`generalRecurrence_generatingFunction`), the three-term recurrence `threeTermPoly`, explicit Chebyshev-based root characterization (`threeTermPoly_isRoot_iff_cos_sq`), the common-root remark (`common_zero_is_zero_of_all`), the root-locus curve `gammaQ` / `gammaQReal`, and Tran's containment and density theorems (`tran_zeros_mem_gammaQ`, `tran_eventually_exists_isRoot_ball`, `tran_zeros_dense_in_gammaQ`).
2. **`Papers/arxiv_1812_08601/RationalMap.lean`**:
   - Rational maps `ratMap` / `ratMapReal` on the Riemann sphere `CP1 = OnePoint ℂ`, algebraic degree (`ratDegree`), generic fiber cardinality (`ncard_fiber_ratMap_eq_ratDegree`), critical points and critical orders (`IsCriticalPoint`, `criticalOrder`, `IsCriticalValue`), Wronskian characterization (`criticalOrder_coe_eq_rootMultiplicity_wronskian`, `isCriticalPoint_coe_iff_isRoot_wronskian`), Riemann–Hurwitz critical order sum (`sum_criticalOrder_eq`), and multiplicity/criticality at $\infty$ (`localMultiplicity_ratMero_infty_of_natDegree_lt`, `localMultiplicity_ratMero_infty_of_natDegree_gt`, `criticalOrder_infty_of_natDegree_ne`).
3. **`Papers/arxiv_1812_08601/LocalNormalForm.lean`**:
   - The real-symmetric preimage `tildeGammaQ Q₁ Q₂ = (ratMapReal (Q₁ ^ 2) Q₂) ⁻¹' RP1`, local analytic $m$-th power normal forms (`exists_local_pow_normalForm`), and real-analytic signed normal forms at real points of $\mathbb{C}P^1$ (`exists_real_local_pow_normalForm`).
4. **`Papers/arxiv_1812_08601/RealCurve.lean`**:
   - Local smooth arc structure of $\widetilde{\Gamma}_Q$ away from critical points (`not_mem_closure_realPreimage_diff_RP1_of_not_isCriticalPoint`), multi-branch structure at real critical points (`exists_real_chart_normalForm_ratMapReal`, `mem_closure_realPreimage_diff_RP1_of_isCriticalPoint`, `closure_tildeGammaQ_diff_RP1_inter_RP1_eq`), the connected-component dichotomy on $\widetilde{\Gamma}_Q \setminus \mathbb{R}P^1$ (`tildeGammaQ_component_dichotomy`), Jordan-oval surjectivity onto $\mathbb{R}P^1$ (`forall_mem_RP1_exists_nonreal_ratMapReal_eq_of_isJordanCurve_disjoint_RP1`, `exists_nonreal_gammaQReal_of_isJordanCurve_disjoint_RP1`, `not_exists_isJordanCurve_disjoint_RP1_of_all_roots_Q1_real`), and counterexamples to the unamended Lemma 4(c) claims (`lemma4c_even_order_swap_counterexample`, `lemma4c_figure1_nonreal_critical_on_tildeGammaQ`).
5. **`Papers/arxiv_1812_08601/CharacteristicCurve.lean`**:
   - Characteristic polynomial `charPoly`, characteristic root curve `charCurveGammaQ`, discriminant `discriminant Q₁ Q₂ = Q₁ ^ 2 - C 4 * Q₂` (`discriminant_isRoot_iff_charPoly_double_root`), equivalence of `AllZerosReal Q₁ Q₂` with $\Gamma_Q \subseteq \mathbb{R}$ (`allZerosReal_iff_gammaQReal_subset_real`) and $(Q_1^2/Q_2)^{-1}([0, 4]) \subseteq \mathbb{R}P^1$ (`allZerosReal_iff_preimage_Icc_subset_RP1`), and local normal forms at roots of $Q_1$ (`exists_real_local_pow_normalForm_at_Q1_root`) and at $\infty$ (`exists_real_local_pow_normalForm_at_infty`).
6. **`Papers/arxiv_1812_08601/MainTheorem.lean`**:
   - Necessity of conditions (a)–(e) and behavior at $\infty$ (`theorem5_necessity_a`, `theorem5_necessity_b`, `theorem5_necessity_c`, `theorem5_necessity_d`, `theorem5_necessity_e`, `theorem5_necessity_infty`, `theorem5_necessity`).
   - Sharp repaired necessary and sufficient criterion (`theorem5_repaired_iff`): `AllZerosReal Q₁ Q₂` holds if and only if conditions (a)–(e) hold together with $\deg Q_2 \le 2 \deg Q_1 + 1 \lor (\deg Q_2 = 2 \deg Q_1 + 2 \land \mathrm{lc}(Q_2) > 0)$.
   - Degree-balanced five-condition equivalence (`theorem5_iff_of_natDegree_le`) and constant-ratio boundary remark (`constant_case_allZerosReal_discriminant_zero`).
7. **`Papers/arxiv_1812_08601/Counterexample.lean`**:
   - Explicit counterexample `theorem5_sufficiency_counterexample` ($Q_1(x) = 4x$, $Q_2(x) = -4x^6 + 9x^4 - 2x^2 + 1$) showing that all five conditions (a)–(e) hold while $P_2(x)$ has non-real roots.
8. **`Papers/arxiv_1812_08601/Examples.lean`**:
   - Worked Examples 1–4 from Section 2 (`example1_criterion_failure`, `example2_criterion_failure`, `example3_criterion_failure`, `example4_allZerosReal`), exact real support $[-\sqrt{5}, -1] \cup [\sqrt{5}, 5]$ (`example4_gammaQReal_eq`), density of zeros in the support (`example4_zeros_dense_in_support`), and joint intended-domain non-vacuity witness for the main criterion.

## Scope & Mathematical Notes

- Introductory Theorems 1 and 3 in Section 1 are historical motivation from the literature (Beraha–Kahane–Weiss 1978 and Tran 2015) and are never invoked in Ndikubwayo's proofs; all original results in Sections 1 and 2 of `arXiv:1812.08601` (together with Tran's Theorem 2 used in the proofs, Definitions 1–3, Lemma 4, Theorem 5, Remarks, and Examples 1–4) are formalized in full.
- Where the paper's statements require minor mathematical repairs (specifically the boundary condition at $\infty$ in Theorem 5 and the oval / conjugation wording in Lemma 4(c)), the formalization proves the exact amended statements alongside formal counterexamples to the literal unamended claims; see `## Formalization Notes`.
