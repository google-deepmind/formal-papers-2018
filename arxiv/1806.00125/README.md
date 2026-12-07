# Accelerating Incremental Gradient Optimization with Curvature Information (`arXiv:1806.00125v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-sum optimization framework, algorithms (`CIAG` and `A-CIAG`),
delayed superlinear recurrence theory, perturbation and gradient-tracking error bounds, and global
and asymptotic linear convergence theorems of `arXiv:1806.00125v2`.

## Formalization Notes

All line numbers and compiled equation/theorem numbers below refer to the compiled LaTeX source
`ciag_journal_Final.tex` of `arXiv:1806.00125v2` (submitted 2018-05-31; v2 updated 2020-02-28).
Throughout the Lean formalization, 0-based `n : ℕ` corresponds to 1-based index `k = n + 1` in the
paper.

### 1. Proposition 5(a) (line 1110): unshifted ceiling exponent

- **Source statement**: Proposition 5(a) states that under Eq. (48) and Eq. (49),
  $$R^{(k)} \leq \delta^{\lceil k / M \rceil} R^{(1)} \quad \text{for all } k \geq 1.$$
- **Note**: At $k = 1$ (0-based $n = 0$), $\lceil 1 / M \rceil = 1$ for every $M \geq 1$,
  which asks for $R^{(1)} \leq \delta R^{(1)}$ and fails strictly whenever $R^{(1)} > 0$ and
  $\delta < 1$. For $M = 1$, the unshifted bound fails at every $k \geq 1$ on the exact geometric
  sequence $R^{(k)} = \delta^{k - 1} R^{(1)}$. The proof in Appendix C (Eq. (68), line 1692)
  derives the shifted exponent $\lceil (k - 1) / M \rceil$, which equals $0$ at $k = 1$.
- **Lean counterexamples**: `Papers.arxiv_1806_00125.not_unshifted_bound_at_zero` and
  `Papers.arxiv_1806_00125.prop_gen_ciag_unshifted_exponent_counterexample` in `Errata.lean`.
- **Formalized statement**: `Papers.arxiv_1806_00125.ciag_nonlinear_recurrence_bound` and
  `Papers.arxiv_1806_00125.ciag_nonlinear_recurrence` in `NonlinearRecurrences.lean`, establishing
  $R_n \leq \delta^{\lceil n / M \rceil} R_0$ (i.e., $R^{(k)} \leq \delta^{\lceil (k - 1) / M \rceil} R^{(1)}$)
  for all $n \in \mathbb{N}$.

### 2. Appendix G (lines 2269, 2281, 2354): divisor `M` for exact initialization in Proposition 6

- **Source argument**: To prove Proposition 6, Appendix G defines the auxiliary sequence in
  Eq. (100) with exact initial matching $\bar{R}^{(1)} = R^{(1)}$ (line 2269) and asserts by
  induction on blocks of length $M$ (lines 2281, 2354) that
  $\bar{R}^{(k + 1)} \leq \delta^{\lceil k / M \rceil} (b \bar{R}^{(1)})$ for all $k \geq 1$.
- **Note**: At $z' = 1$, $k = 1$ in line 2354 (1-based index $M + 2$, 0-based index $M + 1$),
  the delayed window $[(M + 1 - M)_{++},\, M + 1] = [1,\, M + 1]$ still contains the initial index
  $q = 1$, where $\bar{R}^{(1)} = R^{(1)}$ is not bounded by $\delta (b \bar{R}^{(1)})$ when
  $b \delta < 1$. Consequently, the exact-initialization auxiliary sequence `aciagAuxSeq` can
  violate $\bar{R}^{(k + 1)} \leq \delta^{\lceil k / M \rceil} (b \bar{R}^{(1)})$ at $k = M + 1$
  (for instance, $M = 1$, $p = s_0 = 1/4$, $\eta_0 = 2$, $b = R^{(1)} = 1$ satisfies
  $\delta = 1/2 < 1$ and gives $R^{(3)} = \bar{R}^{(3)} = 3/8 > 1/4 = \delta^2 b \bar{R}^{(1)}$).
- **Lean counterexample**: `Papers.arxiv_1806_00125.app_prop3_exact_init_divisor_M_counterexample`
  in `Errata.lean`.
- **Amended statements**:
  - For the exact-initialization auxiliary sequence (`Rbar 0 = R 0`), the sharp block length is
    $M + 1$: `aciagAuxSeq_ge_and_le`, `aciag_nonlinear_recurrence`, and
    `aciag_nonlinear_recurrence_with_init` (`NonlinearRecurrences.lean`) prove
    $\bar{R}_{k + 1} \leq \delta^{\lceil (k + 1) / (M + 1) \rceil} (b \bar{R}_0)$ together with
    asymptotic ratio $\bar{R}_{n + 1} / \bar{R}_n \to p$.
  - Because the statement of Proposition 6 (Eq. (56), line 1194) does not constrain
    $\bar{R}^{(1)} = R^{(1)}$, scaling the initial entry $\bar{R}^{(1)} = C R^{(1)} \geq R^{(1)}$
    recovers the exact divisor-$M$ bound $\bar{R}^{(k + 1)} \leq \delta^{\lceil k / M \rceil} (b \bar{R}^{(1)})$
    for all $k \geq 1$: proved in `aciag_nonlinear_recurrence_exact_divisor`
    (`NonlinearRecurrences.lean`).
  - Downstream in Theorem 2, the `2K + 2`-block bound converts directly into the stated
    `2K + 1`-block form `h n ≤ δ ^ natCeilDiv (n + 1) (2 * K + 1) * (2 * h 0)` via
    `block_decay_2K_plus_1_of_2K_plus_2` (`ACIAGConvergence.lean`).

### 3. Appendix F (unnumbered display, lines 2105–2121): missing inverse decay weight in reversed delayed double sum

- **Source argument**: When interchanging the order of summation in the geometrically weighted
  delayed double sum
  $$\sum_{\ell = 1}^{k} \rho^{k - \ell} \sum_{j = (\ell - K + 1)_{++}}^{\ell} a_{\ell, j} d_j,$$
  the unnumbered display in Appendix F (lines 2105–2121, marked `\notag` in the TeX source)
  factors $\rho^{k - r}$ outside the inner sum over $\ell \in [r, \min\{k, r + K - 1\}]$ as if
  $\rho^{k - \ell} = \rho^{k - r}$.
- **Note**: Because $\ell \geq r$ and $\rho \in (0, 1)$, we have
  $\rho^{k - \ell} = \rho^{k - r} \rho^{-(\ell - r)} > \rho^{k - r}$ whenever $\ell > r$.
  Omitting the factor $\rho^{-(\ell - r)}$ underestimates the double sum strictly for every
  $\rho \in (0, 1)$ when $K \geq 2$ and the summands are positive.
- **Lean counterexamples**:
  `Papers.arxiv_1806_00125.app_step3_aciag_sum_reordering_counterexample` (arbitrary
  $\rho \in (0, 1)$) and `app_step3_aciag_sum_reordering_counterexample_half` ($\rho = 1/2$) in
  `Errata.lean`.
- **Amended identity and proof**: `weighted_delayed_sum_reordering_eq` and
  `weighted_delayed_sum_reordering_le` (`Errata.lean`) establish the exact weighted Fubini identity
  and its sharp $\rho^{-(K - 1)}$-scaled upper bound. Theorem 2 remains valid with the exact
  step-size thresholds $\bar{c}_1, \bar{c}_2, \bar{c}_3$ of Eq. (33) by combining the sharp
  perturbation bound (`aciagFuncGap_succ_le_sharp` in `Perturbation.lean`) with a two-regime
  analysis on $L_H \sqrt{h_0} / (\mu \sqrt{\mu}) \lessgtr 1/120$ (`ACIAGRegimes.lean` and
  `ACIAGConvergence.lean`).

## Source & Attribution

- **Title**: *Accelerating Incremental Gradient Optimization with Curvature Information*
- **Author(s)**: Hoi-To Wai, Wei Shi, Cesar A. Uribe, Angelia Nedich, Anna Scaglione
- **Copyright**: Copyright © 2018 Hoi-To Wai, Wei Shi, Cesar A. Uribe, Angelia Nedich, Anna Scaglione (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.00125 (`arXiv:1806.00125v2`); arXiv math.OC (submitted 2018-05-31, updated 2020-02-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:1806.00125v2` (submitted 2018-05-31, updated 2020-02-28; staged
  source file `ciag_journal_Final.tex`).
- **Mathematical scope**: Covers every mathematical definition, assumption, algorithm, lemma,
  proposition, and theorem in Sections 1–4 and Appendices A–G, formulated on an arbitrary real
  Hilbert space `H` using canonical strong-convexity, Lipschitz-gradient, and Lipschitz-Hessian
  predicates, together with quadratic-component specializations and concrete non-vacuity examples
  on non-quadratic strongly convex objectives for Theorems 1 and 2. Empirical numerical experiments
  (Section 5) and conclusions prose (Section 6) are outside scope.
- **Indexing convention**: Sequence and iteration indices use 0-based `ℕ` indexing throughout, so
  Lean index `k : ℕ` corresponds to 1-based index `k + 1` in `ciag_journal_Final.tex` (for example,
  `h 0` corresponds to `h^{(1)}` and `V 0` corresponds to `V^{(1)}`).
- **Formalization notes**: Three compiled-source discrepancies in `ciag_journal_Final.tex` are
  documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`
  and `Papers.arxiv_1806_00125.Errata`.

## Section-to-Module Map

All public declarations live in `namespace Papers.arxiv_1806_00125` across the eight leaf modules
under `Papers/arxiv_1806_00125/`.

| Source reference (`ciag_journal_Final.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eq. (1)), Sections 2–3 (Algorithm 1, `CIAG`, `A-CIAG`), Section 3.1 (linear models), Section 4 (Assumptions 1–3) | `Defs.lean` | `finiteSumObj`, `optMinimizer`, `delayIndex`, `IsBoundedDelay`, `cyclicSel`, `curvatureGradSurrogate`, `ciagIter`, `ciagGrad`, `ciagGradError`, `ciagIterGap`, `aciagState`, `aciagIter`, `aciagExtrap`, `aciagGrad`, `aciagGradError`, `aciagFuncGap`, `IncrementalMemory`, `incrementalMemoryRun`, `linearModelComp` |
| Section 4.1 (Propositions 5–6), Appendices C & G | `NonlinearRecurrences.lean` | `natCeilDiv`, `windowMax`, `ciag_nonlinear_recurrence_bound`, `ciag_nonlinear_recurrence_asymptotic`, `ciag_nonlinear_recurrence`, `aciagAuxSeq`, `aciagAuxSeq_ge_and_le`, `aciag_nonlinear_recurrence`, `aciag_nonlinear_recurrence_exact_divisor`, `aciag_nonlinear_recurrence_with_init`, `aciag_nonlinear_recurrence_with_init_zero_lo` |
| Section 2 (Lemma 1), Section 4.1 (Propositions 1–2), Appendix D & Subsection D.1 | `Perturbation.lean` | `norm_gradient_sub_taylor_le`, `ciagIterGap_succ_le`, `aciagEstFunc`, `aciagEstVertex`, `aciagEstMin`, `aciagEstVertex_sub_extrap`, `aciagEstMin_succ_eq`, `aciagIter_sub_aciagEstMin_le_sum`, `aciagFuncGap_succ_le_sharp`, `aciagFuncGap_succ_le` |
| Section 4.1 (Propositions 3–4), Appendices A & E | `ErrorBounds.lean` | `norm_ciagGradError_le_iterGap`, `norm_ciagGradError_sq_le_iterGap`, `norm_aciagGradError_le_funcGap`, `norm_aciagGradError_sq_le_funcGap`, `norm_aciagGradError_le_eight_mul_windowMax`, `norm_aciagGradError_le_forty_mul_windowMax`, `norm_aciagIter_sub_aciagExtrap_sq_le_mul_funcGap` |
| Section 4 (Theorem 1, quadratic specialization), Appendix B | `CIAGConvergence.lean` | `ciagIterGap_succ_le_windowMax`, `ciagStepBound1`, `ciagStepBound2`, `ciag_convergence_of_step_ineq`, `ciag_convergence`, `ciag_convergence_quadratic`, `ciag_convergence_nonvacuous_example` |
| Appendix F (three-regime `A-CIAG` reduction with exact weighted Fubini reordering) | `ACIAGRegimes.lean` | `aciag_convergence_of_zero_err`, `aciag_convergence_small_init`, `aciag_convergence_large_init` |
| Section 4 (Theorem 2, Eqs. (32)–(35), quadratic specialization), Appendix F | `ACIAGConvergence.lean` | `aciagStepBound1`, `aciagStepBound2`, `aciagStepBound3`, `sqrt_mul_step_eq_div_cond`, `block_decay_2K_plus_1_of_2K_plus_2`, `aciag_convergence_of_step_ineq`, `aciag_convergence`, `aciag_convergence_quadratic`, `aciag_convergence_nonvacuous_example` |
| Formalization notes counterexamples & amended identities | `Errata.lean` | `not_unshifted_bound_at_zero`, `prop_gen_ciag_unshifted_exponent_counterexample`, `app_prop3_exact_init_divisor_M_counterexample`, `app_step3_aciag_sum_reordering_counterexample`, `app_step3_aciag_sum_reordering_counterexample_half`, `weighted_delayed_sum_reordering_eq`, `weighted_delayed_sum_reordering_le` |

## Building

```bash
lake build Papers_arxiv_1806_00125
```
