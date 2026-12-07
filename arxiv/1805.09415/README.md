# First-Hitting Times Under Additive Drift (`arXiv:1805.09415v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timo Kötzing and Martin S. Krejca, *First-Hitting Times Under Additive Drift* (`arXiv:1805.09415v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Timo Kötzing and Martin S. Krejca, *First-Hitting Times Under Additive Drift* (`arXiv:1805.09415v1`, `ElegantDrift_simplified.tex`), under standard Lean axioms.

### 1. Inclusion of Target Endpoint $x_{\min}$ in the Interval $D$ for Variable Drift (Theorems 9 and 10)

- **Source location (`arXiv:1805.09415v1`)**:
  - Section 4, Theorem 9 ("Upper Variable Drift, Unbounded, Below Target", `ElegantDrift_simplified.tex`, lines 508–521) and Appendix A.3 proof (lines 675–684).
  - Section 4, Theorem 10 ("Upper Variable Drift, Unbounded, Hitting Target", `ElegantDrift_simplified.tex`, lines 527–539) and Appendix A.4 proof (lines 723–733).
- **Observation**:
  Both variable drift theorems define $D$ as *"the smallest real interval that contains at least all values $x \ge x_{\min}$ that, for all $t \le T$, any $X_t$ can take"*, assume a monotonically increasing function $h : D \to \mathbb{R}^+$ lower-bounding the drift before $T$, and evaluate $h(x_{\min})$ and $\int_{x_{\min}}^{X_0} \frac{1}{h(z)} \, \mathrm{d}z$ in their conclusions (relying in lines 684 and 724 on $[x_{\min}, x]$ being a compact subinterval of $D$ on which $1/h$ is monotone and integrable).
  However, the set of values $x \ge x_{\min}$ visited by $(X_t)_{t \le T}$ need not include $x_{\min}$ or approach $x_{\min}$:
  1. **Below-target setting (Theorem 9)**: When $X_0 > x_{\min} > 0$ and $X_1$ jumps strictly below $x_{\min}$ without visiting $x_{\min}$ (for instance, $x_{\min} = 1$, $X_0 = 2$, and $X_{t+1} \in \{0, 1/2\}$ with equal probability $1/2$ each), $T = 1$ almost surely, the set of visited values $\ge x_{\min}$ up to $T$ is $\{2\}$, and its smallest enclosing real interval is $D = \{2\}$, which does not contain $[x_{\min}, X_0] = [1, 2]$. If $h$ is only constrained to be positive and monotone on $D = \{2\}$ (e.g., $h(2) = 1$ and $h(z) = 10$ for $z < 2$), all hypotheses hold while $\frac{x_{\min}}{h(x_{\min})} + \int_{x_{\min}}^{X_0} \frac{1}{h(z)} \, \mathrm{d}z = \frac{1}{5} < 1 = \mathrm{E}[T \mid X_0]$.
  2. **Hitting-target setting (Theorem 10)**: When $x_{\min} = 0$ and $(X_t)_{t \in \mathbb{N}}$ remains strictly above an asymptote $1 > x_{\min}$ (for instance, $X_0 = 2$ and $X_{t+1} = (X_t + 1)/2$ or $(3 X_t + 1)/4$ with probability $1/2$ each), $T = \infty$ everywhere, $X_t \ge 0$ holds for all $t$, and the smallest real interval containing the visited values is $D = (1, 2]$, which is disjoint from $[0, 1]$. With $h(z) = \frac{3(z - 1)}{8}$ on $D = (1, 2]$, $h : D \to \mathbb{R}^+$ is strictly positive and strictly increasing on $D$ and equals the exact conditional drift at every step, yet $[x_{\min}, X_0] = [0, 2] \not\subseteq D$ and $1/h$ is not integrable over $[0, 2]$.
- **Lean counterexamples**:
  - `Papers.arxiv_1805_09415.varDrift_belowTarget_counterexample_without_xMin_mem` (`Papers/arxiv_1805_09415/VariableDrift.lean`) on the infinite i.i.d. Bernoulli space `ℕ → Bool` equipped with `bernoulliSeqMeasure (1 / 2) _`.
  - `Papers.arxiv_1805_09415.varDrift_hittingTarget_counterexample_without_xMin_mem` (`Papers/arxiv_1805_09415/VariableDrift.lean`) on `(ℕ → Bool, bernoulliSeqMeasure (1 / 2) _)`.
- **Amended statements**:
  Requiring $x_{\min} \in D$ for the order-connected real interval $D$ containing the visited values $\ge x_{\min}$ (or, equivalently, defining the smallest real interval around $\{x_{\min}\} \cup \{X_t(\omega) \mid t \le T(\omega),\ X_t(\omega) \ge x_{\min}\}$, matching the interval $[x_{\min}, \infty)$ used by the authors in Appendix A.5, line 742) ensures $[x_{\min}, x] \subseteq D$ and $h(z) \ge h(x_{\min}) > 0$ across the entire integration range. Both general-interval and smallest-interval forms are proved unconditionally in `Papers/arxiv_1805_09415/VariableDrift.lean` (`varDrift_unbounded`, `varDrift_unbounded_smallestInterval`, `varDrift_unbounded_hitting`, and `varDrift_unbounded_hitting_smallestInterval`).

## Source & Attribution

- **Title**: *First-Hitting Times Under Additive Drift*
- **Author(s)**: Timo Kötzing, Martin S. Krejca
- **Copyright**: Copyright © 2018 Timo Kötzing, Martin S. Krejca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1805.09415 (`arXiv:1805.09415v1`); arXiv math.PR (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, lemmas, and examples in `ElegantDrift_simplified.tex` (`arXiv:1805.09415v1`) under standard Lean axioms, with all paper-specific declarations placed inside `namespace Papers.arxiv_1805_09415`:

- **Stochastic processes, filtrations, and conditional hitting-time expectations**: Discrete-time real-valued stochastic processes `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` are formalized in both general-filtration (`StronglyAdapted ℱ X`) and natural-filtration (`Filtration.natural X hX`) forms. Because hitting times `T : Ω → ℕ∞` (`ProbabilityTheory.hittingAfter`) take values in `[0, ∞]`, conditional expectations $\mathrm{E}[T \mid \mathcal{F}_0]$ and $\mathrm{E}[T \mid X_0]$ are modeled via Mathlib's conditional Lebesgue expectation `MeasureTheory.condLExp` (`P⁻[fun ω ↦ (T ω : ℝ≥0∞) | ...]` cast to `EReal`), avoiding any integrability assumption on $T$ in upper and lower drift bounds.
- **Martingale tools and discrete convergence**: Grimmett–Stirzaker optional stopping under an integrable stopping time and bounded conditional step differences (Theorem 1), the Azuma–Hoeffding concentration bound (Theorem 2), and the discrete distribution and expectation convergence lemma on `ℕ` (Lemma 14).
- **Additive drift (upper, lower, exact, and necessity examples)**: Upper additive drift for bounded state spaces (Theorem 3), bounded step widths (Theorem 4), and arbitrary nonnegative processes (Theorem 5); lower additive drift under bounded conditional expected step width (Theorem 7); the exact conditional expectation identity $\mathrm{E}[T \mid X_0] = X_0 / \delta$ under tight constant drift; and the two i.i.d. Bernoulli sequence necessity counterexamples (Example 6, Example 8).
- **Variable and multiplicative drift**: Unbounded upper variable drift for dropping strictly below $x_{\min} > 0$ (Theorem 9) and hitting $(-\infty, x_{\min}]$ with $x_{\min} \ge 0$ (Theorem 10), derived via the Rowe–Sudholt integral potential transformation; the corresponding unbounded upper multiplicative drift corollaries (Corollary 11, Corollary 12); the deterministic multiplicative decay tightness example (Example 13); and random-initial-state stochastic processes witnessing joint satisfiability of all drift theorems with $⊥ < \sigma(X_0) < ⊤$.

## Section-to-Module Mapping

| Paper section (`ElegantDrift_simplified.tex`) | Lean module | Principal declarations (`namespace Papers.arxiv_1805_09415`) |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, Theorem 1, Theorem 2) & Appendix A.1 (Lemma 14) | `Papers/arxiv_1805_09415/Martingale.lean` | `natural_zero_eq_comap`, `isStoppingTime_hittingAfter_Iic`, `isStoppingTime_hittingAfter_Iio`, `lintegral_condLExp_comap`, `condLExp_iSup`, `optional_stopping_of_adapted`, `optional_stopping`, `azuma_hoeffding_of_adapted`, `azuma_hoeffding`, `convergence_lemma_prob_eq`, `convergence_lemma` |
| Section 3 (Additive Drift, Theorem 3, Theorem 4, Theorem 5, Theorem 7) | `Papers/arxiv_1805_09415/AdditiveDrift.lean` | `addDrift_unbounded_stoppingTime_of_adapted`, `addDrift_unbounded`, `addDrift_boundedSteps`, `addDrift_bounded`, `addDrift_lowerBound_expectedBoundedSteps`, `addDrift_eq_of_exact_drift` (plus `_of_adapted` general-filtration variants) |
| Section 3 examples (Example 6, Example 8) | `Papers/arxiv_1805_09415/AdditiveExamples.lean` | `bernoulliSeqMeasure`, `negOvershootProcess`, `negOvershootProcess_drift`, `negOvershootProcess_condLExp_gt_ratio`, `doublingEscapeProcess`, `doublingEscapeProcess_drift`, `doublingEscapeProcess_condLExp_lt_ratio`, `doublingEscapeProcess_unbounded_expected_step` |
| Section 4 (Variable Drift, Theorem 9, Theorem 10) | `Papers/arxiv_1805_09415/VariableDrift.lean` | `varDrift_unbounded_of_adapted`, `varDrift_unbounded`, `varDrift_unbounded_smallestInterval`, `varDrift_unbounded_hitting_of_adapted`, `varDrift_unbounded_hitting`, `varDrift_unbounded_hitting_smallestInterval`, `varDrift_belowTarget_counterexample_without_xMin_mem`, `varDrift_hittingTarget_counterexample_without_xMin_mem` |
| Section 5 (Multiplicative Drift, Corollary 11, Corollary 12, Example 13) | `Papers/arxiv_1805_09415/MultiplicativeDrift.lean` | `multiDrift_unbounded_of_adapted`, `multiDrift_unbounded`, `multiDrift_unbounded_hitting_of_adapted`, `multiDrift_unbounded_hitting`, `detMultiDecayProcess`, `detMultiDecayHittingSteps`, `detMultiDecayHittingSteps_isTheta_neg_logb`, `detMultiDecayHittingSteps_isTheta_neg_log_div_log`, `detMultiDecayHittingSteps_isTheta_log_div_delta`, `exists_nonconstant_stochastic_drift_witness`, `exists_nonconstant_stochastic_hitting_drift_witness` |
