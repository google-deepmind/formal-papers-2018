# Sub-Gaussian Norms and Exponential Moment Bounds for Root-of-Unity Subset Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record one minor statement discrepancy observed while formalizing the compiled LaTeX source `main.tex` (`arXiv:1803.04521v1`) of Romeo Meštrović, *A note on some sub-Gaussian random variables*. The discrepancy has a machine-checked counterexample on the paper's exact probability space `SubsetOmega N m` equipped with `uniformSubsetMeasure N m`, together with the amended statements proved in `Papers/arxiv_1803_04521/ExponentialBounds.lean` and `Papers/arxiv_1803_04521/Errata.lean`.

---

### 1. Missing Non-Degeneracy Hypothesis $N \ne 2l$ in Bounds for $V_l(m, N)$ (`Section 2`, Theorem 2.1(iii), Theorem 2.2(iii), and Proposition 2.3(iii))

- **Compiled source location (`arXiv:1803.04521v1`)**: `main.tex`, Section 2, Theorem 2.1(iii) (lines 375–377), Theorem 2.2(iii) (lines 402–404), and Proposition 2.3(iii) (lines 513–515); Section 3, proof of Theorem 2.1 (lines 634–638).
- **Note**:
  In Section 1 (`main.tex:204–208`), Eq. (6) explicitly assumes $N \ne 2l$ when stating
  $$\mathbb{E}[(U_l(m, N))^2] = \mathbb{E}[(V_l(m, N))^2] = \frac{m(N - m)}{2(N - 1)}.$$
  However, in Section 2, Theorem 2.1(iii), Theorem 2.2(iii), and Proposition 2.3(iii) assume only $N \ge 2$, $1 \le l \le N - 1$, and $1 \le m \le N$, omitting $N \ne 2l$, while the proof in Section 3 (`main.tex:634–638`) invokes the second equality of Eq. (6) directly.
  Whenever $N = 2l$ with $l \ge 1$, every root in $\Phi(l, 2l)$ satisfies
  $$e^{-i 2 n l \pi / (2l)} = e^{-i n \pi} = (-1)^n \in \mathbb{R},$$
  so $X_l(m, 2l) = U_l(m, 2l)$ is purely real and its imaginary part $V_l(m, 2l)$ is identically $0$. Consequently, for every $1 \le m < N$ (for example $(N, l, m) = (2, 1, 1)$):
  - In Theorem 2.1(iii), the left-hand side is $\exp\bigl(\frac{N - m}{2m(N - 1)}\bigr) > 1$ (at $(2, 1, 1)$, $e^{1/2} > 1$), whereas $\mathbb{E}[\exp(V_l(m, 2l)^2 / m^2)] = \mathbb{E}[1] = 1$.
  - In Theorem 2.2(iii), the left-hand side is $\exp\bigl(\frac{m(N - m)}{2(N - 1)}\bigr) > 1$ (at $(2, 1, 1)$, $e^{1/2} > 1$), whereas $\mathbb{E}[\exp(V_l(m, 2l)^2)] = \mathbb{E}[1] = 1$.
  - In Proposition 2.3(iii), the left-hand side is $\sqrt{\frac{m(N - m)}{2(N - 1)\ln 2}} > 0$ (at $(2, 1, 1)$, $\frac{1}{\sqrt{2 \ln 2}} > 0$), whereas $\Vert V_l(m, 2l) \Vert_{\psi_2} = \Vert 0 \Vert_{\psi_2} = 0$.
  By contrast, part (ii) for $U_l(m, N)$ remains valid even when $N = 2l$ because $\mathbb{E}[U_l(m, 2l)^2] = \mathbb{E}[|X_l(m, 2l)|^2] = \frac{m(N - m)}{N - 1} \ge \frac{m(N - m)}{2(N - 1)}$.
- **Lean counterexamples**:
  - `Papers.arxiv_1803_04521.two_one_one_admissible`, `Papers.arxiv_1803_04521.not_theorem_2_1_iii_at_two_one_one`, `Papers.arxiv_1803_04521.not_theorem_2_2_iii_at_two_one_one`, and `Papers.arxiv_1803_04521.not_proposition_2_3_iii_at_two_one_one` (`Papers/arxiv_1803_04521/Errata.lean`), together with the general $N = 2l$ refutations `not_theorem_2_1_iii_of_eq_two_mul`, `not_theorem_2_2_iii_of_eq_two_mul`, and `not_proposition_2_3_iii_of_eq_two_mul`.
- **Amended statements**:
  Adding the explicit non-degeneracy hypothesis $N \ne 2l$ (`hN2l : N ≠ 2 * l`) restores Eq. (6) (`integral_rvV_sq_eq` in `Papers/arxiv_1803_04521/Moments.lean`) and makes all three lower bounds valid (`theorem_2_1_iii`, `theorem_2_2_iii`, and `proposition_2_3_iii` in `Papers/arxiv_1803_04521/ExponentialBounds.lean`, re-exported as `theorem_2_1_iii_repaired`, `theorem_2_2_iii_repaired`, and `proposition_2_3_iii_repaired` in `Papers/arxiv_1803_04521/Errata.lean`).

## Source & Attribution

- **Title**: *A note on some sub-Gaussian random variables*
- **Author(s)**: Romeo Meštrović
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.04521 (`arXiv:1803.04521v1`); arXiv math.PR (2018-03-07)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean module root**: `Papers.arxiv_1803_04521` (`Papers/arxiv_1803_04521/`)

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:1803.04521v1` (`Sections 1–3`). No `megatheorem`s or open-conjecture hypotheses are used; every definition, moment identity, Bernoulli variance comparison, exponential moment bound, $\psi_2$ Orlicz norm estimate, and coprime trigonometric refinement in the compiled source is proved unconditionally.

In Proposition 2.3 (`main.tex:501–517`), the statement in the preprint writes $N \ge 1$, whereas the lower-bound expression $\sqrt{\frac{m(N-m)}{(N-1)\ln 2}}$ has denominator $(N - 1)\ln 2$ and is deduced in Section 3 (`main.tex:647–655`) directly from Theorem 2.1 ($N \ge 2$). The formalization states Proposition 2.3 for $N \ge 2$ to avoid division by $N - 1 = 0$ at $N = 1$ (where $l = 0, m = 1$, and $V_0(1, 1) = 0$). In addition, Theorem 2.1(iii), Theorem 2.2(iii), and Proposition 2.3(iii) require $N \ne 2l$ as documented in `## Formalization Notes`.

## Main Results

1. **Root-of-Unity Subset-Sum Random Variables and Sub-Gaussian Norms (Definition 1.1, Eq. (1)–(3))**:
   - Models the $m$-element without-replacement sample space `SubsetOmega N m` equipped with the uniform probability measure `uniformSubsetMeasure N m` (`ProbabilityTheory.uniformOn Set.univ`), the root-of-unity multiset $\Phi(l, N) = \{ e^{-i 2 n l \pi / N} : n = 1, \dots, N \}$, and the complex-valued subset sum $X_l(m, N) = U_l(m, N) + i V_l(m, N)$ (`rvX`, `rvU`, `rvV` in `Defs.lean`), verifying the exact probability mass formula (`measureReal_rvX_eq`).
   - Connects the tail-decay characterization (`IsSubGaussianTail`), the exponential-square infimum norm $\Vert X \Vert_{\psi_2}'$ (`subGaussianNormPrime`), the moment-growth norm $\Vert X \Vert_{\psi_2}''$ (`subGaussianNormMoment`), and the canonical $\psi_2$ Orlicz norm `ProbabilityTheory.psiOrliczNorm 2` (`subGaussianNormPrime_eq_psiOrliczNorm_two`, `psiOrliczNorm_two_le_of_abs_le`, `sqrt_integral_sq_div_log_two_le_psiOrliczNorm_two`, `isSubGaussianTail_of_memOrliczPsi_two`, `subGaussianNormMoment_le_of_abs_le` in `Defs.lean`).

2. **Exact Moments and Independent-Bernoulli Comparison (Eq. (4)–(13), Remark 1.2)**:
   - Proves the master without-replacement linear and bilinear subset-sum expectation formulas (`integral_linear_subset_sum`, `integral_mul_subset_sum` in `Moments.lean`) and deduces $\mathbb{E}[X_l(m, N)] = \mathbb{E}[U_l(m, N)] = \mathbb{E}[V_l(m, N)] = 0$, $\mathbb{E}[|X_l(m, N)|^2] = \frac{m(N - m)}{N - 1}$, and $\mathbb{E}[U_l(m, N)^2] = \mathbb{E}[V_l(m, N)^2] = \frac{m(N - m)}{2(N - 1)}$ for $N \ne 2l$ (`integral_rvX_eq_zero`, `integral_norm_sq_rvX_eq`, `integral_rvU_sq_eq`, `integral_rvV_sq_eq`), together with the degenerate case $V_l(m, 2l) = 0$ (`rvV_eq_zero_of_eq_two_mul`).
   - Constructs the independent-Bernoulli comparison model $\widetilde{X}_l(m, N) = \sum_{n=1}^N e^{-i 2 n l \pi / N} B_n$ on `Fin N → Bool` under `bernoulliModelMeasure N m`, proves its first and second moments (`integral_tildeRvX_eq_zero`, `integral_norm_sq_tildeRvX_eq`, `integral_tildeRvU_sq_eq`, `integral_tildeRvV_sq_eq`), and establishes the variance and standard-deviation ratios $\frac{\mathrm{Var}[X_l(m, N)]}{\mathrm{Var}[\widetilde{X}_l(m, N)]} = \frac{N}{N - 1}$ and $\frac{\sigma[X_l(m, N)]}{\sigma[\widetilde{X}_l(m, N)]} = \sqrt{\frac{N}{N - 1}}$ alongside the Bessel's correction identity $\bar{s}_N^2 / s_N = N / (N - 1)$ (`variance_ratio_rvX_tildeRvX`, `std_ratio_rvX_tildeRvX`, `unbiasedSampleVariance_div_biasedSampleVariance` in `BernoulliComparison.lean`).

3. **Exponential Moment Bounds and General $\psi_2$ Orlicz Norm Estimates (Theorems 2.1–2.2, Proposition 2.3)**:
   - Proves two-sided exponential moment bounds for both normalized variables $|X_l|/m, U_l/m, V_l/m$ (`theorem_2_1_i`, `theorem_2_1_ii`, `theorem_2_1_iii`) and unnormalized variables $|X_l|, U_l, V_l$ (`theorem_2_2_i`, `theorem_2_2_ii`, `theorem_2_2_iii` in `ExponentialBounds.lean`) using Jensen's inequality for $\exp$ and uniform boundedness by $m$.
   - Deduces sub-Gaussian tail decay and two-sided $\psi_2$ Orlicz norm bounds for $|X_l(m, N)|$, $U_l(m, N)$, and $V_l(m, N)$ (`proposition_2_3_i`, `proposition_2_3_ii`, `proposition_2_3_iii`), as well as the corresponding bounds for $\Vert \cdot \Vert_{\psi_2}'$ and $\Vert \cdot \Vert_{\psi_2}''$ (`ExponentialBounds.lean`).

4. **Coprime Frequency Refinements (Propositions 2.4 and 2.6, Eq. (14)–(15))**:
   - When $\gcd(N, l) = 1$, re-indexes the phase multiset $\Phi(l, N)$ onto $\{0, \dots, N - 1\}$ (`phaseIdx`, `rvU_eq_sum_cos_image`, `rvV_eq_sum_sin_image`), proves closed-form Dirichlet cosine and sine sums (`sum_Ico_cos_two_pi_div`, `sum_Ico_sin_two_pi_div`), and establishes the sharp extremal subset bounds $|U_l(m, N)| \le \frac{\sin(m \pi / N)}{\sin(\pi / N)}$, $|V_l(m, N)| \le \mathrm{sineRefinementBound}(N, m)$, and $|X_l(m, N)| \le \frac{\sqrt{2} \sin(m \pi / N)}{\sin(\pi / N)}$ (`abs_rvU_le_of_coprime`, `abs_rvV_le_of_coprime`, `norm_rvX_le_of_coprime` in `CoprimeRefinement.lean`).
   - Concludes the refined $\psi_2$ Orlicz norm upper bounds of Proposition 2.4 and Proposition 2.6 (`proposition_2_4_rvU`, `proposition_2_4_rvV`, `proposition_2_6` in `CoprimeRefinement.lean`).

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1 (Definition 1.1, Eq. (1)–(3)) | Root-of-unity multiset $\Phi(l, N)$, subset-sum random variables $X_l, U_l, V_l$, probability mass | `Papers/arxiv_1803_04521/Defs.lean` |
| Section 1 (Eq. (4)–(6)) | First and second moments of $X_l(m, N)$, $U_l(m, N)$, and $V_l(m, N)$ | `Papers/arxiv_1803_04521/Moments.lean` |
| Section 1 (Eq. (7)–(13), Remark 1.2) | Bernoulli comparison model $\widetilde{X}_l(m, N)$, variance ratios, and Bessel's correction | `Papers/arxiv_1803_04521/BernoulliComparison.lean` |
| Section 2 (Definitions in lines 408–494) | Sub-Gaussian tail condition, $\psi_2$ Orlicz norm, equivalent norms $\Vert \cdot \Vert_{\psi_2}'$ and $\Vert \cdot \Vert_{\psi_2}''$ | `Papers/arxiv_1803_04521/Defs.lean` |
| Section 2 & Section 3 (Theorems 2.1–2.2, Proposition 2.3) | Exponential moment bounds and general two-sided $\psi_2$ Orlicz norm estimates | `Papers/arxiv_1803_04521/ExponentialBounds.lean` |
| Section 2 & Section 3 (Propositions 2.4 and 2.6, Eq. (14)–(44)) | Coprime phase re-indexing, Dirichlet trigonometric sums, and refined $\psi_2$ upper bounds | `Papers/arxiv_1803_04521/CoprimeRefinement.lean` |
| Formalization Notes | Degeneracy at $N = 2l$, counterexamples at $(2, 1, 1)$, and amended statements | `Papers/arxiv_1803_04521/Errata.lean`, `## Formalization Notes` |
