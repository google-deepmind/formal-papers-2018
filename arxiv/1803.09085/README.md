# Spectrum Sensing with Multiple Primary Users over Fading Channels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1803.09085v1`:

* **Authors**: Alexandros-Apostolos A. Boulogeorgos, Nestor D. Chatzidiamantis, George K. Karagiannidis
* **Title**: *Spectrum Sensing with Multiple Primary Users over Fading Channels*
* **arXiv**: `arXiv:1803.09085v1` (https://arxiv.org/abs/1803.09085)
* **Publication**: *IEEE Communications Letters*, Vol. 20, No. 7, pp. 1365–1368, July 2016 (DOI: https://doi.org/10.1109/LCOMM.2016.2554545)
* **Namespace**: `Papers.arxiv_1803_09085`
* **Modules**: `Occupancy.lean`, `SignalModel.lean`, `NakagamiSum.lean`, `UnconditionalCDF.lean`, `GroupedCDF.lean`, `DetectionProbabilities.lean`, `Benchmarks.lean`

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source
`Spectrum_Sensing_Nakagami_m_multiple_PUs.tex` of:

* Alexandros-Apostolos A. Boulogeorgos, Nestor D. Chatzidiamantis, and George K. Karagiannidis,
  *Spectrum Sensing with Multiple Primary Users over Fading Channels*, `arXiv:1803.09085v1`
  (2018), DOI: `10.1109/LCOMM.2016.2554545`.

For the pairwise distinct-scale condition on ungrouped Equation (6) and Equation (14) versus
grouped equal-scale coalescing in `GroupedCDF.lean`, see `## Scope`.

---

### 1. Missing Factor of `2` in the Denominator of Equation (5)

- **Location in `arXiv:1803.09085v1`**: Section III, Equation (5)
  (lines 167–171 of `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`).
- **Compiled statement**:
  After stating in Equation (4) (lines 163–165) that the conditional
  cumulative distribution function of the energy test statistic $T$ given channel realization $H$
  and occupancy configuration $\Theta$ is
  $$F_T(x \mid H, \Theta) = \frac{\gamma\!\left(N_s, \frac{N_s x}{2\sigma^2}\right)}{\Gamma(N_s)},$$
  Equation (5) rewrites this expression for integer $N_s$ using Gradshteyn and Ryzhik
  [9, Eq. (8.352/2)] as
  $$F_T(x \mid H, \Theta) = 1 - \sum_{n=0}^{N_s - 1} \frac{1}{n!}
    \left(\frac{N_s x}{\sigma^2}\right)^n \exp\!\left(-\frac{N_s x}{\sigma^2}\right),$$
  omitting the factor of $2$ in the denominator $2\sigma^2$.
- **Explanation**:
  By the integer-shape expansion of the regularized lower incomplete Gamma function
  $\frac{\gamma(N_s, z)}{\Gamma(N_s)} = 1 - \sum_{n=0}^{N_s - 1} \frac{z^n}{n!} e^{-z}$ at
  $z = \frac{N_s x}{2\sigma^2}$, the argument inside the power and exponential is
  $\frac{N_s x}{2\sigma^2}$ rather than $\frac{N_s x}{\sigma^2}$. All subsequent derivations in
  `arXiv:1803.09085v1` — specifically Step 1 of the proof of Theorem 1 (Equation (8),
  lines 209–214, which integrates
  $\left(\frac{N_s x}{2}\right)^n y^{-n} \exp\!\left(-\frac{N_s x}{2y}\right)$) and the proof of
  Lemma 1 (lines 241–249, where substituting $\sigma^2 = \frac{\sigma_w^2}{2}$ yields
  $\frac{N_s x}{2\sigma^2} = \frac{N_s x}{\sigma_w^2}$ in Equation (11)) — use the intended argument
  $\frac{N_s x}{2\sigma^2}$ from Equation (4).
- **Lean counterexample and amended statement**:
  In `Papers/arxiv-1803.09085/SignalModel.lean`:
  - `Papers.arxiv_1803_09085.condEnergyCDF_ne_printed_eq5_at_one` proves at $N_s = 1$,
    $\sigma^2 = 1$, and $x = 2$ that `condEnergyCDF 1 1 2` ($= 1 - e^{-1}$) differs from the
    printed Equation (5) right-hand side ($1 - e^{-2}$).
  - `Papers.arxiv_1803_09085.condEnergyCDF_eq_one_sub_sum` and
    `Papers.arxiv_1803_09085.cdf_receivedEnergyTestStatistic_eq_one_sub_sum` prove the exact
    identity with $\frac{N_s x}{2\sigma^2}$ for all integers $N_s \ge 1$, $\sigma^2 > 0$, and
    $x \ge 0$.

---

### 2. Unbound Variable `x` Instead of Threshold `γ` in the All-Idle Term of Equation (13)

- **Location in `arXiv:1803.09085v1`**: Section III, Equation (13)
  (lines 258–264 of
  `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`).
- **Compiled statement**:
  The multi-PU false-alarm probability is written at threshold $\gamma$ as
  $$P_{\mathbf{fa}}(\gamma) =
    \sum_{i=1}^{\operatorname{card}(\tilde{\Theta}_{0,1})} P_r(\Theta_{0,1})
      \bigl(1 - F_T(\gamma \mid \tilde{\Theta}_{0,1})\bigr)
    + P_r(\Theta_0) \sum_{n=0}^{N_s - 1} \frac{1}{n!}
      \left(\frac{N_s x}{\sigma_w^2}\right)^n
      \exp\!\left(-\frac{N_s x}{\sigma_w^2}\right),$$
  retaining the dummy variable $x$ from Lemma 1 (Eq. (11), lines 240–244)
  in the all-idle term instead of substituting $\gamma$.
- **Explanation**:
  By definition of the false-alarm event $T > \gamma$ when $\theta_1 = 0$, the all-idle
  contribution is $P_r(\Theta_0)\bigl(1 - F_T(\gamma \mid \Theta_0)\bigr)$. Substituting
  $x = \gamma$ into Lemma 1 yields
  $\sum_{n=0}^{N_s - 1} \frac{1}{n!}\left(\frac{N_s \gamma}{\sigma_w^2}\right)^n \exp\!\left(-\frac{N_s \gamma}{\sigma_w^2}\right)$,
  matching the single-PU false-alarm formula in Equation (17)
  (lines 318–321). Whenever $P_r(\Theta_0) \ne 0$ and $x \ne \gamma$ ($x, \gamma \ge 0$), the
  literal expression with $x$ disagrees with $P_{\mathbf{fa}}(\gamma)$.
- **Lean counterexample and amended statement**:
  In `Papers/arxiv-1803.09085/DetectionProbabilities.lean`:
  - `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_ne_printed_eq13_of_ne` proves that for all
    $N_s \ge 1$, $\sigma_w^2 > 0$, $P_r(\Theta_0) \ne 0$, and $x, \gamma \ge 0$ with $x \ne \gamma$,
    the true false-alarm probability differs from the printed expression evaluated at $x$;
    `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_ne_printed_eq13_at_one` instantiates this at
    $N_s = 1$, $\sigma_w^2 = 1$, $\gamma = 1$, and $x = 0$.
  - `Papers.arxiv_1803_09085.multiPUFalseAlarmProb`,
    `Papers.arxiv_1803_09085.condProbReal_gt_receivedEnergyTestStatistic_falseAlarm`,
    `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_eq_groupedClosedForm`, and
    `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_eq_closedForm` formalize the repaired
    identity evaluated at $\gamma$.

## Source & Attribution

- **Title**: *Spectrum Sensing with Multiple Primary Users over Fading Channels*
- **Author(s)**: Alexandros-Apostolos A. Boulogeorgos, Nestor D. Chatzidiamantis, George K. Karagiannidis
- **Copyright**: Copyright © 2018 Alexandros-Apostolos A. Boulogeorgos, Nestor D. Chatzidiamantis, George K. Karagiannidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.09085 (`arXiv:1803.09085v1`); DOI: https://doi.org/10.1109/LCOMM.2016.2554545; IEEE Communications Letters (Volume: 20, Issue: 7, July 2016)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate steps, lemmas, theorems, and special cases in the English-language
preprint `arXiv:1803.09085v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms. Note the following mathematical scope
details and formalization notes:

- **Integer Nakagami shape factors and grouped vs. distinct scales**: As in the paper (Theorem 1,
  line 223, and Footnote 1), the Karagiannidis–Sagias–Tsiftsis partial-fraction expansion
  `nakagamiSumWeight` applies to integer Nakagami shape factors $m_i \ge 1$. Its ungrouped form
  ([11, Eqs. (8)–(9)], `unconditionalEnergyCDFClosedForm`) requires pairwise distinct active-PU
  Gamma scale parameters $b_i \ne b_q$ for $i \ne q$ (so $(1/b_i - 1/b_q)^{-j}$ is non-singular).
  Because Section IV Fig. 2 (`SNR = 0 dB`, `INR_1 = 0 dB`) exhibits tied scales $b_0 = b_1 = 1/2$,
  `GroupedCDF.lean` coalesces identical scales (`groupedNakagamiShape`, `groupedNakagamiWeight`,
  `unconditionalEnergyCDFGroupedClosedForm`), establishing Theorem 1, Special Case 1, Eqs. (12)–(13),
  and the Section IV Fig. 2 benchmark without any distinctness restriction.
- **Section IV figures and Monte-Carlo simulations**: Figures 1–3 (`ROC_1PU_v2.eps`,
  `ROC_6PU_letter_v3.eps`, `ROC_N_PUs_v3.eps`) plot numerical
  analytical ROC curves alongside Monte-Carlo simulation markers; numerical Monte-Carlo curves
  are empirical plots rather than theorems, while the analytical formulas, joint product probability
  realizations, Fig. 2 tied-scale 6-PU parameters, $p = 0$ single-PU reduction, SNR monotonicity,
  threshold antitonicity, and multi-PU false-alarm inflation are formally proved.
- **Formalization notes**: Two printed typos in `arXiv:1803.09085v1` (a missing factor of `2` in
  Eq. (5) and an unbound dummy variable `x` instead of $\gamma$ in the all-idle term of Eq. (13))
  are counterexampled and repaired in Lean; see `## Formalization Notes`.

### Module Overview

1. **Chaudhry–Zubair Extended Incomplete Gamma Function** (`PaperLib/Analysis/SpecialFunctions/ExtendedIncompleteGamma.lean`):
   Formalizes $\Gamma(\alpha, x, b, \beta) = \int_{\max(x, 0)}^\infty t^{\alpha - 1} \exp(-t - b t^{-\beta})\,\mathrm{d}t$ ([10, Eq. (6.2)]) as `Real.extendedIncompleteGamma`, proving integrability for all $\alpha, \beta \in \mathbb{R}$ when $x > 0$ and $b \ge 0$, reduction to `Real.upperIncompleteGamma` at $b = 0$, strict positivity, monotonicity in $x$ and $b$, differentiation with respect to the lower limit $x$, the scaling change of variables $z = y / b_i$, and the binomial expansion of $(y - c)^{k - 1}$ inside shifted power–exponential integrals.
2. **Primary-User Occupancy Configurations and Active Subsets** (`Papers/arxiv-1803.09085/Occupancy.lean`):
   Formalizes primary-user occupancy configurations $\Theta \in \{0, 1\}^M$ (`OccupancyConfig`), active primary-user subsets $\tilde{\Theta}$ (`activePUs`, `activePUCount`), the partition into $\Theta_0$ (`allIdleConfig`), $\Theta_1$ (`firstPUActiveConfigs`), and $\Theta_{0,1}$ (`interfererOnlyConfigs`) with exact cardinalities $2^M$ and $2^M - 1$, canonical order-preserving active-PU parameter restrictions (`activePUIndex`, `activePUParam`), and independent Bernoulli-$p$ interferer occupancy distributions (`bernoulliInterfererProb`, `jointOccupancyProb`).
3. **Multi-PU Baseband Signal Model and Conditional Chi-Squared Energy Statistics** (`Papers/arxiv-1803.09085/SignalModel.lean`):
   Formalizes the complex baseband received signal model $y(n) = \sum_{i=1}^M \theta_i h_i(n) d_i^{-\xi_i / 2} s_i(n) + w(n)$ (Eq. (1)), the classical energy detector test statistic $T = \frac{1}{N_s} \sum_{n=0}^{N_s - 1} |y(n)|^2$ and its direct composition `receivedEnergyTestStatistic` (Eq. (2)), the conditional per-component Gaussian variance $\sigma^2(H, \Theta)$ (Eq. (3)) derived from mutually independent circular-symmetric complex random variables (`second_moments_receivedSignalSample_of_iIndepFun`) and proper complex Gaussian processes (`hasLaw_re_im_receivedSignalSample_properComplexGaussian`), the conditional chi-squared distribution `condEnergyMeasure` (`hasLaw_energyTestStatistic_condEnergyMeasure`, `hasLaw_receivedEnergyTestStatistic_condEnergyMeasure`) and cumulative distribution function `condEnergyCDF` (Eqs. (4) and (5), plus the Eq. (5) formalization note witness), and Lemma 1 (all-idle energy test statistic CDF, Eq. (11)).
4. **Nakagami-$m$ Power Laws, Partial-Fraction Weights, and Shifted Sum PDF** (`Papers/arxiv-1803.09085/NakagamiSum.lean`):
   Proves the measure-theoretic pushforward connecting `TauCeti.Probability.nakagamiMeasure` to `ProbabilityTheory.gammaScaleMeasure` under squaring and path-loss scaling (`puChannelScale`, `map_receivedPower_nakagamiMeasure`), defines the Karagiannidis–Sagias–Tsiftsis partial-fraction coefficients $\Xi(i, k)$ (`nakagamiSumWeight`) via the corrected recurrence in Footnote 1, proves their exact agreement with `TauCeti.Probability.hypoexponentialCoeff` and unit weight sum $\sum_{i=1}^L \sum_{k=1}^{a_i} \Xi(i, k) = 1$ for arbitrary integer shapes $a_i \ge 1$ and pairwise distinct positive scales $b_i > 0$, and formalizes the shifted sum-of-squared-Nakagami law `nakagamiSumShiftedMeasure` (`hasLaw_condComponentVariance_nakagamiSumShiftedMeasure`) and Lebesgue density `nakagamiSumShiftedPDF` (Eq. (7)).
5. **Unconditional Energy CDF and Special Cases** (`Papers/arxiv-1803.09085/UnconditionalCDF.lean`):
   Formalizes the unconditional mixture distribution `unconditionalEnergyMeasure`, links its `ProbabilityTheory.cdf` and strict tail `(Ioi γ)` to `unconditionalEnergyCDF`, proves Theorem 1 (Eq. (6)), all intermediate integral steps in its proof (Eqs. (8), (9), and (10)), and its end-to-end unconditional `HasLaw` and `cdf` on `receivedEnergyTestStatistic`, and derives Special Case 1 (Rayleigh fading, Eq. (14)) and Special Case 2 (single primary user scenario, Eqs. (15), (16), and (17), including direct strict-tail event probability identities $\mathbb{P}(T > \gamma)$).
6. **Grouped-Scale Closed-Form CDF** (`Papers/arxiv-1803.09085/GroupedCDF.lean`):
   Coalesces equal active-PU scales (`groupedNakagamiShape`, `groupedNakagamiWeight`, `nakagamiSumGroupedPDF`, `unconditionalEnergyCDFGroupedClosedForm`) to prove Theorem 1 and Special Case 1 on arbitrary positive scales without distinctness hypotheses, establishes boundary behavior (`unconditionalEnergyCDF_of_nonpos`, `cdf_unconditionalEnergyMeasure_lt_one`, `singlePUDetectionProb_pos`, `singlePUDetectionProb_le_one`), and contrasts tied-scale behavior against the literal distinct-scale formula (`rayleighEnergyCDFClosedForm_degenerate_eq_one_at_equal_scales` and `cdf_unconditionalEnergyMeasure_lt_rayleigh_equal_scales`).
7. **Multi-PU Detection/False-Alarm Probabilities and Joint Conditioning** (`Papers/arxiv-1803.09085/DetectionProbabilities.lean`):
   Formalizes `occupancyEnergyMeasure`, `occupancyEnergyCDF`, and strict-tail event probabilities $\mathbb{P}(T > \gamma \mid \Theta)$, the multi-PU detection and false-alarm probabilities $P_{\mathbf{d}}(\gamma)$ (Eq. (12)) and $P_{\mathbf{fa}}(\gamma)$ (Eq. (13)) with both grouped-scale and distinct-scale closed-form evaluations for arbitrary integer Nakagami shapes $m_i \ge 1$ and Rayleigh fading, full random-occupancy conditional probability laws `condProbReal_gt_receivedEnergyTestStatistic_detection` and `_falseAlarm` (including Bernoulli-$p$ interferer specializations), Eq. (13) formalization note witnesses (`multiPUFalseAlarmProb_ne_printed_eq13_*`), and zero-interferer single-PU reductions.
8. **Stochastic Realizations, Section IV Benchmarks, and Analytical Monotonicity** (`Papers/arxiv-1803.09085/Benchmarks.lean`):
   Bridges `TauCeti.Probability.properComplexGaussianMeasure` and `TauCeti.Probability.nakagamiMeasure` directly to the paper's zero-mean second-moment and Rayleigh envelope assumptions, constructs the universal joint probability space (`SensingOmega`, `sensingMeasure`) supporting `(Θ, h, s, w)` for arbitrary valid parameters, proves joint non-vacuity on both a heterogeneous 3-PU Nakagami-$m$ system and the exact Section IV Fig. 2 6-PU Rayleigh configuration (including tied scales `b 0 = b 1 = 1 / 2` and the $p = 0$ benchmark reduction), and establishes Section IV analytical monotonicity (`singlePUDetectionProb_lt_strictMono_power`, `multiPUFalseAlarmProb_strictAntiOn`, `singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb`, and `singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb_bernoulli`).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module |
|:--- |:--- |
| Section I (Notations: $\gamma(\cdot,\cdot)$, $\Gamma(\cdot,\cdot)$, $\Gamma(\alpha, x, b, \beta)$) | `PaperLib/Analysis/SpecialFunctions/ExtendedIncompleteGamma.lean` |
| Section II (Occupancy sets $\Theta, \tilde{\Theta}, \Theta_0, \Theta_1, \Theta_{0,1}$) | `Papers/arxiv-1803.09085/Occupancy.lean` |
| Section II (Eq. (1)) & Section III (Eqs. (2)–(5), Lemma 1 Eq. (11)) | `Papers/arxiv-1803.09085/SignalModel.lean` |
| Section III (Footnote 1 weights $\Xi(i, k)$, shifted sum law & PDF Eq. (7)) | `Papers/arxiv-1803.09085/NakagamiSum.lean` |
| Section III (Theorem 1 Eq. (6), proof steps Eqs. (8)–(10), Special Cases 1 & 2 Eqs. (14)–(17)) | `Papers/arxiv-1803.09085/UnconditionalCDF.lean` |
| Section III (Tied-scale grouped closure of Theorem 1 & Special Case 1) | `Papers/arxiv-1803.09085/GroupedCDF.lean` |
| Section III (Multi-PU $P_{\mathbf{d}}$ Eq. (12), $P_{\mathbf{fa}}$ Eq. (13), joint conditioning) | `Papers/arxiv-1803.09085/DetectionProbabilities.lean` |
| Section II (Gaussian/Nakagami moment assumptions) & Section IV (Figs. 1–3 benchmarks & monotonicity) | `Papers/arxiv-1803.09085/Benchmarks.lean` |
