# Multifractal Dimensions for Projections of Measures (`arXiv:1806.04636v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bilel Selmi, *Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`; Boletim da Sociedade Paranaense de Matemática 2019, DOI `10.5269/bspm.44913`).

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks from `main.tex` are formalized inside `namespace Papers.arxiv_1806_04636` and verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with one regularity/scope clarification (Example 3.1) and two statement discrepancies in the preprint refuted by explicit compiling counterexamples and repaired with sharp statements (see [Formalization Notes](#formalization-notes)).

---

## Source & Attribution

- **Title**: *Multifractal dimensions for projections of measures*
- **Author(s)**: Bilel Selmi
- **Copyright**: Copyright © 2018 Bilel Selmi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.04636 (`arXiv:1806.04636v2`); DOI: https://doi.org/10.5269/bspm.44913; Boletim da Sociedade Paranaense de Matemática 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Regularity Clarification & Statement Repairs**: Three items in `arXiv:1806.04636v2` are noted in [Formalization Notes](#formalization-notes):
  1. **Example 3.1 (`main.tex:682-757`)**: `DerangedCantorConfig` records explicit uniform contraction and relative-gap lower bounds (`cMin > 0`, `gMin > 0`, matching Baek's regularity hypotheses in `[B11, B1, BB]`), and separates the general deranged Cantor dimension formulas (in terms of $\log \nu(I_n(x)) / \log |I_n(x)|$) from the middle-third ($c = 1/3$) specialization where the $-\log_3$ increment average $S_n(x)/n$ agrees with $\log \nu(I_n(x)) / \log |I_n(x)|$.
  2. **Example 3.2, Eq. (3.2) (`main.tex:995-1005`)**: under only $\nu \ll \mu$ and $\mu$ quasi-Bernoulli, $\tau_\nu'(1)$ need not exist (`not_differentiableAt_tau_telescopingSpikeMeasure`, `counterexample_example3_2_literal_e2`). Both the Borel–Cantelli $\tau_\mu'(1)$ formula under $\nu \ll \mu$ alone (`example3_2_e2_of_ac`, `example3_2_dimensions_of_ac`) and the sharp repair requiring $\nu$ quasi-Bernoulli (`example3_2_e2_sharp_repair`, `example3_2_dimensions_sharp_repair`) are proved.
  3. **Lemma 4.3 (2) (`main.tex:1148-1152`)**: the universal quantifier `∀ x ∈ ℝⁿ` inside `γ_{n,m}-a.e. V` fails for point-mass measures (`dirac_counterexample_lemma4_3_part2`, and even on $\operatorname{supp}(\mu)$ in `support_counterexample_lemma4_3_part2`). Both the fixed-$x$ Falconer–O'Neil statement (`ae_measure_projectedClosedBall_le_rpow_radialConv`) and the Fubini $(\gamma_{n,m} \otimes \nu)$-a.e. statement (`ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv`) are proved, establishing Proposition 4.2, Theorem 4.1, and Remark 4.1 in full.

---

## Reusable Domain Modules (`PaperLib/`)

- [`PaperLib/MeasureTheory/Geometric/MultifractalMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Geometric/MultifractalMeasure.lean): centered $\delta$-packings and $\delta$-coverings, ball weight $\mu(\overline{B}(x, r))^q (2 r)^t$, Olsen's multifractal packing pre-measure and Borel measure $P_\mu^{q,t}, \mathcal{P}_\mu^{q,t}$, centered multifractal Hausdorff pre-measure and Borel measure $\overline{\mathcal{H}}_\mu^{q,t}, \mathcal{H}_\mu^{q,t}$, Besicovitch covering comparison $\mathcal{H}_\mu^{q,t} \le \xi \mathcal{P}_\mu^{q,t}$, and $q = 0$ comparisons with `hausdorffMeasure` and `packingMeasure`.
- [`PaperLib/MeasureTheory/Geometric/MultifractalDimension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Geometric/MultifractalDimension.lean): $\overline{\mathbb{R}}$-valued multifractal Hausdorff, packing, and pre-packing dimensions $\dim_\mu^q(E), \mathrm{Dim}_\mu^q(E), \Delta_\mu^q(E)$, threshold characterizations, countable/binary union rules, Besicovitch comparison $\dim_\mu^q(E) \le \mathrm{Dim}_\mu^q(E) \le \Delta_\mu^q(E)$, and $q = 0$ identifications with $\dim_{\mathrm{H}}, \dim_{\mathrm{P}}, \overline{\dim}_{\mathrm{B}}$.

---

## Paper Modules (`Papers/arxiv_1806_04636/`)

All modules live under module root `Papers.arxiv_1806_04636.*`.

### Section 3: Multifractal Dimensions of Measures, Local Indices, Unidimensionality, and Examples

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Definition 3.1, Definition 3.2, Definition 3.3 (`391-435`, `759-765`), Theorem 3.1 (`442-498`), local ratio (`513-529`) | `lowerMultifractalHausdorffDim`, `upperMultifractalHausdorffDim`, `lowerMultifractalPackingDim`, `upperMultifractalPackingDim`, `IsMultifractalUnidimensional`, `IsExactMultifractalPackingDim`, `lowerMultifractalHausdorffDim_eq_iSup_ac`, `upperMultifractalHausdorffDim_eq_iInf_mutuallySingular`, `lowerMultifractalPackingDim_eq_iSup_ac`, `upperMultifractalPackingDim_eq_iInf_mutuallySingular`, `localMultifractalRatio`, `lowerLocalMultifractalDim`, `upperLocalMultifractalDim`, `measurable_lowerLocalMultifractalDim`, `measurable_upperLocalMultifractalDim` |
| `LocalDimension.lean` | Theorem 3.2 (`522-654`), Corollary 3.1 (`656-680`) | `lowerMultifractalHausdorffDim_eq_essInf`, `upperMultifractalHausdorffDim_eq_essSup`, `lowerMultifractalPackingDim_eq_essInf`, `upperMultifractalPackingDim_eq_essSup`, `le_lowerMultifractalHausdorffDim_iff_ae`, `upperMultifractalHausdorffDim_le_iff_ae`, `le_lowerMultifractalPackingDim_iff_ae`, `upperMultifractalPackingDim_le_iff_ae` |
| `Unidimensionality.lean` | Lemma 3.1 & Theorem 3.3 (`773-820`), Theorem 3.4 (`823-895`), Proposition 3.1 (`896-955`), Remark 3.3 (`956-964`) | `multifractalHausdorff_support_iff_ac_singular`, `isMultifractalUnidimensional_tfae`, `isExactMultifractalPackingDim_tfae`, `isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_lipschitzOn`, `isMultifractalUnidimensional_and_exactPackingDim_of_ergodic_support`, `dim_eq_of_ae_localMultifractalDim_eq`, `lowerHausdorffDim_eq_essInf_lowerPointwiseDim`, `upperPackingDim_eq_essSup_upperPointwiseDim` |
| `DerangedCantor.lean` | Example 3.1 (`682-757`, Baek `[BB, Lemma 1]`, $c = 1/3$ case) | `DerangedCantorConfig`, `derangedCantorSet`, `cantorWord`, `cantorCylinder`, `lower_ball_dim_eq_cylinder_derangedCantor`, `upper_ball_dim_eq_cylinder_derangedCantor`, `lowerMultifractalHausdorffDim_derangedCantor`, `upperMultifractalPackingDim_derangedCantor`, `middleThirdConfig`, `cantorAverage_middleThird_eq_log_div_log`, `lowerMultifractalHausdorffDim_middleThird`, `upperMultifractalPackingDim_middleThird`, `quarterConfig`, `twoPointCantorMeasure`, `example3_1_cantorAverage_ne_of_quarterConfig`, `example3_1_joint_nonvacuity_witness` |
| `CantorSpace.lean` | Example 3.2 setup (`967-977`) | `CantorSeq`, `cantorShift`, `wordCyl`, `cantorCyl`, `wordsOfLength`, `CylinderWeight`, `measureOfCylinderWeight` |
| `CantorDimension.lean` | Example 3.2 ultrametric balls & dims (`988-1005`) | `cantorLevel`, `closedBall_pow_half_eq_cantorCyl`, `localMultifractalDim_eq_of_tendsto_cantorCyl`, `dim_eq_of_ae_localMultifractalDim_eq_cantor` |
| `QuasiBernoulliPressure.lean` | Example 3.2 $\tau_\mu$, convexity & degenerate case (`967-987`) | `IsQuasiBernoulliMeasure`, `tauSum`, `tauPre`, `tau`, `tendsto_tauPre`, `abs_tau_sub_tauPre_le`, `tau_one`, `convexOn_tau`, `hasDerivAt_tau_one_of_degenerate` |
| `QuasiBernoulliTilted.lean` | Auxiliary tilted measures $\mu_p$ & ergodicity (`985-987`) | `tiltedShiftProb`, `measurePreserving_tiltedShiftProb`, `tiltedShiftProb_wordCyl_bounds`, `ergodic_tiltedShiftOne` |
| `QuasiBernoulliDerivative.lean` | Cross-entropy & differentiability of $\tau_\mu$ at $1$ (`985-987`) | `shiftCrossEntropy`, `quasientropyLimit`, `tau_le_mul_quasientropyLimit`, `tendsto_tiltedShiftProb_real_wordCyl`, `hasDerivAt_tau_one_of_pos`, `exists_hasDerivAt_tau_one` |
| `QuasiBernoulliDimension.lean` | Example 3.2, Eq. (3.1), sound Eq. (3.2), dims (`985-1005`) | `tendsto_cantorCyl_of_pos_quasiBernoulli`, `example3_2_e1`, `ae_tendsto_sub_logb_cantorCyl_zero_of_ac`, `example3_2_e2_of_ac`, `example3_2_dimensions_of_ac` |
| `QuasiBernoulliCounterexample.lean` | Example 3.2 counterexample & sharp repair (`995-1005`) | `fairCoinMeasure`, `telescopingSpikeMeasure`, `tau_telescopingSpikeMeasure_of_one_le`, `tau_telescopingSpikeMeasure_of_Ioc`, `not_differentiableAt_tau_telescopingSpikeMeasure`, `counterexample_example3_2_literal_e2`, `example3_2_e2_sharp_repair`, `example3_2_dimensions_sharp_repair`, `example3_2_joint_nonvacuity_witness` |

### Section 4: Orthogonal Projections, Convolution Kernels, and Dimension Conservation

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `ProjectionMeasure.lean` | Projections & kernels (`1032-1088`) | `grassmannSubspace`, `orthProjMap`, `projectedMeasure`, `support_projectedMeasure`, `integral_projectedMeasure`, `grassmannKernel`, `radialKernel`, `grassmannConv`, `radialConv`, `grassmannConv_eq_integral_projectedMeasure`, `radialConv_eq_integral_Ioi` |
| `KernelEquivalence.lean` | $\overline{\phi}_r^m \asymp \phi_r^m$ & $\mu * \overline{\phi}_r^m \asymp \mu * \phi_r^m$ (`1070-1088`) | `exists_bounds_grassmannKernel`, `exists_bounds_grassmannConv` |
| `AhlforsRegularity.lean` | Lemma 4.1 (`1094-1101`), Definition 4.1 (`1102-1111`), Lemma 4.2 (1) (`1113-1119`) | `exists_pos_mul_rpow_le_radialConv`, `IsAhlforsRegularSet`, `measure_closedBall_le_radialConv` |
| `ConvolutionDecay.lean` | Lemma 4.2 (2) / O'Neil Lemma 5.8 (`1120-1133`) | `ae_radialConv_le_rpow_mul_measure_closedBall` |
| `ProjectionBallEstimate.lean` | Lemma 4.3 (`1139-1154`), counterexamples & repairs | `ae_rpow_radialConv_le_measure_projectedClosedBall`, `not_exists_lemma4_3_part2_dirac`, `dirac_counterexample_lemma4_3_part2`, `support_counterexample_lemma4_3_part2`, `ae_measure_projectedClosedBall_le_rpow_radialConv`, `ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv` |
| `ProjectionDimensions.lean` | Convolution indices (`1164-1176`), Proposition 4.1 (`1177-1232`), Proposition 4.2 (`1237-1247`), Theorem 4.1 (`1253-1281`), Remark 4.1 (`1282-1285`) | `convLocalMultifractalRatio`, `lowerConvMultifractalDim`, `upperConvMultifractalDim`, `ae_convLocalMultifractalDim_eq`, `ae_lowerConvMultifractalDim_eq_of_pos`, `ae_lowerConvMultifractalDim_eq_of_nonpos`, `upperMultifractalHausdorffDim_le_of_nonpos`, `ae_grassmann_ae_localMultifractalDim_projected_eq`, `projectionDimensions_packing`, `projectionDimensions_hausdorff`, `projectionDimensions_hausdorff_pos`, `projectionDimensions_hausdorff_nonpos`, `falconer_oneil_projection`, `section4_joint_nonvacuity_witness` |

## Formalization Notes

This section records one regularity/scope adjustment and two statement discrepancies identified while formalizing Bilel Selmi, *Multifractal dimensions for projections of measures* (`arXiv:1806.04636v2`, `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For the two statement discrepancies, the literal statement from the preprint is accompanied by an explicit counterexample in `Papers.arxiv_1806_04636`, paired with sharp repaired theorems and joint non-vacuity witnesses.

---

### 1. Example 3.1 (`main.tex:682-757`): Uniform Regularity Bounds and General vs. Middle-Third ($c = 1/3$) Ratio Formula

- **Source location**: Section 3, Example 3.1, `main.tex:682-757` (`arXiv:1806.04636v2`).
- **Source statement**: For a deranged Cantor set $\mathcal{C} = \bigcap_{n \ge 0} \mathcal{C}_n$ with contraction ratios $c_{\varepsilon, 1}, c_{\varepsilon, 2}$, lines `721-726` define $X_n(x) = -\log_3(\nu(I_n(x)) / \nu(I_{n-1}(x)))$ and state $S_n(x)/n = (X_1(x) + \dots + X_n(x))/n = \log \nu(I_n(x)) / \log |I_n(x)|$, then invoke Baek's cylinder-to-ball comparison (`[BB, Lemma 1]`, lines `728-737`) to express the four multifractal dimensions in terms of $S_n(x)/n$.
- **Formalization adjustment (`DerangedCantor.lean`)**:
  - **Uniform contraction and gap lower bounds**: Applying Baek's lemma (`[BB, Lemma 1]`) requires uniform positive lower bounds on the contraction ratios ($c_{\varepsilon, i} \ge c_{\min} > 0$) and on the relative lengths of the deleted middle gaps ($g_{\min} > 0$), matching the standing regularity hypotheses in Baek's papers `[B11, B1, BB]`. These hypotheses are recorded explicitly as `cMin > 0` and `gMin > 0` in `DerangedCantorConfig`.
  - **General deranged Cantor sets vs. middle-third ($c = 1/3$) specialization**: The identity $S_n(x)/n = \log \nu(I_n(x)) / \log |I_n(x)|$ holds when $|I_n(x)| = 3^{-n}$ (the middle-third case $c_{\varepsilon, 1} = c_{\varepsilon, 2} = 1/3$), whereas for unequal contraction ratios $\log |I_n(x)|$ need not equal $-n \log 3$ (verified explicitly for `quarterConfig` with $c = 1/4$ and `twoPointCantorMeasure` in `example3_1_cantorAverage_ne_of_quarterConfig`). Accordingly, `DerangedCantor.lean` proves both:
    - For every `cfg : DerangedCantorConfig`, Baek's cylinder-to-ball comparison (`lower_ball_dim_eq_cylinder_derangedCantor`, `upper_ball_dim_eq_cylinder_derangedCantor`) and all four multifractal dimension formulas using $\log \nu(I_n(x)) / \log |I_n(x)|$ (`lowerMultifractalHausdorffDim_derangedCantor`, `upperMultifractalHausdorffDim_derangedCantor`, `lowerMultifractalPackingDim_derangedCantor`, `upperMultifractalPackingDim_derangedCantor`).
    - For the middle-third specialization `middleThirdConfig` ($c = 1/3$), the exact identity `cantorAverage_middleThird_eq_log_div_log` ($S_n(x)/n = \log \nu(I_n(x)) / \log |I_n(x)|$) and the corresponding $S_n(x)/n$ multifractal dimension formulas (`lowerMultifractalHausdorffDim_middleThird`, `upperMultifractalHausdorffDim_middleThird`, `lowerMultifractalPackingDim_middleThird`, `upperMultifractalPackingDim_middleThird`), together with the joint non-vacuity witness `example3_1_joint_nonvacuity_witness`.

---

### 2. Example 3.2, Eq. (3.2) (`main.tex:995-1005`): Differentiability of $\tau_\nu$ at $p = 1$

- **Source location**: Section 3, Example 3.2, `main.tex:985-1005` (Eq. (3.2) and following dimension equality, `arXiv:1806.04636v2`).
- **Source statement**: For Borel probability measures $\mu$ and $\nu$ on the binary Cantor space $\mathcal{C} = \{0, 1\}^{\mathbb{N}}$ with $\nu \ll \mu$ and $\mu$ quasi-Bernoulli, the preprint states in Eq. (3.2) (`main.tex:995-999`):
  $$\lim_{n \to \infty} \frac{\log_2 \nu(I_n(x))}{-n} = -\tau_\nu'(1) = -\tau_\mu'(1) \quad \text{for } \nu\text{-a.e. } x \in \mathcal{C},$$
  and deduces at `main.tex:1004` that
  $$\dim_\mu^q(\nu) = \mathrm{Dim}_\mu^q(\nu) = (q - 1)\tau_\mu'(1) = (q - 1)\tau_\nu'(1).$$
- **Discrepancy**: While absolute continuity $\nu \ll \mu$ preserves the $\nu$-almost everywhere cylinder scaling rate (`example3_2_e2_of_ac` and `example3_2_dimensions_of_ac` in `QuasiBernoulliDimension.lean`, giving $-\tau_\mu'(1)$ and $(q - 1)\tau_\mu'(1)$ via a Borel–Cantelli cylinder comparison), $\nu$ itself need not be quasi-Bernoulli and $\tau_\nu$ need not be differentiable at $p = 1$, so $-\tau_\nu'(1) = -\tau_\mu'(1)$ and $(q - 1)\tau_\nu'(1) = (q - 1)\tau_\mu'(1)$ fail in general. (Heurteaux's results `[H2]` cited in the paper prove differentiability of $\tau_\nu$ at $1$ when $\nu$ itself is quasi-Bernoulli.)
- **Formal counterexample (`Papers.arxiv_1806_04636`, `QuasiBernoulliCounterexample.lean`)**:
  - $\mu =$ `fairCoinMeasure` (symmetric Bernoulli $(1/2, 1/2)$ measure on `CantorSeq`, quasi-Bernoulli with $C = 1$, $\tau_\mu(p) = 1 - p$, and $\tau_\mu'(1) = -1$).
  - $\nu =$ `telescopingSpikeMeasure` (supported on cylinders $0^j 1$ with mass $\frac{1}{(j+1)(j+2)}$, satisfying `telescopingSpikeMeasure_ac_fairCoin` : $\nu \ll \mu$).
  - We prove `tau_telescopingSpikeMeasure_of_one_le` ($\tau_\nu(p) = 0$ for $p \ge 1$) and `tau_telescopingSpikeMeasure_of_Ioc` ($\tau_\nu(p) = 1 - p$ for $0 < p \le 1$). Consequently $\tau_\nu$ has left derivative $-1$ and right derivative $0$ at $p = 1$, failing differentiability (`not_differentiableAt_tau_telescopingSpikeMeasure`) and failing the literal Eq. (3.2) / `main.tex:1004` derivative equalities for every $q \neq 1$ (`counterexample_example3_2_literal_e2`).
- **Sharp repairs & joint non-vacuity**:
  - **Without extra hypotheses on $\nu$**: `example3_2_e2_of_ac` and `example3_2_dimensions_of_ac` (`QuasiBernoulliDimension.lean`) prove that $\nu$-a.e. $\log_2 \nu(I_n(x)) / (-n) \to -\tau_\mu'(1)$ and $\dim_\mu^q(\nu) = \mathrm{Dim}_\mu^q(\nu) = (q - 1)\tau_\mu'(1)$ under the exact hypotheses $\nu \ll \mu$ and `IsQuasiBernoulliMeasure μ C`.
  - **Restoring $\tau_\nu'(1)$**: `example3_2_e2_sharp_repair` and `example3_2_dimensions_sharp_repair` (`QuasiBernoulliCounterexample.lean`) prove the full Eq. (3.2) and `main.tex:1004` equalities when both $\mu$ and $\nu$ are quasi-Bernoulli with $\nu \ll \mu$.
  - **Non-vacuity**: `example3_2_joint_nonvacuity_witness` verifies all hypotheses jointly on `(fairCoinMeasure, fairCoinMeasure)` for every $q \in \mathbb{R}$.

---

### 3. Lemma 4.3 (2) (`main.tex:1148-1152`): Quantifier Order in Projection Ball Upper Bound

- **Source location**: Section 4, Lemma 4.3 (2), `main.tex:1139-1154` (citing `[FN]`, Falconer and O'Neil, *Convolutions and the geometry of multifractal measures*, Math. Nachr. 204 (1999), Lemma 2.1, `arXiv:1806.04636v2`).
- **Source statement**: For $1 \le m \le n$, a compactly supported Borel probability measure $\mu$ on $\mathbb{R}^n$, and $\varepsilon > 0$:
  > For $\gamma_{n,m}$-almost all $V \in G_{n,m}$, for all $x \in \mathbb{R}^n$ and for sufficiently small $r$, $r^{-\varepsilon} \mu * \phi_r^m(x) \ge \mu_V(B(x_V, r))$.
- **Discrepancy**: Placing $\forall x \in \mathbb{R}^n$ inside the $\gamma_{n,m}$-almost-everywhere quantifier over $V \in G_{n,m}$ does not hold when $m < n$ and $\mu$ has an atom (even when $x$ is further restricted to $\operatorname{supp}(\mu)$). For any fixed $V \in G_{n,m}$ with $m < n$, choosing a unit vector $x \in V^\perp \setminus \{0\}$ places $\pi_V(0) = \pi_V(x)$ inside $B(\pi_V(x), r)$ for all $r > 0$, whereas $\delta_0 * \phi_r^m(x) = r^m$ vanishes faster than $r^\varepsilon$ when $0 < \varepsilon < m$. (In Falconer–O'Neil `[FN, Lemma 2.1]`, the statement is proved for a fixed point $x$, with the null set of exceptional subspaces $V$ depending on $x$.)
- **Formal counterexamples (`Papers.arxiv_1806_04636`, `ProjectionBallEstimate.lean`)**:
  - `not_exists_lemma4_3_part2_dirac` and `dirac_counterexample_lemma4_3_part2`: for $n = 2$, $m = 1$, $\varepsilon = 1/2$, and $\mu = \delta_0$, no subspace $P \in G_{2,1}$ satisfies the universal-in-$x$ bound, and in particular it fails $\gamma_{2,1}$-almost everywhere.
  - `support_counterexample_lemma4_3_part2`: for $\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\mu_B$ (where $\mu_B$ is normalized Lebesgue measure on the closed unit disk $B = \overline{B}(0, 1) \subseteq \mathbb{R}^2$), $\operatorname{supp}(\mu) = B$ is compact and contains $V^\perp \cap \mathbb{S}^1$ for every $P \in G_{2,1}$, so the bound still fails for every $P \in G_{2,1}$ even when restricted to $x \in \operatorname{supp}(\mu)$.
- **Sharp repairs & downstream completeness**:
  - **Fixed-$x$ form (`[FN, Lemma 2.1]`)**: `ae_measure_projectedClosedBall_le_rpow_radialConv` (`ProjectionBallEstimate.lean`) proves that for every $x \in \mathbb{R}^n$ and $\varepsilon > 0$, for $\gamma_{n,m}$-almost every $P \in G_{n,m}$ and sufficiently small $r > 0$, $\mu_P(\overline{B}(\pi_P x, r)) \le r^{-\varepsilon} (\mu * \phi_r^m)(x)$.
  - **Fubini $(\gamma_{n,m} \otimes \nu)$-a.e. form**: `ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv` (`ProjectionBallEstimate.lean`) proves via Tonelli–Fubini on $G_{n,m} \times \mathbb{R}^n$ that for any finite Borel measure $\nu$ on $\mathbb{R}^n$ and $\varepsilon > 0$, for $\gamma_{n,m}$-almost every $P \in G_{n,m}$ and $\nu$-almost every $x \in \mathbb{R}^n$, $\mu_P(\overline{B}(\pi_P x, r)) \le r^{-\varepsilon} (\mu * \phi_r^m)(x)$ for sufficiently small $r > 0$.
  - **Downstream results**: Proposition 4.2 (`ae_grassmann_ae_localMultifractalDim_projected_eq`), Theorem 4.1 (`projectionDimensions_packing`, `projectionDimensions_hausdorff`, `projectionDimensions_hausdorff_pos`, `projectionDimensions_hausdorff_nonpos`), and Remark 4.1 (`falconer_oneil_projection`) only require the $(\gamma_{n,m}, \nu)$-a.e. form and are formalized completely in `ProjectionDimensions.lean`, together with the joint non-vacuity witness `section4_joint_nonvacuity_witness` on $\mathbb{R}^2$.
