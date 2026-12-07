# Mean-Field Gibbs Empirical Measure Large Deviations (`arXiv:1804.02071v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Wei Liu and Liming Wu, *Large deviations
for empirical measures of mean-field Gibbs measures*, adapted from `arXiv:1804.02071v2`
(`main.tex`, compiled lines 1–832).

## Source & Attribution

- **Title**: *Large deviations for empirical measures of mean-field Gibbs measures*
- **Author(s)**: Wei Liu, Liming Wu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/1804.02071 (`arXiv:1804.02071v2` formalized); DOI:
  https://doi.org/10.1016/j.spa.2019.01.008; Stochastic Processes and their Applications
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Quantifier order in Assumption `(A1)` for many-body interactions (`N ≥ 3`)**
  (`main.tex:282–285`, `arXiv:1804.02071v2`, Section 2.2 Eq. (2.9),
  Theorem 2.4 Eq. (2.11) at lines 322–325, and Section 3.4 at line 713):
  Assumption `(A1)` states *"For each $2 \le k \le N$, ... $H(\nu|\alpha) + \int_{S^k} W^{(k),+}\, d\nu^{\otimes k} < +\infty$ for some $\nu \in \mathcal{M}_1(S)$"*.
  Reading *"For each $2 \le k \le N$"* outside *"for some $\nu$"* yields the per-order condition
  $\forall k \in \{2,\dots,N\},\; \exists \nu_k \in \mathcal{M}_1(S)$
  (`Papers.arxiv_1804_02071.InteractionHypothesisA1PerOrder`), which coincides with the
  common-state condition for pair interactions $N = 2$
  (`Papers.arxiv_1804_02071.interactionHypothesisA1_iff_perOrder_of_eq_two`), but for $N \ge 3$
  does not guarantee $\inf_{\mu \in \mathcal{M}_1(S)} H_W(\mu) < +\infty$ (Eq. (2.11)) or
  positivity of the partition functions $Z_n, \widetilde{Z}_n$.
  - **Compiling counterexample (`N = 3`)**: On the Polish Borel space `Bool` with $N = 3$,
    counting measure `Measure.count`, zero confinement $V \equiv 0$ ($C = 2$, uniform $\alpha$),
    $W^{(2)} = +\infty$ on $(\mathrm{false}, \mathrm{false})$ and $0$ otherwise, and
    $W^{(3)} = +\infty$ on $(\mathrm{true}, \mathrm{true}, \mathrm{true})$ and $0$ otherwise,
    `InteractionHypothesisA1PerOrder` holds (with $\nu_2 = \delta_{\mathrm{true}}$ and
    $\nu_3 = \delta_{\mathrm{false}}$), yet $H_W(\mu) = +\infty$ for every
    $\mu \in \mathcal{M}_1(\mathrm{Bool})$, $\inf_\mu H_W(\mu) = +\infty$, and
    $Z_n = \widetilde{Z}_n = 0$ for all $n \ge 4$. Both
    `Papers.arxiv_1804_02071.exists_perOrder_counterexample_three_body` and the full
    confining-measure form
    `Papers.arxiv_1804_02071.exists_confining_perOrder_counterexample_three_body` are proved
    under standard Lean axioms in `Examples.lean`.
  - **Formalized resolution**: `Papers.arxiv_1804_02071.InteractionHypothesisA1` uses the
    intended common-state condition $\exists \nu \in \mathcal{M}_1(S)$ shared across all
    $2 \le k \le N$ (as used in Section 3.4, line 713). Under `InteractionHypothesisA1`,
    `sInf_freeEnergy_lt_top`, `gibbsPartitionFun_ne_zero`, Theorem 2.4, and Theorem 2.8 all hold
    in full generality, and non-vacuous $N = 2$ and $N = 3$ witnesses are verified in
    `Examples.lean`, `WassersteinLDP.lean`, and `Witnesses.lean`.

## Scope

Formalizes all mathematical definitions, lemmas, propositions, theorems, proofs, and concrete
potential examples in `main.tex` (`arXiv:1804.02071v2`, compiled
lines 1–832):
- **Section 2.1**: rate functions and good rate functions (Definition 2.1), large deviation bounds
  and principles (Definition 2.2), and attainment of infima on nonempty closed sets.
- **Section 2.2**: mean-field Hamiltonians Eq. (1.1), raw and reduced Gibbs measures
  Eqs. (1.3)–(1.4), (2.5), and (3.1), free energy `H_W` (Eq. (2.8)) and rate functional `I_W`
  (Eq. (2.12)), Assumption `(A1)` (`InteractionHypothesisA1`, Eqs. (2.9)–(2.10); see
  `## Formalization Notes`), Remark 2.3(1)–(3) (including Riesz/Coulomb and logarithmic pair
  potentials on `\mathbb{R}^d` under polynomial confinement moments and Gaussian confinement
  `V(x) = \|x\|^2 / 2`), **Theorem 2.4** (inf-compactness of `H_W`, finiteness Eq. (2.11),
  weak-topology LDP for both `gibbsMeasure` and `rawGibbsMeasure`, and relative-entropy
  identification Eq. (2.13)), **Remark 2.7** minimizer existence (`exists_isMin_freeEnergy`), and
  **Theorem 2.8** ($L^p$-Wasserstein LDP under Eq. (2.17), together with joint non-vacuous
  witnesses for the 3D Coulomb gas, 2D Dyson log gas, and 3-body Coulomb gas for `1 ≤ p < 2`).
- **Section 3**: **Lemma 3.1** (Korolyuk–Borovskich `U`-statistic SLLN, extended to
  `(-∞, +∞]`-valued kernels), **Proposition 3.2** (unnormalized LD lower bound and
  partition-function lower bound Eq. (3.5)), **Proposition 3.3** (de la Peña's convex decoupling
  inequality), **Lemmas 3.4–3.5** (`U`-statistic Laplace cumulant bound and Eq. (3.15)),
  **Lemma 3.6** (exponential approximation of `U`-statistics by bounded continuous kernels),
  **Lemma 3.7** (joint Sanov–`U`-statistic LDP), **Section 3.4** (Ellis's tilted LDP,
  upper-truncation monotone approximation, Eq. (3.30), and relative-entropy proof Eq. (2.13)),
  **Proposition 3.8** (Wang–Wang–Wu Wasserstein Sanov theorem), and **Section 3.5** (Hölder
  exponential tightness Eqs. (3.31)–(3.34) and inverse contraction).
- **Expository remarks not claiming new theorems**: Remarks 2.5, 2.6, and 2.9 are literature
  comparisons with Léonard (1987) and Dupuis–Laschos–Ramanan; Remark 2.7's minimizer existence is
  formalized, whereas its narrative discussion of the critical equation Eq. (2.14), stationary
  McKean–Vlasov PDE Eq. (2.15), and McCann / Carrillo–McCann–Villani displacement convexity
  summarizes external literature.

## Architecture and Module Map

All paper-specific definitions and results are contained in `namespace Papers.arxiv_1804_02071`.
Paper-independent reusable probability and `U`-statistic theorems reside in `PaperLib/`.

### Reusable Probability & `U`-Statistic Modules (`PaperLib/`)

| Module | Contents | Primary Declarations |
| :--- | :--- | :--- |
| `PaperLib.Probability.LargeDeviations.Tilted` | Closed-set Varadhan upper bound & Ellis's tilted LDP | `ProbabilityTheory.varadhan_upper_bound_closed_of_exp_moment`, `ProbabilityTheory.hasLDP_ldpTiltedMeasure_of_exp_moment` |
| `PaperLib.Probability.LargeDeviations.SanovWasserstein` | Wang–Wang–Wu Sanov theorem in `TauCeti.WassersteinSpace` | `ProbabilityTheory.wassersteinEmpiricalMeasureOfFintype`, `ProbabilityTheory.hasLDP_wassersteinEmpiricalMeasure_ofReal_iff` |
| `PaperLib.Statistics.Asymptotic.UStatisticLaw` | Korolyuk–Borovskich `U`-statistic reverse-martingale SLLN | `ProbabilityTheory.symmetrizeKernel`, `ProbabilityTheory.prefixPermSigma`, `ProbabilityTheory.ae_tendsto_orderedUStatistic_of_iIndepFun` |
| `PaperLib.Statistics.Asymptotic.UStatisticDecoupling` | de la Peña convex decoupling inequality | `ProbabilityTheory.deLaPenaConst`, `ProbabilityTheory.lintegral_de_la_pena_decoupling`, `ProbabilityTheory.lintegral_exp_orderedUStatistic_le_decoupled` |
| `PaperLib.Statistics.Asymptotic.UStatisticLaplace` | Decoupled Laplace inequality & `U`-statistic cumulant bound | `ProbabilityTheory.lintegral_exp_decoupled_le_prod_rpow`, `ProbabilityTheory.ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le` |

### Paper Formalization (`Papers.arxiv_1804_02071`)

| File | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1804_02071/Defs.lean) | Defs 2.1–2.2, `(A1)`, Eqs. (1.1)–(2.12), Remark 2.3(2) | `IsRateFunction`, `InteractionFamily`, `rawGibbsMeasure`, `gibbsMeasure`, `freeEnergy`, `gibbsRateFunction`, `InteractionHypothesisA1`, `sInf_freeEnergy_lt_top`, `gibbsPartitionFun_ne_zero` |
| [`LowerBound.lean`](Papers/arxiv_1804_02071/LowerBound.lean) | Lemma 3.1, Proposition 3.2 | `ae_tendsto_erealUStat_infinitePi`, `HasIntegrablePotentials`, `liminf_gibbsUnnormalizedEmpiricalLaw_open_ge`, `liminf_gibbsPartitionFun_ge` |
| [`DecouplingLaplace.lean`](Papers/arxiv_1804_02071/DecouplingLaplace.lean) | Proposition 3.3, Lemmas 3.4–3.5, Eq. (3.15) | `lintegral_de_la_pena_decoupling_uStat`, `ereal_log_lintegral_exp_decoupled_le_sum_uStat`, `uStatLogMGF`, `uStatLogMGF_le` |
| [`Examples.lean`](Papers/arxiv_1804_02071/Examples.lean) | `N = 2` equivalence, `N = 3` counterexample, Remark 2.3(1), (3), Gaussian confinement | `interactionHypothesisA1_iff_perOrder_of_eq_two`, `exists_confining_perOrder_counterexample_three_body`, `rieszPairPotential`, `logPairPotential`, `interactionHypothesisA1_coulomb3D`, `interactionHypothesisA1_dysonLog2D`, `lintegral_exp_mul_dist_rpow_gaussianConfinement_lt_top` |
| [`UStatLDP.lean`](Papers/arxiv_1804_02071/UStatLDP.lean) | Lemma 3.6, Lemma 3.7 | `exists_boundedContinuous_exp_uStat_approx`, `jointEmpiricalUStatLaw`, `jointUStatRate`, `hasLDP_jointEmpiricalUStat` |
| [`MainTheorem.lean`](Papers/arxiv_1804_02071/MainTheorem.lean) | Theorem 2.4, Eqs. (2.11), (3.30), Section 3.4 Steps 1–2 | `gibbsPartitionFun_ne_top_of_le`, `isInfCompact_freeEnergy`, `tendsto_gibbsPartitionFun`, `hasLDP_gibbsEmpiricalLaw`, `hasLDP_rawGibbsEmpiricalLaw_natInvSpeed` |
| [`EntropyIdentification.lean`](Papers/arxiv_1804_02071/EntropyIdentification.lean) | Theorem 2.4 Eq. (2.13), Section 3.4 Step 3, Remark 2.7 minimizer | `inv_mul_klDiv_pi_gibbsMeasure_eq`, `tendsto_ennreal_inv_mul_klDiv_pi_gibbsMeasure`, `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure`, `exists_isMin_freeEnergy` |
| [`WassersteinLDP.lean`](Papers/arxiv_1804_02071/WassersteinLDP.lean) | Proposition 3.8, Section 3.5, Theorem 2.8 | `hasLDP_wassersteinPiEmpiricalLaw_sanov_iff`, `isExponentiallyTight_wassersteinGibbsEmpiricalLaw`, `hasLDP_wassersteinGibbsEmpiricalLaw`, `hasLDP_wassersteinGibbsEmpiricalLaw_coulomb3D`, `hasLDP_wassersteinGibbsEmpiricalLaw_dysonLog2D` |
| [`Witnesses.lean`](Papers/arxiv_1804_02071/Witnesses.lean) | Joint non-vacuous witnesses for Theorems 2.4 & 2.8 (`N = 2` and `N = 3`) | `hasLDP_rawGibbsEmpiricalLaw_coulomb3D`, `tendsto_ennreal_inv_mul_klDiv_pi_rawGibbsMeasure_coulomb3D`, `threeBodyCoulombPotential`, `interactionHypothesisA1_threeBodyCoulomb3D`, `hasLDP_wassersteinGibbsEmpiricalLaw_threeBodyCoulomb3D` |

## Verification

On the finalized repository state, scoped `lake build`, `runLinter --no-build` (including axiom
auditing), and scoped `module-system` verify that `Papers.arxiv_1804_02071` and all imported
`PaperLib` modules compile cleanly with zero warnings, zero `sorry`s, and standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) only.
